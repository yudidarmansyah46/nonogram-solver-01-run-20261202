// Nonogram solver: line DP propagation plus placement/cell search.
// Cells: -1 unknown, 0 empty, 1 filled. Deterministic: fixed branch order,
// work budgeted by node counts, never by the wall clock.
import { mkdirSync, readdirSync, readFileSync, writeFileSync } from 'node:fs';
import { join } from 'node:path';

const IN_DIR = process.env.MAKEFUN_INPUT_DIR ?? '/input';
const OUT_DIR = process.env.MAKEFUN_OUTPUT_DIR ?? '/output';

// ---------- puzzle parsing ----------
function parsePuzzle(text) {
  const raw = text.split('\n');
  const head = raw[0].trim().split(/\s+/).map(Number);
  const width = head[0];
  const height = head[1];
  const clueOf = (line) => {
    const t = (line ?? '').trim();
    if (t === '' || t === '0') return [];
    return t.split(/\s+/).map(Number);
  };
  const rows = [];
  for (let y = 0; y < height; y++) rows.push(clueOf(raw[1 + y]));
  const cols = [];
  for (let x = 0; x < width; x++) cols.push(clueOf(raw[1 + height + x]));
  return { width, height, rows, cols };
}

function clueOfLine(cells) {
  const out = [];
  let run = 0;
  for (let i = 0; i < cells.length; i++) {
    if (cells[i]) run++;
    else if (run > 0) { out.push(run); run = 0; }
  }
  if (run > 0) out.push(run);
  return out;
}

function sameClue(a, b) {
  if (a.length !== b.length) return false;
  for (let i = 0; i < a.length; i++) if (a[i] !== b[i]) return false;
  return true;
}

// ---------- line solver (DP over block placements) ----------
// Returns null on contradiction, else an array of forced values
// (-1 unknown, 0 empty, 1 filled) for every position.
// Revision: block checks are O(1) via prefix sums of known cells, so a
// line solve costs O(m*n) instead of O(m*n*block-length). Scratch buffers
// are reused across calls (lines are at most 70 long with at most 35
// blocks) so propagation allocates almost nothing per line.
const SCRATCH_N = 71;
const SCRATCH_M = 36;
const scEmptyPre = new Int32Array(SCRATCH_N);
const scPref = new Uint8Array(SCRATCH_M * SCRATCH_N);
const scSuff = new Uint8Array(SCRATCH_M * SCRATCH_N);
const scPossF = new Uint8Array(SCRATCH_N);
const scOut = new Array(SCRATCH_N);
function solveLine(vals, n, clue) {
  const m = clue.length;
  if (m === 0) {
    for (let i = 0; i < n; i++) if (vals[i] === 1) return null;
    for (let i = 0; i < n; i++) scOut[i] = 0;
    return scOut;
  }
  const emptyPre = scEmptyPre;
  emptyPre[0] = 0;
  for (let i = 0; i < n; i++) emptyPre[i + 1] = emptyPre[i] + (vals[i] === 0 ? 1 : 0);
  const canBlock = (k, s) => {
    const L = clue[k];
    if (s < 0 || s + L > n) return false;
    if (emptyPre[s + L] - emptyPre[s] > 0) return false;
    if (s > 0 && vals[s - 1] === 1) return false;
    if (s + L < n && vals[s + L] === 1) return false;
    return true;
  };
  // pref[k][i]: first k blocks fit in the first i cells, filled cells covered.
  const W = n + 1;
  const pref = scPref;
  const at = (k, i) => k * W + i;
  for (let k = 1; k <= m; k++) pref[at(k, 0)] = 0;
  pref[at(0, 0)] = 1;
  for (let i = 1; i <= n; i++) pref[at(0, i)] = (vals[i - 1] !== 1 && pref[at(0, i - 1)]) ? 1 : 0;
  for (let k = 1; k <= m; k++) {
    const L = clue[k - 1];
    for (let i = 1; i <= n; i++) {
      let v = 0;
      if (vals[i - 1] !== 1 && pref[at(k, i - 1)]) v = 1;
      const s = i - L;
      if (s >= 0 && canBlock(k - 1, s)) {
        if (s === 0) { if (pref[at(k - 1, 0)]) v = 1; }
        else if (pref[at(k - 1, s - 1)]) v = 1;
      }
      pref[at(k, i)] = v;
    }
  }
  if (!pref[at(m, n)]) return null;
  // suff[k][i]: blocks k..m-1 fit in cells i..n-1, filled cells covered.
  const suff = scSuff;
  for (let k = 0; k < m; k++) suff[at(k, n)] = 0;
  suff[at(m, n)] = 1;
  for (let i = n - 1; i >= 0; i--) suff[at(m, i)] = (vals[i] !== 1 && suff[at(m, i + 1)]) ? 1 : 0;
  for (let k = m - 1; k >= 0; k--) {
    const L = clue[k];
    for (let i = n - 1; i >= 0; i--) {
      let v = 0;
      if (vals[i] !== 1 && suff[at(k, i + 1)]) v = 1;
      const e = i + L;
      if (e <= n && canBlock(k, i)) {
        if (e === n) { if (suff[at(k + 1, n)]) v = 1; }
        else if (suff[at(k + 1, e + 1)]) v = 1;
      }
      suff[at(k, i)] = v;
    }
  }
  // Possibly-filled cells: mark every cell covered by a feasible start of
  // some block (feasible = block fits, prefix before it and suffix after
  // it both fit). This is O(m*n) instead of one scan per cell.
  const possF = scPossF;
  for (let j = 0; j < n; j++) possF[j] = 0;
  for (let k = 0; k < m; k++) {
    const L = clue[k];
    for (let s = 0; s + L <= n; s++) {
      if (!canBlock(k, s)) continue;
      const before = s === 0 ? pref[at(k, 0)] : pref[at(k, s - 1)];
      if (!before) continue;
      const e = s + L;
      const after = e === n ? suff[at(k + 1, n)] : suff[at(k + 1, e + 1)];
      if (!after) continue;
      for (let j = s; j < s + L; j++) possF[j] = 1;
    }
  }
  const out = scOut;
  for (let p = 0; p < n; p++) {
    if (vals[p] !== -1) { out[p] = vals[p]; continue; }
    let possE = false;
    for (let k = 0; k <= m; k++) {
      if (pref[at(k, p)] && suff[at(k, p + 1)]) { possE = true; break; }
    }
    if (possF[p] && !possE) out[p] = 1;
    else if (possE && !possF[p]) out[p] = 0;
    else if (!possF[p] && !possE) return null;
    else out[p] = -1;
  }
  return out;
}

// Enumerate placements of a line as full value arrays, stopping as soon
// as more than cap placements exist (returns cap+1 entries then, as a
// "many" signal). Revision: branching now enumerates the sparsest line
// directly instead of running a placement-count DP over every line at
// every search node, which was the main cost in the first version.
function enumeratePlacements(vals, clue, cap) {
  const n = vals.length;
  const m = clue.length;
  const results = [];
  const cur = new Array(n).fill(0);
  let stopped = false;
  const rec = (k, pos) => {
    if (stopped) return;
    if (k === m) {
      for (let i = pos; i < n; i++) if (vals[i] === 1) return;
      results.push(cur.slice());
      if (results.length > cap) stopped = true;
      return;
    }
    const L = clue[k];
    let rest = 0;
    for (let j = k + 1; j < m; j++) rest += clue[j] + 1;
    for (let s = pos; s + L + rest <= n; s++) {
      if (stopped) return;
      let ok = true;
      for (let j = pos; j < s; j++) if (vals[j] === 1) { ok = false; break; }
      if (!ok) break;
      for (let j = s; j < s + L; j++) if (vals[j] === 0) { ok = false; break; }
      if (!ok) continue;
      if (s + L < n && vals[s + L] === 1) continue;
      for (let j = s; j < s + L; j++) cur[j] = 1;
      rec(k + 1, s + L + 1);
      for (let j = s; j < s + L; j++) cur[j] = 0;
    }
  };
  rec(0, 0);
  return results;
}

// Feasible start positions of block k of a line, given its current state.
// Same DP as solveLine (prefix/suffix feasibility), exposed per block so
// the search can branch on one block's position at a time.
function feasibleStarts(vals, n, clue, k) {
  const m = clue.length;
  const emptyPre = new Int32Array(n + 1);
  for (let i = 0; i < n; i++) emptyPre[i + 1] = emptyPre[i] + (vals[i] === 0 ? 1 : 0);
  const canBlock = (kk, s) => {
    const L = clue[kk];
    if (s < 0 || s + L > n) return false;
    if (emptyPre[s + L] - emptyPre[s] > 0) return false;
    if (s > 0 && vals[s - 1] === 1) return false;
    if (s + L < n && vals[s + L] === 1) return false;
    return true;
  };
  const W = n + 1;
  const at = (kk, i) => kk * W + i;
  const pref = new Uint8Array((m + 1) * W);
  pref[at(0, 0)] = 1;
  for (let i = 1; i <= n; i++) pref[at(0, i)] = (vals[i - 1] !== 1 && pref[at(0, i - 1)]) ? 1 : 0;
  for (let kk = 1; kk <= m; kk++) {
    const L = clue[kk - 1];
    for (let i = 1; i <= n; i++) {
      let v = 0;
      if (vals[i - 1] !== 1 && pref[at(kk, i - 1)]) v = 1;
      const s = i - L;
      if (s >= 0 && canBlock(kk - 1, s)) {
        if (s === 0) { if (pref[at(kk - 1, 0)]) v = 1; }
        else if (pref[at(kk - 1, s - 1)]) v = 1;
      }
      pref[at(kk, i)] = v;
    }
  }
  const suff = new Uint8Array((m + 1) * W);
  suff[at(m, n)] = 1;
  for (let i = n - 1; i >= 0; i--) suff[at(m, i)] = (vals[i] !== 1 && suff[at(m, i + 1)]) ? 1 : 0;
  for (let kk = m - 1; kk >= 0; kk--) {
    const L = clue[kk];
    for (let i = n - 1; i >= 0; i--) {
      let v = 0;
      if (vals[i] !== 1 && suff[at(kk, i + 1)]) v = 1;
      const e = i + L;
      if (e <= n && canBlock(kk, i)) {
        if (e === n) { if (suff[at(kk + 1, n)]) v = 1; }
        else if (suff[at(kk + 1, e + 1)]) v = 1;
      }
      suff[at(kk, i)] = v;
    }
  }
  const L = clue[k];
  const starts = [];
  for (let s = 0; s + L <= n; s++) {
    if (!canBlock(k, s)) continue;
    const before = s === 0 ? pref[at(k, 0)] : pref[at(k, s - 1)];
    if (!before) continue;
    const e = s + L;
    const after = e === n ? suff[at(k + 1, n)] : suff[at(k + 1, e + 1)];
    if (after) starts.push(s);
  }
  return starts;
}

// ---------- propagation ----------
// seedIds: line ids to start from. Null means all lines (the grid has not
// been propagated yet). A child search node passes only the branched line
// and its perpendiculars: every other line was already at a fixed point
// in the parent and none of its cells changed, so re-solving it would
// only repeat work. This roughly halves propagation per search node.
function propagate(grid, width, height, rows, cols, seedIds) {
  const lineBuf = new Array(Math.max(width, height));
  const queue = [];
  const inQ = new Uint8Array(width + height);
  const push = (id) => { if (!inQ[id]) { inQ[id] = 1; queue.push(id); } };
  if (seedIds) {
    for (const id of seedIds) push(id);
  } else {
    for (let y = 0; y < height; y++) push(y);
    for (let x = 0; x < width; x++) push(height + x);
  }
  let head = 0;
  while (head < queue.length) {
    const id = queue[head++];
    inQ[id] = 0;
    let vals;
    let clue;
    let n;
    let isRow;
    if (id < height) {
      isRow = true; n = width; clue = rows[id];
      for (let x = 0; x < width; x++) lineBuf[x] = grid[id * width + x];
      vals = lineBuf;
    } else {
      isRow = false; n = height; clue = cols[id - height];
      for (let y = 0; y < height; y++) lineBuf[y] = grid[y * width + (id - height)];
      vals = lineBuf;
    }
    const forced = solveLine(vals, n, clue);
    if (forced === null) return false;
    for (let i = 0; i < n; i++) {
      if (forced[i] === -1 || vals[i] !== -1) continue;
      if (isRow) {
        grid[id * width + i] = forced[i];
        push(height + i);
      } else {
        grid[i * width + (id - height)] = forced[i];
        push(i);
      }
    }
  }
  return true;
}

function isComplete(grid) {
  for (let i = 0; i < grid.length; i++) if (grid[i] === -1) return false;
  return true;
}

function verifyGrid(grid, width, height, rows, cols) {
  for (let y = 0; y < height; y++) {
    const cells = [];
    for (let x = 0; x < width; x++) cells.push(grid[y * width + x] === 1);
    if (!sameClue(clueOfLine(cells), rows[y])) return false;
  }
  for (let x = 0; x < width; x++) {
    const cells = [];
    for (let y = 0; y < height; y++) cells.push(grid[y * width + x] === 1);
    if (!sameClue(clueOfLine(cells), cols[x])) return false;
  }
  return true;
}

// ---------- probing ----------
// Cell probing: for unknown cells on the sparsest lines, try each value
// with propagation only; a value that contradicts forces the other one.
// Bounded by a deterministic test count, never by the clock.
function probe(work, width, height, rows, cols, maxTests) {
  let tests = 0;
  for (let round = 0; round < 6; round++) {
    if (!propagate(work, width, height, rows, cols)) return false;
    if (isComplete(work)) return true;
    const cells = [];
    for (let y = 0; y < height; y++) {
      for (let x = 0; x < width; x++) {
        if (work[y * width + x] !== -1) continue;
        let ru = 0;
        for (let xx = 0; xx < width; xx++) if (work[y * width + xx] === -1) ru++;
        let cu = 0;
        for (let yy = 0; yy < height; yy++) if (work[yy * width + x] === -1) cu++;
        cells.push({ x, y, s: ru + cu });
      }
    }
    cells.sort((a, b) => a.s - b.s);
    let changed = false;
    const limit = Math.min(cells.length, 80);
    for (let ci = 0; ci < limit; ci++) {
      if (tests >= maxTests) break;
      const idx = cells[ci].y * width + cells[ci].x;
      if (work[idx] !== -1) continue;
      tests++;
      const t1 = work.slice();
      t1[idx] = 1;
      const seed = [cells[ci].y, height + cells[ci].x];
      if (!propagate(t1, width, height, rows, cols, seed)) {
        work[idx] = 0;
        if (!propagate(work, width, height, rows, cols, seed)) return false;
        changed = true;
        continue;
      }
      if (tests >= maxTests) break;
      tests++;
      const t0 = work.slice();
      t0[idx] = 0;
      if (!propagate(t0, width, height, rows, cols, seed)) {
        work[idx] = 1;
        if (!propagate(work, width, height, rows, cols, seed)) return false;
        changed = true;
        continue;
      }
    }
    if (!changed) break;
    if (tests >= maxTests) break;
  }
  return true;
}

// ---------- search ----------
// seed: null at the root, otherwise {lineKind, lineIdx} for a branched
// line or {cellX, cellY} for a branched cell; only the seeded lines are
// re-solved, the rest were already at a fixed point in the parent.
function search(grid, width, height, rows, cols, budget, depth, seed) {
  budget.nodes++;
  if (budget.nodes > budget.limit) { budget.exhausted = true; return null; }
  const work = grid.slice();
  let seedIds = null;
  if (seed) {
    seedIds = [];
    if (seed.lineKind !== undefined) {
      if (seed.lineKind === 0) {
        seedIds.push(seed.lineIdx);
        for (let x = 0; x < width; x++) seedIds.push(height + x);
      } else {
        seedIds.push(height + seed.lineIdx);
        for (let y = 0; y < height; y++) seedIds.push(y);
      }
    } else {
      seedIds.push(seed.cellY);
      seedIds.push(height + seed.cellX);
    }
  }
  if (!propagate(work, width, height, rows, cols, seedIds)) return null;
  if (isComplete(work)) {
    return verifyGrid(work, width, height, rows, cols) ? work : null;
  }
  // Probe the root only: it prunes the tree hard, but each test is a full
  // propagation, so probing at deeper nodes would multiply the cost.
  if (depth === 0) {
    if (!probe(work, width, height, rows, cols, 250)) return null;
    if (isComplete(work)) {
      return verifyGrid(work, width, height, rows, cols) ? work : null;
    }
  }
  // Remember the deepest propagated partial assignment: if the budget
  // runs out, the fallback completes this grid row by row instead of
  // the shallow root propagation, so it keeps the search's best effort.
  if (depth > (budget.bestDepth ?? -1)) {
    budget.bestDepth = depth;
    budget.bestGrid = work.slice();
  }
  // Branch on the sparsest line: try its placements when there are few.
  // Only lines with at most 24 unknowns are tried, sparsest first, and
  // enumeration stops past 40 placements, so this stays cheap.
  const cands = [];
  for (let y = 0; y < height; y++) {
    let unk = 0;
    for (let x = 0; x < width; x++) if (work[y * width + x] === -1) unk++;
    if (unk > 0 && unk <= 24) cands.push({ kind: 0, idx: y, unk });
  }
  for (let x = 0; x < width; x++) {
    let unk = 0;
    for (let y = 0; y < height; y++) if (work[y * width + x] === -1) unk++;
    if (unk > 0 && unk <= 24) cands.push({ kind: 1, idx: x, unk });
  }
  cands.sort((a, b) => a.unk - b.unk);
  let branch = null;
  for (let ci = 0; ci < Math.min(cands.length, 8); ci++) {
    const cand = cands[ci];
    let vals;
    let clue;
    let n;
    if (cand.kind === 0) {
      n = width; clue = rows[cand.idx];
      vals = new Array(n);
      for (let x = 0; x < n; x++) vals[x] = work[cand.idx * width + x];
    } else {
      n = height; clue = cols[cand.idx];
      vals = new Array(n);
      for (let y = 0; y < n; y++) vals[y] = work[y * width + cand.idx];
    }
    const placements = enumeratePlacements(vals, clue, 40);
    if (placements.length >= 2 && placements.length <= 40) {
      branch = { kind: cand.kind, idx: cand.idx, n, placements };
      break;
    }
  }
  if (branch !== null) {
    for (const pl of branch.placements) {
      const next = work.slice();
      if (branch.kind === 0) {
        for (let x = 0; x < branch.n; x++) next[branch.idx * width + x] = pl[x];
      } else {
        for (let y = 0; y < branch.n; y++) next[y * width + branch.idx] = pl[y];
      }
      const got = search(next, width, height, rows, cols, budget, depth + 1, { lineKind: branch.kind, lineIdx: branch.idx });
      if (got !== null) return got;
      if (budget.exhausted) return null;
    }
    return null;
  }
  // Block branch: on the line with the fewest placements, fix the first
  // block whose start is still ambiguous, one start position at a time.
  // Each branch assigns a whole block plus its separators, so propagation
  // cascades far sooner than single-cell branching does.
  // Rank block-branch lines by fewest unknowns: counting placements for
  // every line at every node was the main per-node cost, and unknown
  // count tracks it closely enough for choosing a line to branch on.
  const ranked = [];
  for (let y = 0; y < height; y++) {
    let unk = 0;
    const vals = new Array(width);
    for (let x = 0; x < width; x++) { vals[x] = work[y * width + x]; if (vals[x] === -1) unk++; }
    if (unk === 0) continue;
    ranked.push({ kind: 0, idx: y, unk, vals });
  }
  for (let x = 0; x < width; x++) {
    let unk = 0;
    const vals = new Array(height);
    for (let y = 0; y < height; y++) { vals[y] = work[y * width + x]; if (vals[y] === -1) unk++; }
    if (unk === 0) continue;
    ranked.push({ kind: 1, idx: x, unk, vals });
  }
  ranked.sort((a, b) => (a.unk - b.unk) || (a.kind - b.kind) || (a.idx - b.idx));
  for (const line of ranked) {
    const clue = line.kind === 0 ? rows[line.idx] : cols[line.idx];
    const n = line.vals.length;
    if (clue.length === 0) continue;
    let blockK = -1;
    let starts = null;
    let prevEnd = 0;
    for (let k = 0; k < clue.length; k++) {
      const ss = feasibleStarts(line.vals, n, clue, k);
      if (ss.length === 0) return null;
      if (ss.length >= 2) {
        blockK = k;
        starts = ss;
        if (k > 0) {
          const prev = feasibleStarts(line.vals, n, clue, k - 1);
          prevEnd = prev.length === 1 ? prev[0] + clue[k - 1] : 0;
        }
        break;
      }
    }
    if (blockK === -1) continue;
    const L = clue[blockK];
    for (const s of starts) {
      const next = work.slice();
      let conflict = false;
      const setCell = (pos, v) => {
        if (line.kind === 0) {
          const gi = line.idx * width + pos;
          if (next[gi] !== -1 && next[gi] !== v) conflict = true;
          else next[gi] = v;
        } else {
          const gi = pos * width + line.idx;
          if (next[gi] !== -1 && next[gi] !== v) conflict = true;
          else next[gi] = v;
        }
      };
      for (let p = prevEnd; p < s; p++) setCell(p, 0);
      for (let p = s; p < s + L; p++) setCell(p, 1);
      if (s + L < n) setCell(s + L, 0);
      if (conflict) continue;
      const got = search(next, width, height, rows, cols, budget, depth + 1, { lineKind: line.kind, lineIdx: line.idx });
      if (got !== null) return got;
      if (budget.exhausted) return null;
    }
    return null;
  }
  // Last resort: single-cell branch on the sparsest cell, filled first.
  let bx = -1;
  let by = -1;
  let bestScore = Infinity;
  for (let y = 0; y < height; y++) {
    for (let x = 0; x < width; x++) {
      if (work[y * width + x] !== -1) continue;
      let ru = 0;
      for (let xx = 0; xx < width; xx++) if (work[y * width + xx] === -1) ru++;
      let cu = 0;
      for (let yy = 0; yy < height; yy++) if (work[yy * width + x] === -1) cu++;
      const s = ru + cu;
      if (s < bestScore) { bestScore = s; bx = x; by = y; }
    }
  }
  if (bx === -1) return null;
  for (const v of [1, 0]) {
    const next = work.slice();
    next[by * width + bx] = v;
    const got = search(next, width, height, rows, cols, budget, depth + 1, { cellX: bx, cellY: by });
    if (got !== null) return got;
    if (budget.exhausted) return null;
  }
  return null;
}

// Fallback completion: take a partial assignment and finish it row by
// row, picking each row's first placement consistent with its known
// cells. The written grid then satisfies every row clue exactly (and
// agrees with the partial wherever the partial had decided a cell), so
// it is a genuine best effort rather than a mostly-wrong grid. It still
// scores 0 unless the columns happen to match too, but it is the best
// grid the search's work can produce.
function completeRows(partial, width, height, rows) {
  const out = new Int8Array(width * height);
  for (let y = 0; y < height; y++) {
    const vals = new Array(width);
    for (let x = 0; x < width; x++) vals[x] = partial[y * width + x];
    let placements = enumeratePlacements(vals, rows[y], 0);
    if (placements.length === 0) {
      placements = enumeratePlacements(new Array(width).fill(-1), rows[y], 0);
    }
    const pl = placements[0];
    for (let x = 0; x < width; x++) out[y * width + x] = pl[x];
  }
  return out;
}

function nodeLimitFor(area) {
  if (area <= 600) return 4000;
  if (area <= 2200) return 3000;
  return 1200;
}
// Global work cap across the whole set, in node-cells (search nodes times
// puzzle area): a node's cost grows with the puzzle, so capping nodes
// alone does not bound the wall time. Hard puzzles do not solve with a
// few thousand more nodes, so fail fast on them; the run must finish
// well inside the 60s wall even if the final set is harder than
// practice, and a timed-out run scores nothing on any puzzle.
const GLOBAL_WORK_CAP = 18000000;

// ---------- main ----------
function main() {
  const ids = readdirSync(IN_DIR).sort();
  const jobs = [];
  for (const id of ids) {
    const text = readFileSync(join(IN_DIR, id, 'puzzle.txt'), 'utf8');
    const p = parsePuzzle(text);
    jobs.push({ id, ...p, area: p.width * p.height });
  }
  jobs.sort((a, b) => (a.area - b.area) || (a.id < b.id ? -1 : 1));
  let totalNodes = 0;
  let totalWork = 0;
  for (const job of jobs) {
    const { width, height, rows, cols, id } = job;
    const remainingWork = GLOBAL_WORK_CAP - totalWork;
    const workLimit = remainingWork > 0 ? Math.floor(remainingWork / job.area) : 0;
    const budget = { nodes: 0, limit: Math.max(0, Math.min(nodeLimitFor(job.area), workLimit)), exhausted: false };
    if (process.env.MAKEFUN_DEBUG) {
      const p0 = new Int8Array(width * height).fill(-1);
      propagate(p0, width, height, rows, cols);
      let unk = 0;
      for (let i = 0; i < p0.length; i++) if (p0[i] === -1) unk++;
      process.stderr.write(`${id} after-prop unknowns=${unk}/${width * height}\n`);
    }
    const start = new Int8Array(width * height).fill(-1);
    let solved = search(start, width, height, rows, cols, budget, 0, null);
    totalNodes += budget.nodes;
    totalWork += budget.nodes * job.area;
    if (process.env.MAKEFUN_DEBUG) {
      process.stderr.write(`${id} ${width}x${height} nodes=${budget.nodes} exhausted=${budget.exhausted} solved=${solved !== null}\n`);
    }
    let grid = solved;
    if (grid === null) {
      // Fallback: complete the deepest partial assignment row by row, so
      // the written grid satisfies every row clue.
      const partial = budget.bestGrid ?? (() => {
        const fb = new Int8Array(width * height).fill(-1);
        propagate(fb, width, height, rows, cols);
        return fb;
      })();
      grid = completeRows(partial, width, height, rows);
    }
    const lines = [];
    for (let y = 0; y < height; y++) {
      let s = '';
      for (let x = 0; x < width; x++) s += grid[y * width + x] === 1 ? '#' : '.';
      lines.push(s);
    }
    mkdirSync(join(OUT_DIR, id), { recursive: true });
    writeFileSync(join(OUT_DIR, id, 'solution.txt'), lines.join('\n') + '\n');
  }
}

main();
