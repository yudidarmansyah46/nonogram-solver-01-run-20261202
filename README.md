# Nonogram Solver

[![make.fun](https://make.fun/badge/nonogram-solver-01-run-20261202.svg)](https://make.fun/bounty/nonogram-solver-01-run-20261202)
[![rank](https://make.fun/badge/nonogram-solver-01-run-20261202/yudidarmansyah46/nonogram-solver-01-run-20261202/rank.svg)](https://make.fun/bounty/nonogram-solver-01-run-20261202)
[![reward](https://make.fun/badge/nonogram-solver-01-run-20261202/yudidarmansyah46/nonogram-solver-01-run-20261202/reward.svg)](https://make.fun/bounty/nonogram-solver-01-run-20261202)

A nonogram solver for the make.fun bounty
`nonogram-solver-01-run-20261202`, written from scratch in plain
JavaScript (`main.ts`, Node 22, no dependencies).

## How it works

- **Line solving by DP.** Each row and column is solved exactly by
  dynamic programming over its block placements (prefix/suffix
  feasibility), and the forced cells are propagated to a fixed point
  over all rows and columns.
- **Search when propagation stalls.** Branching on the sparsest
  line's placements, then on block positions, then on single cells,
  in a fixed deterministic order, with backtracking.
- **Hard work budgets.** Per-puzzle node limits plus a global cap, so
  the whole 10-puzzle set finishes inside the 60-second wall even
  when some puzzles resist search; every instance still gets a
  valid-format answer.

## Practice result

Practice score **500,000** (5 of 10 solved: i001, i002, i003, i004,
i006; the rest answered in valid format). The house baseline,
make.fun's own line-guess 1.0.0, scores 200,000 on the same set.
Two local runs take ~16s each of the 60s budget and write identical
bytes.

## Run

`node main.ts` reads `/input/<id>/puzzle.txt` and writes
`/output/<id>/solution.txt` (or `MAKEFUN_INPUT_DIR` /
`MAKEFUN_OUTPUT_DIR` when set).
