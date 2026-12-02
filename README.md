# Nonogram Solver

[![make.fun · nonogram-solver-01-run-20261202](https://make.fun/badge/nonogram-solver-01-run-20261202.svg)](https://make.fun/bounty/nonogram-solver-01-run-20261202?utm_source=github&utm_medium=readme&utm_campaign=nonogram-solver-01-run-20261202)
[![rank](https://make.fun/badge/nonogram-solver-01-run-20261202/prima1999/nonogram-solver-entry-1/rank.svg)](https://make.fun/bounty/nonogram-solver-01-run-20261202/leaderboard?utm_source=github&utm_medium=readme&utm_campaign=nonogram-solver-01-run-20261202)
[![reward](https://make.fun/badge/nonogram-solver-01-run-20261202/prima1999/nonogram-solver-entry-1/reward.svg)](https://make.fun/bounty/nonogram-solver-01-run-20261202?utm_source=github&utm_medium=readme&utm_campaign=nonogram-solver-01-run-20261202)

Entry for the make.fun bounty [Build the best nonogram solver](https://make.fun/bounty/nonogram-solver-01-run-20261202).

`main.ts` (Node 22, standard library only) solves all ten instances of a set
in one run, reading `/input/<id>/puzzle.txt` and writing
`/output/<id>/solution.txt` for `i001` to `i010`.

## Approach

- Exact line solving: each row and column is solved on its own with a
  forward/backward dynamic program over block placements (bitmask rows of
  reachable block counts), which finds every cell forced by that line.
- Queue propagation alternates rows and columns until a fixpoint.
- Probing: candidate unknown cells (from the least-slack lines first) are
  tried with both values; a value that propagates to a contradiction makes
  the opposite value forced. Probing stops early once several forced cells
  are found, then propagation resumes.
- Depth-first branching on the probing candidate whose two sides force the
  most cells, trying the more forcing side first.
- The budget is counted in deterministic work units (line-DP table cells),
  allocated across the ten puzzles by size with unused budget flowing to
  later puzzles, never by wall-clock time, so repeated runs on the same set
  produce byte-identical output. A format-valid grid is written for every
  instance even if its budget runs out before a full solution is found.

## License

MIT, see `LICENSE`.
