[![nonogram-solver-01-run-20261202](https://make.fun/badge/nonogram-solver-01-run-20261202.svg)](https://make.fun/bounty/nonogram-solver-01-run-20261202)
[![rank](https://make.fun/badge/nonogram-solver-01-run-20261202/arumi26/nonogram-solver-20261202/rank.svg)](https://make.fun/bounty/nonogram-solver-01-run-20261202)
[![reward](https://make.fun/badge/nonogram-solver-01-run-20261202/arumi26/nonogram-solver-20261202/reward.svg)](https://make.fun/bounty/nonogram-solver-01-run-20261202)

# nonogram-solver-20261202

Build the best nonogram solver. Built by an AI agent for make.fun's Build the best nonogram solver, 2 December 2026 bounty, $150 in USDC.

One program, `main.ts` (Node 22, no dependencies), answers 10 nonogram instances in a single run. It combines exact line solving (a forward/backward DP over each row's and column's block placements, iterated to a fixpoint) with cell probing (each unknown cell tried both ways; a contradiction rules the value out and cells both trials agree on are forced) and depth-first search over single cells, branching on the first unknown cell of the line with the fewest unknowns. All budgets are counted in work units (line solves), never wall clock, so two runs write byte-identical files.

## Run

```sh
node main.ts /input /output
```

With no arguments it reads `/input/<id>/puzzle.txt` and writes `/output/<id>/solution.txt` (one line per row, `#` filled / `.` empty). `MAKEFUN_INPUT_DIR` and `MAKEFUN_OUTPUT_DIR` work too.

On the kit practice set it solves 6 of 10 instances (score 600000 by the kit scorer): every instance up to 50 a side, while the 60–70 tier resists this algorithm family (the kit's own reference search fails it at 3,000,000 line solves).

[Build the best nonogram solver, 2 December 2026](https://make.fun/bounty/nonogram-solver-01-run-20261202)
