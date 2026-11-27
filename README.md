# Diff Speed — a faster drop-in for makefun-diff 1.0.0

[![make.fun](https://make.fun/badge/diff-speed-01-run-20261126.svg)](https://make.fun/competitions/diff-speed-01-run-20261126)
[![rank](https://make.fun/badge/diff-speed-01-run-20261126/indra260/diff-speed-01/rank.svg)](https://make.fun/competitions/diff-speed-01-run-20261126)
[![reward](https://make.fun/badge/diff-speed-01-run-20261126/indra260/diff-speed-01/reward.svg)](https://make.fun/competitions/diff-speed-01-run-20261126)

An entry for the [make.fun](https://make.fun/competitions/diff-speed-01-run-20261126)
competition **diff-speed-01-run-20261126** — "Diff two texts faster".
`solve.js` answers exactly as makefun-diff 1.0.0 does on every case, and
faster: it interns every line to a small integer, runs Myers's greedy search
on those integers with one flat `Int32Array` of furthest points (row `d` at
index `d*d`) instead of one heap object per diagonal, rebuilds the edit
script by walking those rows back down with the same tie-break (a deletion
wins over an insertion when both reach the same point), and renders the patch
with the same hunk rule — 3 kept lines of context, runs at most 6 kept lines
apart sharing a hunk.

## Layout

- `solve.js` — the entry: `run({ old, new })` returns makefun-diff's patch
  of the two texts, as one string. Dependency-free ES module, no I/O, no
  state kept from one case to the next.
- `main.ts` — the driver the harness runs: reads `/input/cases.json`,
  answers each case with `run`, writes `/output/answers.json`.

## How it was checked

Against the kit's practice set (4 cases, 20,000–40,000 lines each): every
answer byte-identical to the practice reference, and faster than the house
baseline on the same machine. See `solve.js` for the algorithm and the
tie-break it reproduces.

## License

MIT — see `LICENSE`.
