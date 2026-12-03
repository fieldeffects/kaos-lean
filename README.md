# kaos-lean

Lean 4 formalization of the dynamical systems from the [Kaos](https://github.com/fieldeffects/kaos)
repo, plus an interactive explorer for the certified and empirical stability data.

## Contents

- `KaosLean/Interval.lean` — shared `ClosedInterval` over `ℚ` (decidable
  membership, an explicit empty interval) plus generic helpers that turn
  parallel lists of intervals and parameter values into a decidable
  containment predicate and a per-parameter report. Core Lean 4 only.
- `KaosLean/<System>.lean` — one module per attractor (24 systems; Julia from
  upstream Kaos is not ported yet). Each module has parameters ported from
  `src/chaos.c` in Kaos, modeled over `ℚ` so the C decimal literals are exact
  and checks decidable, with a `decide`-proved `default_inBounds` and a
  `decide`-proved safe-range certificate: `default_in_…SafeRanges` where the
  Kaos defaults are stable, `default_outside_…SafeRanges` where they are not.
  Core Lean 4 only.
- `KaosLean/InvariantBox.lean` — Mathlib-based interval-arithmetic
  invariant-box prover: soundness lemmas for interval add/sub/mul, a generic
  `invariant_of_subset` theorem, and two TSUCS2 certificates — a `decide`-proved
  negative certificate (the image enclosure of [-400,400]³ at the defaults is
  not contained in the box, so naive boxes cannot certify the chaotic regime)
  and a 300-step boundedness certificate proved by `native_decide`.
- `docs/` — self-contained interactive explorer served by GitHub Pages:
  attractor registry with sliders, 3D/2D Plotly view, slider-reactive 2D
  stability heatmap, conditional safe-range tool, and the Lean-certified
  stability-island strips.

## Trust levels

- `decide` proofs are kernel-checked on every CI run.
- `native_decide` proofs (`tsucs2_default_bounded_300` in
  `KaosLean/InvariantBox.lean`) are compiler-trusted evaluation and are **not**
  verified by the Lean kernel.
- The stability ranges themselves are empirical (Euler sweeps at a fixed
  horizon, failure = NaN/inf or |state| > 3.4e38 emulating the C `float`); the
  Lean theorems certify where the Kaos defaults sit relative to those ranges,
  not that the ranges are safe.

## Preview page

`docs/` is served by GitHub Pages at
https://fieldeffects.github.io/kaos-lean/
(**Settings → Pages → Deploy from a branch → `main` → `/docs`**).

## Build

```sh
lake build
```
