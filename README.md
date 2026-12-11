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
- `KaosLean/LorenzTrapping.lean` — discrete-Lyapunov trapping-region
  architecture for Lorenz over a parameter box (work in progress, see
  "Proof status" below): the Euler map, the Lyapunov function
  `V = x² + y² + (z − (a+b))²`, the exact discrete identity
  `V(T s) − V(s) = h·D(s) + h²·|f(s)|²` (`ring`-proved), a `trapping` theorem
  (sublevel-set invariance over a whole parameter box ⇒ bounded forever), and a
  conditional certificate `lorenzBoxA1_30_no_overflow`.
- `KaosLean/Trapping.lean` — the same trapping architecture generalized to all
  systems: a proved generic `conditional_safe` theorem (parameter-box sublevel-set
  invariance ⇒ never overflows float32) and a `<sys>_conditional_safe` theorem for
  each of the 21 polynomial systems over its reported safe-range box, with the
  invariance estimate `hinv` as an explicit open hypothesis. Ikeda, Kaplan-Yorke and
  Yu-Wang are excluded (their maps use `cos`/`exp`/`mod`, not expressible over `ℚ`).
- `docs/` — self-contained interactive explorer served by GitHub Pages:
  attractor registry with sliders, 3D/2D Plotly view, slider-reactive 2D
  stability heatmap, conditional safe-range tool, and the Lean-certified
  stability-island strips.

## Proof status — what is proved vs. empirical

This project has exactly two kinds of claims; they are never mixed:

**Kernel-checked (`decide`, verified by the Lean kernel on every CI run):**

- per-system `default_inBounds` and `default_in_…SafeRanges` /
  `default_outside_…SafeRanges` certificates (the Kaos defaults vs. the
  *reported* ranges);
- the negative invariant-box certificate `box400_not_invariant`;
- the Lorenz trapping architecture in `KaosLean/LorenzTrapping.lean`: the
  discrete Lyapunov identity `lorenzV_step_sub`, the `trapping` induction
  theorem, and the conditional certificate `lorenzBoxA1_30_no_overflow` —
  which states: *if* a sublevel set `{V ≤ R}` is invariant under the Euler map
  for every parameter in the box `a ∈ [1,30], b ∈ [1,11], c ∈ [1/2,5],
  t ∈ [1/10000, 1/50], delta ∈ [1/10,2]`, *then* no trajectory from the Kaos
  initial state ever reaches the float32 overflow threshold, for any parameter
  combination in the box.

**Not yet proved (open step):** the invariance estimates `hinv` in
`lorenzBoxA1_30_no_overflow` and in every `<sys>_conditional_safe` in
`KaosLean/Trapping.lean`. Numerical evidence shows that at
`h = t·delta` up to `0.04` no quadratic trapping ellipsoid of this form exists:
in `V(T s) − V(s) = h·D + h²·|f|²` the truncation term `h²·|f|²` scales one power
higher in `|s|` than the Lyapunov decrease `h·D`, so no polynomial Lyapunov
function can certify the discrete Euler map at fixed step size over a large
region. Closing `hinv` needs subdivided interval proofs or a sum-of-squares
certificate over the trapping region — this is the roadmap for genuine
"always safe over a parameter box" certificates for chaotic systems. Note also
that naive interval boxes can never close for Euler maps `x' = x + h·f(x)`
(the image enclosure of a box is strictly wider than the box — the wrapping
problem), so `invariant_of_subset` alone cannot certify any of the 24 systems.

**Compiler-trusted (`native_decide`, NOT kernel-checked):**
`tsucs2_default_bounded_300` (300-step boundedness at the TSUCS2 defaults).

**Empirical only (never presented as proved):** all page sweeps, heatmaps,
island strips and the "Apply safe limits" ranges in `docs/` (10000-step Euler
sweeps, failure = NaN/inf or |state| > 3.4e38). The page engine uses the
sequential in-place update order of `src/chaos.c` (matching the recorded
sweeps); the Lean `stepQ` in `InvariantBox.lean` formalizes the simultaneous
variant. Near stability boundaries, float64 browser verdicts can still differ
from the recorded float32 sweeps by 1-ulp effects. The page labels all of this
"empirical" in the UI.

## Preview page

`docs/` is served by GitHub Pages at
https://fieldeffects.github.io/kaos-lean/
(**Settings → Pages → Deploy from a branch → `main` → `/docs`**).

## Build

```sh
lake build
```
