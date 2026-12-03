# kaos-lean

Lean 4 formalization of dynamical systems from the [Kaos](https://github.com/fieldeffects/kaos) repo.

## Contents

- `KaosLean/TSUCS2.lean` — Three-Scroll Unified Chaotic System (TSUCS2) parameters
  (ported from `src/chaos.c` in Kaos) with decidable bounds checking:
  a `TSUCS2Params.inBounds` predicate, a boolean `check`, a per-parameter
  `report`, and a `decide`-verified theorem that the default parameters
  satisfy the bounds. Dependency-free (Lean 4 core only; parameters are
  modeled over `ℚ` so the C decimal literals are exact and checks decidable).
  Also contains machine-checked certificates for the empirically reported
  stability ranges (`standardSafeRanges`, `default_in_standardSafeRanges`,
  literal-variant exclusions, and a one-step instability lemma for the
  literal `c*y` variant) — all proved by `decide` / core lemmas.
- `KaosLean/Lorenz.lean` — same structure for the Lorenz system (bounds check +
  `decide`-proved certificate `default_in_lorenzSafeRanges`).
- `docs/` — self-contained interactive preview page for GitHub Pages: attractor
  registry with sliders, orthographic 3D Plotly view, slider-reactive 2D
  stability heatmap, and the Lean-certified stability-islands map.

## Preview page

`docs/` is served by GitHub Pages at
`https://fieldeffects.github.io/kaos-lean/`
(enable in **Settings → Pages → Deploy from a branch → `main` → `/docs`**).

## Build

```sh
lake build
```
