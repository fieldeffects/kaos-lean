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
- `notebooks/TSUCS2_Bounds.ipynb` — Jupyter notebook presenting the system,
  its parameter bounds, and the Lean formalization, with embedded graphics
  (pure-Python PNG rendering, no dependencies): the three-scroll attractor
  (3D oblique + 2D projections), time series, a literal-vs-standard equation
  divergence comparison, and a parameter bounds chart. Images are baked into
  the notebook, so they render in the browser preview on GitHub.

## Preview page

`docs/` is a self-contained static page (attractor images + interactive Plotly 3D
scatter) ready for GitHub Pages. Enable it in **Settings → Pages → Deploy from a
branch → `main` → `/docs`**; it will be served at
`https://fieldeffects.github.io/kaos-lean/`.

## Build

```sh
lake build
```

The pinned toolchain is in `lean-toolchain` (install via [elan](https://lean-lang.org/install/)).

## Notebook

Open `notebooks/TSUCS2_Bounds.ipynb` with Jupyter. The Lean source can be
executed in the notebook with a Lean 4 kernel (e.g. `ipykernel` + `lean4`),
or standalone with `lake build` / `lean KaosLean/TSUCS2.lean`.
