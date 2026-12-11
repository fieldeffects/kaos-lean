# Attractor sources — gathering more systems (license-checked)

Goal: grow the collection beyond the 24 ported systems (+ unported Julia from
upstream Kaos) using only sources whose license we can respect. **ResearchGate
and similar walled gardens are not scraped**: their pages are access-controlled
and scraping violates their terms. Instead we use the publisher/arXiv
preprint of each paper, the authors' own public pages, or permissively
licensed code/data repositories. Mathematical equations are facts and are not
copyrightable; we always cite the original paper, and we only copy code or
data from repositories with an explicit permissive license.

## Verified open sources

| Source | License (verified via GitHub API / site footer) | What it gives us |
|---|---|---|
| [GilpinLab/dysts](https://github.com/GilpinLab/dysts) (`chaotic_attractors.json` + flows module) | Apache-2.0 | 222 continuous-time systems + discrete maps, each with default parameters, initial conditions, and a citation. Includes all systems from the Jür­gen Meier and J. C. Sprott web collections. Paper: Gilpin, "Chaos as an interpretable benchmark…", NeurIPS 2021 Datasets (arXiv:2110.05266, open access). |
| [vdesmond/attractors](https://github.com/vdesmond/attractors) | MIT | 20+ curated attractors, Python package with registries. |
| [Sakeeb91/attractor-atlas](https://github.com/Sakeeb91/attractor-atlas) | MIT | New certified attractors (Naiad, Aurelia, Cassiopea) + comparison vs the dysts catalog. |
| [s373/ofxAChaosLib](https://github.com/s373/ofxAChaosLib) | MIT | A-Chaos Lib, a Max/openFrameworks attractor library (extends Richard Dudas' Chaos Collection). |
| [fieldeffects/kaos](https://github.com/fieldeffects/kaos) (upstream, read-only) | MIT | The 24 systems already ported; **Julia** (`julia_init`/`julia_iterate`, chaos.c:595) is still unported. |
| Wikipedia — [List of chaotic maps](https://en.wikipedia.org/wiki/List_of_chaotic_maps), [Category:Chaotic maps](https://en.wikipedia.org/wiki/Category:Chaotic_maps) | CC BY-SA 4.0 | Catalog of named systems with references. Copy text only with attribution + share-alike; equations cited to originals. |
| Scholarpedia (e.g. [Attractor](http://www.scholarpedia.org/article/Attractor), [Chaos topology](http://www.scholarpedia.org/article/Chaos_topology)) | CC BY-NC-SA 3.0 | Peer-reviewed articles on specific attractors. |
| Sprott's site, [Common Chaotic Systems](https://sprott.physics.wisc.edu/chaos/comchaos.htm) + paper PDFs | Publicly posted by the author, but **no open license** — cite the papers instead of copying the page | 62-case list = Appendix A of Sprott, *Chaos and Time-Series Analysis*; key papers: Phys. Rev. E 50, R647 (1994); Phys. Lett. A 259, 240 (1999); Am. J. Phys. 68, 758 (2000). |
| Jafari, Sprott, Hashemi Golpayegani, Phys. Lett. A 377, 699–702 (2013) | Paper; public PDF at sprott.physics.wisc.edu/pubs/paper392.pdf | Catalog of 17 elementary quadratic chaotic flows **with no equilibria** (NE1–NE17). |
| Paul Bourke's fractal/attractor pages (Clifford, de Jong, Sprott, Lyapunov…) | **© Paul Bourke, all rights reserved** — do not copy his pages or code | Reference only; take equations from the cited original papers. |

## Candidate new systems to port (not yet in the 24)

All polynomial over ℚ where noted ⇒ compatible with the `decide`-proved
`inBounds`/safe-range certificates and the `Trapping.lean` conditional-safe
pipeline. Systems with `sin`/`cos`/`exp`/delay terms are explorer-only, like
the existing Ikeda/Kaplan-Yorke/Yu-Wang modules.

| System | Type | Source (cite this) | Lean pipeline |
|---|---|---|---|
| Julia set map | discrete 2D (complex) | upstream Kaos `chaos.c:595` (MIT); also Wikipedia CC BY-SA | port from chaos.c; complex map, explorer + bounds only |
| Thomas (cyclically symmetric) | 3D flow, `ẋ = −b x + sin y` etc. | Thomas, IJBC 9, 1179 (1999); in dysts (Apache-2.0) | transcendental (sin) ⇒ explorer-only |
| Chen system (not Chen–Lee) | 3D flow, `a=35, b=3, c=28` | Chen & Ueta, IJBC 9, 867 (1999); dysts | polynomial ⇒ full certificates |
| Lü system | 3D flow, `a=36, b=3, c=20` | Lü, Chen, Cheng, IJBC 12, 1 (2002); dysts | polynomial ⇒ full certificates |
| Burke–Shaw | 3D flow (conservative, no equilibria) | Burke & Shaw (1984); Sprott list; dysts | polynomial ⇒ full certificates |
| Sprott cases B–S (beyond the 4 already ported) | 3D flows / jerk equations | Sprott, Phys. Rev. E 50, R647 (1994); Linz & Sprott, Phys. Lett. A 259, 240 (1999); dysts JSON has exact equations | polynomial ⇒ full certificates |
| Jafari–Sprott–Golpayegani NE1–NE17 | 3D quadratic flows, no equilibria | Phys. Lett. A 377, 699 (2013); dysts | polynomial ⇒ full certificates |
| Nosé–Hoover oscillator | 3D flow | Nosé, Mol. Phys. / J. Chem. Phys. (1984–85); dysts | polynomial ⇒ full certificates |
| Newton–Leipnik | 3D flow | Leipnik & Newton, Phys. Lett. A 86, 63 (1981); dysts | polynomial ⇒ full certificates |
| Rössler 4D hyperchaos | 4D flow | Rössler, Phys. Lett. A 71, 155 (1979) | polynomial ⇒ full certificates |
| Chen / Lü / Lu hyperchaotic 4D systems | 4D flows | Chen & Ueta (1999); Lü et al. (2002); Lu et al. (2002); dysts | polynomial ⇒ full certificates |
| Ueda (Duffing–Ueda) oscillator | driven 2nd-order | Ueda, Springer LNPhysics 39 (1979); dysts | `sin` forcing ⇒ explorer-only |
| de Jong, Clifford, Tinkerbell, Lozi, Bogdanov, Gumowski–Mira maps | discrete 2D maps | Pickover (1989–); de Jong; Tinkerbell (Kowalik); Lozi (1978); Bogdanov (1981); Gumowski–Mira (1980); all listed on Wikipedia CC BY-SA | polynomial/trig maps; bounds + explorer |
| Mackey–Glass | delay differential equation | Mackey & Glass, J. Theor. Biol. 75, 481 (1979); Wikipedia CC BY-SA | DDE ⇒ explorer-only |
| Kuramoto–Sivashinsky | PDE | Kuramoto (1976); Tsujimoto & Sivashinsky (1978); Wikipedia | PDE — out of scope for the ODE/map explorer |

## How to add one (per repo architecture)

1. Take equations/parameters from an Apache-2.0/MIT source (dysts JSON,
   vdesmond/attractors) or transcribe from the cited paper — never from
   ResearchGate, academia.edu, or Paul Bourke's © pages.
2. Add one `KaosLean/<System>.lean` module (params over ℚ, `default`,
   `inBounds`/`check`/`report`, `decide`-proved bounds + safe-range
   certificate) and one entry in `docs/data/attractors.js`.
3. Keep the Lean-vs-empirical bounds distinction from the README: only the
   Lean `decide`/`native_decide` results are machine-checked.
