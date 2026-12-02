/-!
# TSUCS2 parameter bounds checking

Formalization of the Three-Scroll Unified Chaotic System (TSUCS2) parameters
from the Kaos repo (`fieldeffects/kaos`, `src/chaos.c:253-273`,
`src/chaos.h:215-232`, `src/chaos.hpp:293-315`), together with decidable
bounds checking of those parameters.

Parameters are modeled over `ℚ` so the decimal literals from the C source
(`0.16`, `1.833`, `0.65`, `0.001`) are represented exactly and bounds checks
are decidable. The formalization is dependency-free (Lean 4 core only).
-/

namespace Kaos

/-- Parameters of the Three-Scroll Unified Chaotic System (TSUCS2):
`a b c d e f` are the system coefficients and `t` the integration timestep. -/
structure TSUCS2Params where
  a : ℚ
  b : ℚ
  c : ℚ
  d : ℚ
  e : ℚ
  f : ℚ
  t : ℚ
  deriving Repr, DecidableEq

/-- Default parameters, ported from `tsucs2_init` in `src/chaos.c` of the Kaos repo. -/
def TSUCS2Params.default : TSUCS2Params :=
  { a := 40
    b := 16 / 100
    c := 55
    d := 20
    e := 1833 / 1000
    f := 65 / 100
    t := 1 / 1000 }

/-- Validity bounds for TSUCS2 parameters: every system coefficient must be
strictly positive and within its ceiling, and the timestep must lie in `(0, 1]`. -/
def TSUCS2Params.inBounds (p : TSUCS2Params) : Prop :=
  0 < p.a ∧ p.a ≤ 100 ∧
  0 < p.b ∧ p.b ≤ 1 ∧
  0 < p.c ∧ p.c ≤ 100 ∧
  0 < p.d ∧ p.d ≤ 100 ∧
  0 < p.e ∧ p.e ≤ 10 ∧
  0 < p.f ∧ p.f ≤ 1 ∧
  0 < p.t ∧ p.t ≤ 1

instance TSUCS2Params.instDecidableInBounds (p : TSUCS2Params) : Decidable (p.inBounds) := by
  unfold TSUCS2Params.inBounds
  infer_instance

/-- The default parameters from the Kaos repo satisfy the validity bounds. -/
theorem TSUCS2Params.default_inBounds : TSUCS2Params.default.inBounds := by
  decide

/-- Boolean bounds check, for runtime-style use. -/
def TSUCS2Params.check (p : TSUCS2Params) : Bool :=
  decide (p.inBounds)

/-- Per-parameter bounds report. -/
def TSUCS2Params.report (p : TSUCS2Params) : List (String × Bool) :=
  [ ("a in (0, 100]", decide (0 < p.a ∧ p.a ≤ 100))
  , ("b in (0, 1]",   decide (0 < p.b ∧ p.b ≤ 1))
  , ("c in (0, 100]", decide (0 < p.c ∧ p.c ≤ 100))
  , ("d in (0, 100]", decide (0 < p.d ∧ p.d ≤ 100))
  , ("e in (0, 10]",  decide (0 < p.e ∧ p.e ≤ 10))
  , ("f in (0, 1]",   decide (0 < p.f ∧ p.f ≤ 1))
  , ("t in (0, 1]",   decide (0 < p.t ∧ p.t ≤ 1)) ]

example : TSUCS2Params.check TSUCS2Params.default = true := by
  decide

example : TSUCS2Params.check { TSUCS2Params.default with a := -1 } = false := by
  decide

example : TSUCS2Params.check { TSUCS2Params.default with t := 0 } = false := by
  decide

#eval TSUCS2Params.default
#eval TSUCS2Params.check TSUCS2Params.default
#eval TSUCS2Params.report TSUCS2Params.default

end Kaos
