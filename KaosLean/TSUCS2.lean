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

/-!
## Machine-checked certificates for the empirically reported stability ranges

The stability ranges reported in `notebooks/TSUCS2_Bounds.ipynb` and on the
Pages site were found numerically (Euler, 10000-step horizon, failure =
NaN/inf or |state| > 3.4e38, emulating the C `float`). Here they are encoded
over `ℚ` (outward-rounded) and the Kaos default parameters are certified
by `decide` to lie inside the standard-variant ranges and outside the
literal-variant ones.
-/

/-- Closed interval over `ℚ`. -/
structure ClosedInterval where
  lo : ℚ
  hi : ℚ
  deriving Repr

def ClosedInterval.contains (I : ClosedInterval) (x : ℚ) : Prop :=
  I.lo ≤ x ∧ x ≤ I.hi

instance ClosedInterval.instDecidableContains (I : ClosedInterval) (x : ℚ) :
    Decidable (I.contains x) := by
  unfold ClosedInterval.contains
  infer_instance

def ClosedInterval.containsBool (I : ClosedInterval) (x : ℚ) : Bool :=
  decide (I.contains x)

/-- Per-parameter safe ranges. -/
structure SafeRanges where
  a : ClosedInterval
  b : ClosedInterval
  c : ClosedInterval
  d : ClosedInterval
  e : ClosedInterval
  f : ClosedInterval
  t : ClosedInterval
  deriving Repr

def SafeRanges.contains (r : SafeRanges) (p : TSUCS2Params) : Prop :=
  r.a.contains p.a ∧ r.b.contains p.b ∧ r.c.contains p.c ∧ r.d.contains p.d ∧
  r.e.contains p.e ∧ r.f.contains p.f ∧ r.t.contains p.t

instance SafeRanges.instDecidableContains (r : SafeRanges) (p : TSUCS2Params) :
    Decidable (r.contains p) := by
  unfold SafeRanges.contains ClosedInterval.contains
  infer_instance

def SafeRanges.containsBool (r : SafeRanges) (p : TSUCS2Params) : Bool :=
  decide (r.contains p)

def SafeRanges.report (r : SafeRanges) (p : TSUCS2Params) : List (String × Bool) :=
  [ ("a", r.a.containsBool p.a)
  , ("b", r.b.containsBool p.b)
  , ("c", r.c.containsBool p.c)
  , ("d", r.d.containsBool p.d)
  , ("e", r.e.containsBool p.e)
  , ("f", r.f.containsBool p.f)
  , ("t", r.t.containsBool p.t) ]

/-- Stable ranges reported by the 1D sweeps (201 pts/param, 10000 steps) for the
standard `c*x` variant, outward-rounded to rationals. -/
def standardSafeRanges : SafeRanges :=
  { a := ⟨65 / 2, 100⟩
    b := ⟨1 / 100, 127 / 100⟩
    c := ⟨-60, 432 / 5⟩
    d := ⟨-40, 25⟩
    e := ⟨-10, 34 / 5⟩
    f := ⟨13 / 25, 73 / 100⟩
    t := ⟨1 / 10000, 9 / 1000⟩ }

/-- Certificate: the Kaos default parameters lie inside the reported
standard-variant stability ranges. -/
theorem default_in_standardSafeRanges : standardSafeRanges.contains TSUCS2Params.default := by
  decide

/-- The only literal `c*y` variant parameters with stable sweep points were
`c ∈ [-60, 4]` and `d ∈ [-40, -30.5]`. -/
def literalSafeC : ClosedInterval := ⟨-60, 4⟩
def literalSafeD : ClosedInterval := ⟨-40, -61 / 2⟩

/-- Certificates: the Kaos defaults lie outside the literal-variant ranges. -/
theorem default_c_outside_literalSafeC : ¬ literalSafeC.contains TSUCS2Params.default.c := by
  decide

theorem default_d_outside_literalSafeD : ¬ literalSafeD.contains TSUCS2Params.default.d := by
  decide

/-- Reported joint a,b,c grid bounds (21^3 scan): literal `c` band [-40, 32],
standard `c` band [-40, 40]. -/
def gridLiteralC : ClosedInterval := ⟨-40, 32⟩
def gridStandardC : ClosedInterval := ⟨-40, 40⟩

theorem default_c_outside_gridLiteralC : ¬ gridLiteralC.contains TSUCS2Params.default.c := by
  decide

/-- The default c=55 exceeds the standard grid's stable-band maximum of 40
(1D sweeps show c=55 itself is stable; the grid band is the min/max over
stable grid points). -/
theorem default_c_above_gridStandardC : gridStandardC.hi < TSUCS2Params.default.c := by
  decide

/-- Structural fact behind the literal-variant divergence: with `c + d > 0`,
`t > 0`, `y > 0` and `x*z ≤ 0`, one literal Euler step strictly increases `y`. -/
theorem literal_step_y_grows (t c d x y z : ℚ)
    (ht : 0 < t) (hcd : 0 < c + d) (hy : 0 < y) (hxz : x * z ≤ 0) :
    y < y + t * ((c + d) * y - x * z) := by
  have h1 : 0 < (c + d) * y := mul_pos hcd hy
  have h2 : 0 ≤ -(x * z) := by
    have h := sub_nonneg.mpr hxz
    rwa [zero_sub] at h
  have h3 : (c + d) * y ≤ (c + d) * y - x * z := by
    rw [sub_eq_add_neg]
    exact le_add_of_nonneg_right h2
  have h4 : 0 < (c + d) * y - x * z := lt_of_lt_of_le h1 h3
  have h5 : 0 < t * ((c + d) * y - x * z) := mul_pos ht h4
  have h6 : y + 0 < y + t * ((c + d) * y - x * z) := add_lt_add_left h5 y
  rwa [add_zero] at h6

/-- For the Kaos defaults, `c + d = 75 > 0`, the premise of the lemma above. -/
example : (0 : ℚ) < TSUCS2Params.default.c + TSUCS2Params.default.d := by
  decide

#eval standardSafeRanges.report TSUCS2Params.default
#eval standardSafeRanges.containsBool TSUCS2Params.default
#eval literalSafeC.containsBool TSUCS2Params.default.c
#eval literalSafeD.containsBool TSUCS2Params.default.d

end Kaos
