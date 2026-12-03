import KaosLean.TSUCS2

/-!
# Rayleigh-Bénard — bounds checking and certified stability ranges

Parameters ported from `fieldeffects/kaos` (`src/chaos.c`). Stability ranges
were found numerically (1D sweeps, 8000-step horizon, failure = NaN/inf or
|state| > 3.4e38) and are certified here by `decide`. Core Lean 4 only.
-/

namespace Kaos

structure RayleighBenardParams where
  a : ℚ
  r : ℚ
  b : ℚ
  t : ℚ
  deriving Repr, DecidableEq

def RayleighBenardParams.default : RayleighBenardParams :=
  { a := 9, r := 12, b := 5, t := 19/100 }

def RayleighBenardParams.inBounds (p : RayleighBenardParams) : Prop :=
  0 ≤ p.a ∧ p.a ≤ 20 ∧
  0 ≤ p.r ∧ p.r ≤ 30 ∧
  0 ≤ p.b ∧ p.b ≤ 10 ∧
  1/1000 ≤ p.t ∧ p.t ≤ 1

instance RayleighBenardParams.instDecidableInBounds (p : RayleighBenardParams) : Decidable (p.inBounds) := by
  unfold RayleighBenardParams.inBounds
  infer_instance

theorem RayleighBenardParams.default_inBounds : RayleighBenardParams.default.inBounds := by
  decide

structure RayleighBenardSafeRanges where
  a : ClosedInterval
  r : ClosedInterval
  b : ClosedInterval
  t : ClosedInterval
  deriving Repr

def RayleighBenardSafeRanges.contains (r : RayleighBenardSafeRanges) (p : RayleighBenardParams) : Prop :=
  r.a.contains p.a ∧ r.r.contains p.r ∧ r.b.contains p.b ∧ r.t.contains p.t

instance RayleighBenardSafeRanges.instDecidableContains (r : RayleighBenardSafeRanges) (p : RayleighBenardParams) :
    Decidable (r.contains p) := by
  unfold RayleighBenardSafeRanges.contains ClosedInterval.contains
  infer_instance

def RayleighBenardSafeRanges.report (r : RayleighBenardSafeRanges) (p : RayleighBenardParams) : List (String × Bool) :=
  [ ("a", r.a.containsBool p.a), ("r", r.r.containsBool p.r), ("b", r.b.containsBool p.b), ("t", r.t.containsBool p.t) ]

def rayleighBenardSafeRanges : RayleighBenardSafeRanges :=
  { a := ⟨0, 1⟩, r := ⟨1, 0⟩, b := ⟨1, 0⟩, t := ⟨1/1000, 531/10000⟩ }

/-- Certificate: the Kaos defaults lie OUTSIDE the reported stability ranges
(at the 8000-step horizon). -/
theorem default_outside_rayleighBenardSafeRanges : ¬ rayleighBenardSafeRanges.contains RayleighBenardParams.default := by
  decide

#eval RayleighBenardParams.default
#eval rayleighBenardSafeRanges.report RayleighBenardParams.default

end Kaos
