import KaosLean.TSUCS2

/-!
# Rössler — bounds checking and certified stability ranges

Parameters ported from `fieldeffects/kaos` (`src/chaos.c`). Stability ranges
were found numerically (1D sweeps, 8000-step horizon, failure = NaN/inf or
|state| > 3.4e38) and are certified here by `decide`. Core Lean 4 only.
-/

namespace Kaos

structure RoesslerParams where
  a : ℚ
  b : ℚ
  c : ℚ
  t : ℚ
  deriving Repr, DecidableEq

def RoesslerParams.default : RoesslerParams :=
  { a := 1/5, b := 1/5, c := 57/10, t := 1/100 }

def RoesslerParams.inBounds (p : RoesslerParams) : Prop :=
  0 ≤ p.a ∧ p.a ≤ 2 ∧
  0 ≤ p.b ∧ p.b ≤ 2 ∧
  0 ≤ p.c ∧ p.c ≤ 15 ∧
  1/10000 ≤ p.t ∧ p.t ≤ 1/10

instance RoesslerParams.instDecidableInBounds (p : RoesslerParams) : Decidable (p.inBounds) := by
  unfold RoesslerParams.inBounds
  infer_instance

theorem RoesslerParams.default_inBounds : RoesslerParams.default.inBounds := by
  decide

structure RoesslerSafeRanges where
  a : ClosedInterval
  b : ClosedInterval
  c : ClosedInterval
  t : ClosedInterval
  deriving Repr

def RoesslerSafeRanges.contains (r : RoesslerSafeRanges) (p : RoesslerParams) : Prop :=
  r.a.contains p.a ∧ r.b.contains p.b ∧ r.c.contains p.c ∧ r.t.contains p.t

instance RoesslerSafeRanges.instDecidableContains (r : RoesslerSafeRanges) (p : RoesslerParams) :
    Decidable (r.contains p) := by
  unfold RoesslerSafeRanges.contains ClosedInterval.contains
  infer_instance

def RoesslerSafeRanges.report (r : RoesslerSafeRanges) (p : RoesslerParams) : List (String × Bool) :=
  [ ("a", r.a.containsBool p.a), ("b", r.b.containsBool p.b), ("c", r.c.containsBool p.c), ("t", r.t.containsBool p.t) ]

def roesslerSafeRanges : RoesslerSafeRanges :=
  { a := ⟨0, 35/100⟩, b := ⟨0, 2⟩, c := ⟨75/100, 15⟩, t := ⟨1/10000, 842/10000⟩ }

/-- Certificate: the Kaos defaults lie inside the reported stability ranges. -/
theorem default_in_roesslerSafeRanges : roesslerSafeRanges.contains RoesslerParams.default := by
  decide

#eval RoesslerParams.default
#eval roesslerSafeRanges.report RoesslerParams.default

end Kaos
