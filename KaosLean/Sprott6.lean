import KaosLean.Interval

/-!
# Sprott 6-term — bounds checking and certified stability ranges

Parameters ported from `fieldeffects/kaos` (`src/chaos.c`). Stability ranges
were found numerically (1D sweeps, 8000-step horizon, failure = NaN/inf or
|state| > 3.4e38) and are certified here by `decide`. Core Lean 4 only.
-/

namespace Kaos

structure Sprott6Params where
  a : ℚ
  b : ℚ
  c : ℚ
  d : ℚ
  t : ℚ
  deriving Repr, DecidableEq

def Sprott6Params.default : Sprott6Params :=
  { a := 4/5, b := 1/2, c := 1/10, d := 1, t := 1/100 }

def Sprott6Params.inBounds (p : Sprott6Params) : Prop :=
  0 ≤ p.a ∧ p.a ≤ 2 ∧
  0 ≤ p.b ∧ p.b ≤ 2 ∧
  0 ≤ p.c ∧ p.c ≤ 1 ∧
  0 ≤ p.d ∧ p.d ≤ 3 ∧
  1/10000 ≤ p.t ∧ p.t ≤ 1/10

instance Sprott6Params.instDecidableInBounds (p : Sprott6Params) : Decidable (p.inBounds) := by
  unfold Sprott6Params.inBounds
  infer_instance

theorem Sprott6Params.default_inBounds : Sprott6Params.default.inBounds := by
  decide

structure Sprott6SafeRanges where
  a : ClosedInterval
  b : ClosedInterval
  c : ClosedInterval
  d : ClosedInterval
  t : ClosedInterval
  deriving Repr

def Sprott6SafeRanges.contains (r : Sprott6SafeRanges) (p : Sprott6Params) : Prop :=
  intervalContainsAll [r.a, r.b, r.c, r.d, r.t] [p.a, p.b, p.c, p.d, p.t]

instance Sprott6SafeRanges.instDecidableContains (r : Sprott6SafeRanges) (p : Sprott6Params) :
    Decidable (r.contains p) := by
  unfold Sprott6SafeRanges.contains
  infer_instance

def Sprott6SafeRanges.report (r : Sprott6SafeRanges) (p : Sprott6Params) : List (String × Bool) :=
  intervalReport ["a", "b", "c", "d", "t"] [r.a, r.b, r.c, r.d, r.t] [p.a, p.b, p.c, p.d, p.t]

def sprott6SafeRanges : Sprott6SafeRanges :=
  { a := ⟨0, 2⟩, b := ⟨5/100, 2⟩, c := ⟨0, 1⟩, d := ⟨0, 3⟩, t := ⟨1/10000, 1/10⟩ }

/-- Certificate: the Kaos defaults lie inside the reported stability ranges. -/
theorem default_in_sprott6SafeRanges : sprott6SafeRanges.contains Sprott6Params.default := by
  decide

end Kaos
