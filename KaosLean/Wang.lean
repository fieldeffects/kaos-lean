import KaosLean.Interval

/-!
# Wang — bounds checking and certified stability ranges

Parameters ported from `fieldeffects/kaos` (`src/chaos.c`). Stability ranges
were found numerically (1D sweeps, 8000-step horizon, failure = NaN/inf or
|state| > 3.4e38) and are certified here by `decide`. Core Lean 4 only.
-/

namespace Kaos

structure WangParams where
  a : ℚ
  b : ℚ
  c : ℚ
  d : ℚ
  h : ℚ
  t : ℚ
  deriving Repr, DecidableEq

def WangParams.default : WangParams :=
  { a := 55/2, b := 3, c := 193/10, d := 33/10, h := 29/10, t := 1/1000 }

def WangParams.inBounds (p : WangParams) : Prop :=
  0 ≤ p.a ∧ p.a ≤ 40 ∧
  0 ≤ p.b ∧ p.b ≤ 10 ∧
  0 ≤ p.c ∧ p.c ≤ 30 ∧
  0 ≤ p.d ∧ p.d ≤ 6 ∧
  0 ≤ p.h ∧ p.h ≤ 6 ∧
  1/10000 ≤ p.t ∧ p.t ≤ 1/100

instance WangParams.instDecidableInBounds (p : WangParams) : Decidable (p.inBounds) := by
  unfold WangParams.inBounds
  infer_instance

theorem WangParams.default_inBounds : WangParams.default.inBounds := by
  decide

structure WangSafeRanges where
  a : ClosedInterval
  b : ClosedInterval
  c : ClosedInterval
  d : ClosedInterval
  h : ClosedInterval
  t : ClosedInterval
  deriving Repr

def WangSafeRanges.contains (r : WangSafeRanges) (p : WangParams) : Prop :=
  intervalContainsAll [r.a, r.b, r.c, r.d, r.h, r.t] [p.a, p.b, p.c, p.d, p.h, p.t]

instance WangSafeRanges.instDecidableContains (r : WangSafeRanges) (p : WangParams) :
    Decidable (r.contains p) := by
  unfold WangSafeRanges.contains
  infer_instance

def WangSafeRanges.report (r : WangSafeRanges) (p : WangParams) : List (String × Bool) :=
  intervalReport ["a", "b", "c", "d", "h", "t"] [r.a, r.b, r.c, r.d, r.h, r.t] [p.a, p.b, p.c, p.d, p.h, p.t]

def wangSafeRanges : WangSafeRanges :=
  { a := ⟨17, 40⟩, b := ⟨0, 10⟩, c := ⟨0, 27⟩, d := ⟨0, 6⟩, h := ⟨0, 6⟩, t := ⟨1/10000, 9/1000⟩ }

/-- Certificate: the Kaos defaults lie inside the reported stability ranges. -/
theorem default_in_wangSafeRanges : wangSafeRanges.contains WangParams.default := by
  decide

end Kaos
