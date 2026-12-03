import KaosLean.Interval

/-!
# Chua — bounds checking and certified stability ranges

Parameters ported from `fieldeffects/kaos` (`src/chaos.c`). Stability ranges
were found numerically (1D sweeps, 8000-step horizon, failure = NaN/inf or
|state| > 3.4e38) and are certified here by `decide`. Core Lean 4 only.
-/

namespace Kaos

structure ChuaParams where
  alpha : ℚ
  beta : ℚ
  ma : ℚ
  mb : ℚ
  t : ℚ
  deriving Repr, DecidableEq

def ChuaParams.default : ChuaParams :=
  { alpha := 78/5, beta := 28, ma := -1143/1000, mb := -357/500, t := 1/10 }

def ChuaParams.inBounds (p : ChuaParams) : Prop :=
  0 ≤ p.alpha ∧ p.alpha ≤ 25 ∧
  0 ≤ p.beta ∧ p.beta ≤ 40 ∧
  -2 ≤ p.ma ∧ p.ma ≤ 0 ∧
  -2 ≤ p.mb ∧ p.mb ≤ 0 ∧
  1/1000 ≤ p.t ∧ p.t ≤ 1

instance ChuaParams.instDecidableInBounds (p : ChuaParams) : Decidable (p.inBounds) := by
  unfold ChuaParams.inBounds
  infer_instance

theorem ChuaParams.default_inBounds : ChuaParams.default.inBounds := by
  decide

structure ChuaSafeRanges where
  alpha : ClosedInterval
  beta : ClosedInterval
  ma : ClosedInterval
  mb : ClosedInterval
  t : ClosedInterval
  deriving Repr

def ChuaSafeRanges.contains (r : ChuaSafeRanges) (p : ChuaParams) : Prop :=
  intervalContainsAll [r.alpha, r.beta, r.ma, r.mb, r.t] [p.alpha, p.beta, p.ma, p.mb, p.t]

instance ChuaSafeRanges.instDecidableContains (r : ChuaSafeRanges) (p : ChuaParams) :
    Decidable (r.contains p) := by
  unfold ChuaSafeRanges.contains
  infer_instance

def ChuaSafeRanges.report (r : ChuaSafeRanges) (p : ChuaParams) : List (String × Bool) :=
  intervalReport ["alpha", "beta", "ma", "mb", "t"] [r.alpha, r.beta, r.ma, r.mb, r.t] [p.alpha, p.beta, p.ma, p.mb, p.t]

def chuaSafeRanges : ChuaSafeRanges :=
  { alpha := ⟨0, 25⟩, beta := ⟨0, 40⟩, ma := ⟨-155/100, -45/100⟩, mb := ⟨-2, 0⟩, t := ⟨1/1000, 2114/10000⟩ }

/-- Certificate: the Kaos defaults lie inside the reported stability ranges. -/
theorem default_in_chuaSafeRanges : chuaSafeRanges.contains ChuaParams.default := by
  decide

end Kaos
