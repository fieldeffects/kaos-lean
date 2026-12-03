import KaosLean.TSUCS2

/-!
# Rabinovich-Fabrikant — bounds checking and certified stability ranges

Parameters ported from `fieldeffects/kaos` (`src/chaos.c`). Stability ranges
were found numerically (1D sweeps, 8000-step horizon, failure = NaN/inf or
|state| > 3.4e38) and are certified here by `decide`. Core Lean 4 only.
-/

namespace Kaos

structure RabinovichFabrikantParams where
  theta : ℚ
  alpha : ℚ
  t : ℚ
  deriving Repr, DecidableEq

def RabinovichFabrikantParams.default : RabinovichFabrikantParams :=
  { theta := 87/100, alpha := 11/10, t := 1/100 }

def RabinovichFabrikantParams.inBounds (p : RabinovichFabrikantParams) : Prop :=
  0 ≤ p.theta ∧ p.theta ≤ 2 ∧
  0 ≤ p.alpha ∧ p.alpha ≤ 3 ∧
  1/10000 ≤ p.t ∧ p.t ≤ 1/10

instance RabinovichFabrikantParams.instDecidableInBounds (p : RabinovichFabrikantParams) : Decidable (p.inBounds) := by
  unfold RabinovichFabrikantParams.inBounds
  infer_instance

theorem RabinovichFabrikantParams.default_inBounds : RabinovichFabrikantParams.default.inBounds := by
  decide

structure RabinovichFabrikantSafeRanges where
  theta : ClosedInterval
  alpha : ClosedInterval
  t : ClosedInterval
  deriving Repr

def RabinovichFabrikantSafeRanges.contains (r : RabinovichFabrikantSafeRanges) (p : RabinovichFabrikantParams) : Prop :=
  r.theta.contains p.theta ∧ r.alpha.contains p.alpha ∧ r.t.contains p.t

instance RabinovichFabrikantSafeRanges.instDecidableContains (r : RabinovichFabrikantSafeRanges) (p : RabinovichFabrikantParams) :
    Decidable (r.contains p) := by
  unfold RabinovichFabrikantSafeRanges.contains ClosedInterval.contains
  infer_instance

def RabinovichFabrikantSafeRanges.report (r : RabinovichFabrikantSafeRanges) (p : RabinovichFabrikantParams) : List (String × Bool) :=
  [ ("theta", r.theta.containsBool p.theta), ("alpha", r.alpha.containsBool p.alpha), ("t", r.t.containsBool p.t) ]

def rabinovichFabrikantSafeRanges : RabinovichFabrikantSafeRanges :=
  { theta := ⟨0, 4/10⟩, alpha := ⟨1, 0⟩, t := ⟨1/10000, 8/10000⟩ }

/-- Certificate: the Kaos defaults lie OUTSIDE the reported stability ranges
(at the 8000-step horizon). -/
theorem default_outside_rabinovichFabrikantSafeRanges : ¬ rabinovichFabrikantSafeRanges.contains RabinovichFabrikantParams.default := by
  decide

#eval RabinovichFabrikantParams.default
#eval rabinovichFabrikantSafeRanges.report RabinovichFabrikantParams.default

end Kaos
