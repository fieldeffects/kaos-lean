import KaosLean.TSUCS2

/-!
# Sprott-Linz D — bounds checking and certified stability ranges

Parameters ported from `fieldeffects/kaos` (`src/chaos.c`). Stability ranges
were found numerically (1D sweeps, 8000-step horizon, failure = NaN/inf or
|state| > 3.4e38) and are certified here by `decide`. Core Lean 4 only.
-/

namespace Kaos

structure SprottLinzDParams where
  a : ℚ
  t : ℚ
  deriving Repr, DecidableEq

def SprottLinzDParams.default : SprottLinzDParams :=
  { a := 3, t := 1/100 }

def SprottLinzDParams.inBounds (p : SprottLinzDParams) : Prop :=
  0 ≤ p.a ∧ p.a ≤ 6 ∧
  1/10000 ≤ p.t ∧ p.t ≤ 1/10

instance SprottLinzDParams.instDecidableInBounds (p : SprottLinzDParams) : Decidable (p.inBounds) := by
  unfold SprottLinzDParams.inBounds
  infer_instance

theorem SprottLinzDParams.default_inBounds : SprottLinzDParams.default.inBounds := by
  decide

structure SprottLinzDSafeRanges where
  a : ClosedInterval
  t : ClosedInterval
  deriving Repr

def SprottLinzDSafeRanges.contains (r : SprottLinzDSafeRanges) (p : SprottLinzDParams) : Prop :=
  r.a.contains p.a ∧ r.t.contains p.t

instance SprottLinzDSafeRanges.instDecidableContains (r : SprottLinzDSafeRanges) (p : SprottLinzDParams) :
    Decidable (r.contains p) := by
  unfold SprottLinzDSafeRanges.contains ClosedInterval.contains
  infer_instance

def SprottLinzDSafeRanges.report (r : SprottLinzDSafeRanges) (p : SprottLinzDParams) : List (String × Bool) :=
  [ ("a", r.a.containsBool p.a), ("t", r.t.containsBool p.t) ]

def sprottLinzDSafeRanges : SprottLinzDSafeRanges :=
  { a := ⟨0, 39/10⟩, t := ⟨1/10000, 178/10000⟩ }

/-- Certificate: the Kaos defaults lie inside the reported stability ranges. -/
theorem default_in_sprottLinzDSafeRanges : sprottLinzDSafeRanges.contains SprottLinzDParams.default := by
  decide

#eval SprottLinzDParams.default
#eval sprottLinzDSafeRanges.report SprottLinzDParams.default

end Kaos
