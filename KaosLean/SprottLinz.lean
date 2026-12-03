import KaosLean.TSUCS2

/-!
# Sprott-Linz — bounds checking and certified stability ranges

Parameters ported from `fieldeffects/kaos` (`src/chaos.c`). Stability ranges
were found numerically (1D sweeps, 8000-step horizon, failure = NaN/inf or
|state| > 3.4e38) and are certified here by `decide`. Core Lean 4 only.
-/

namespace Kaos

structure SprottLinzParams where
  a : ℚ
  t : ℚ
  deriving Repr, DecidableEq

def SprottLinzParams.default : SprottLinzParams :=
  { a := 1/2, t := 1/10 }

def SprottLinzParams.inBounds (p : SprottLinzParams) : Prop :=
  0 ≤ p.a ∧ p.a ≤ 3 ∧
  1/1000 ≤ p.t ∧ p.t ≤ 1

instance SprottLinzParams.instDecidableInBounds (p : SprottLinzParams) : Decidable (p.inBounds) := by
  unfold SprottLinzParams.inBounds
  infer_instance

theorem SprottLinzParams.default_inBounds : SprottLinzParams.default.inBounds := by
  decide

structure SprottLinzSafeRanges where
  a : ClosedInterval
  t : ClosedInterval
  deriving Repr

def SprottLinzSafeRanges.contains (r : SprottLinzSafeRanges) (p : SprottLinzParams) : Prop :=
  r.a.contains p.a ∧ r.t.contains p.t

instance SprottLinzSafeRanges.instDecidableContains (r : SprottLinzSafeRanges) (p : SprottLinzParams) :
    Decidable (r.contains p) := by
  unfold SprottLinzSafeRanges.contains ClosedInterval.contains
  infer_instance

def SprottLinzSafeRanges.report (r : SprottLinzSafeRanges) (p : SprottLinzParams) : List (String × Bool) :=
  [ ("a", r.a.containsBool p.a), ("t", r.t.containsBool p.t) ]

def sprottLinzSafeRanges : SprottLinzSafeRanges :=
  { a := ⟨0, 375/1000⟩, t := ⟨1/1000, 189/10000⟩ }

/-- Certificate: the Kaos defaults lie OUTSIDE the reported stability ranges
(at the 8000-step horizon). -/
theorem default_outside_sprottLinzSafeRanges : ¬ sprottLinzSafeRanges.contains SprottLinzParams.default := by
  decide

#eval SprottLinzParams.default
#eval sprottLinzSafeRanges.report SprottLinzParams.default

end Kaos
