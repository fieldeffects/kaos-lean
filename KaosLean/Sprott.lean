import KaosLean.TSUCS2

/-!
# Sprott — bounds checking and certified stability ranges

Parameters ported from `fieldeffects/kaos` (`src/chaos.c`). Stability ranges
were found numerically (1D sweeps, 8000-step horizon, failure = NaN/inf or
|state| > 3.4e38) and are certified here by `decide`. Core Lean 4 only.
-/

namespace Kaos

structure SprottParams where
  t : ℚ
  deriving Repr, DecidableEq

def SprottParams.default : SprottParams :=
  { t := 1/10 }

def SprottParams.inBounds (p : SprottParams) : Prop :=
  1/1000 ≤ p.t ∧ p.t ≤ 1

instance SprottParams.instDecidableInBounds (p : SprottParams) : Decidable (p.inBounds) := by
  unfold SprottParams.inBounds
  infer_instance

theorem SprottParams.default_inBounds : SprottParams.default.inBounds := by
  decide

structure SprottSafeRanges where
  t : ClosedInterval
  deriving Repr

def SprottSafeRanges.contains (r : SprottSafeRanges) (p : SprottParams) : Prop :=
  r.t.contains p.t

instance SprottSafeRanges.instDecidableContains (r : SprottSafeRanges) (p : SprottParams) :
    Decidable (r.contains p) := by
  unfold SprottSafeRanges.contains ClosedInterval.contains
  infer_instance

def SprottSafeRanges.report (r : SprottSafeRanges) (p : SprottParams) : List (String × Bool) :=
  [ ("t", r.t.containsBool p.t) ]

def sprottSafeRanges : SprottSafeRanges :=
  { t := ⟨1/1000, 1779/10000⟩ }

/-- Certificate: the Kaos defaults lie inside the reported stability ranges. -/
theorem default_in_sprottSafeRanges : sprottSafeRanges.contains SprottParams.default := by
  decide

#eval SprottParams.default
#eval sprottSafeRanges.report SprottParams.default

end Kaos
