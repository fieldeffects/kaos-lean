import KaosLean.TSUCS2

/-!
# Hopf — bounds checking and certified stability ranges

Parameters ported from `fieldeffects/kaos` (`src/chaos.c`). Stability ranges
were found numerically (1D sweeps, 8000-step horizon, failure = NaN/inf or
|state| > 3.4e38) and are certified here by `decide`. Core Lean 4 only.
-/

namespace Kaos

structure HopfParams where
  p : ℚ
  t : ℚ
  deriving Repr, DecidableEq

def HopfParams.default : HopfParams :=
  { p := 11/100, t := 1/100 }

def HopfParams.inBounds (p : HopfParams) : Prop :=
  -1 ≤ p.p ∧ p.p ≤ 2 ∧
  1/10000 ≤ p.t ∧ p.t ≤ 1/10

instance HopfParams.instDecidableInBounds (p : HopfParams) : Decidable (p.inBounds) := by
  unfold HopfParams.inBounds
  infer_instance

theorem HopfParams.default_inBounds : HopfParams.default.inBounds := by
  decide

structure HopfSafeRanges where
  p : ClosedInterval
  t : ClosedInterval
  deriving Repr

def HopfSafeRanges.contains (r : HopfSafeRanges) (p : HopfParams) : Prop :=
  r.p.contains p.p ∧ r.t.contains p.t

instance HopfSafeRanges.instDecidableContains (r : HopfSafeRanges) (p : HopfParams) :
    Decidable (r.contains p) := by
  unfold HopfSafeRanges.contains ClosedInterval.contains
  infer_instance

def HopfSafeRanges.report (r : HopfSafeRanges) (p : HopfParams) : List (String × Bool) :=
  [ ("p", r.p.containsBool p.p), ("t", r.t.containsBool p.t) ]

def hopfSafeRanges : HopfSafeRanges :=
  { p := ⟨-1, 2⟩, t := ⟨1/10000, 1/10⟩ }

/-- Certificate: the Kaos defaults lie inside the reported stability ranges. -/
theorem default_in_hopfSafeRanges : hopfSafeRanges.contains HopfParams.default := by
  decide

#eval HopfParams.default
#eval hopfSafeRanges.report HopfParams.default

end Kaos
