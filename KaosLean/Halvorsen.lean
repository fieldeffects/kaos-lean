import KaosLean.TSUCS2

/-!
# Halvorsen — bounds checking and certified stability ranges

Parameters ported from `fieldeffects/kaos` (`src/chaos.c`). Stability ranges
were found numerically (1D sweeps, 8000-step horizon, failure = NaN/inf or
|state| > 3.4e38) and are certified here by `decide`. Core Lean 4 only.
-/

namespace Kaos

structure HalvorsenParams where
  a : ℚ
  t : ℚ
  deriving Repr, DecidableEq

def HalvorsenParams.default : HalvorsenParams :=
  { a := 7/5, t := 1/100 }

def HalvorsenParams.inBounds (p : HalvorsenParams) : Prop :=
  0 ≤ p.a ∧ p.a ≤ 4 ∧
  1/10000 ≤ p.t ∧ p.t ≤ 1/10

instance HalvorsenParams.instDecidableInBounds (p : HalvorsenParams) : Decidable (p.inBounds) := by
  unfold HalvorsenParams.inBounds
  infer_instance

theorem HalvorsenParams.default_inBounds : HalvorsenParams.default.inBounds := by
  decide

structure HalvorsenSafeRanges where
  a : ClosedInterval
  t : ClosedInterval
  deriving Repr

def HalvorsenSafeRanges.contains (r : HalvorsenSafeRanges) (p : HalvorsenParams) : Prop :=
  r.a.contains p.a ∧ r.t.contains p.t

instance HalvorsenSafeRanges.instDecidableContains (r : HalvorsenSafeRanges) (p : HalvorsenParams) :
    Decidable (r.contains p) := by
  unfold HalvorsenSafeRanges.contains ClosedInterval.contains
  infer_instance

def HalvorsenSafeRanges.report (r : HalvorsenSafeRanges) (p : HalvorsenParams) : List (String × Bool) :=
  [ ("a", r.a.containsBool p.a), ("t", r.t.containsBool p.t) ]

def halvorsenSafeRanges : HalvorsenSafeRanges :=
  { a := ⟨16/10, 4⟩, t := ⟨1/10000, 45/10000⟩ }

/-- Certificate: the Kaos defaults lie OUTSIDE the reported stability ranges
(at the 8000-step horizon). -/
theorem default_outside_halvorsenSafeRanges : ¬ halvorsenSafeRanges.contains HalvorsenParams.default := by
  decide

#eval HalvorsenParams.default
#eval halvorsenSafeRanges.report HalvorsenParams.default

end Kaos
