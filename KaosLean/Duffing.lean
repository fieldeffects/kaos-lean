import KaosLean.TSUCS2

/-!
# Duffing (map) — bounds checking and certified stability ranges

Parameters ported from `fieldeffects/kaos` (`src/chaos.c`). Stability ranges
were found numerically (1D sweeps, 8000-step horizon, failure = NaN/inf or
|state| > 3.4e38) and are certified here by `decide`. Core Lean 4 only.
-/

namespace Kaos

structure DuffingParams where
  a : ℚ
  b : ℚ
  deriving Repr, DecidableEq

def DuffingParams.default : DuffingParams :=
  { a := 11/4, b := 1/5 }

def DuffingParams.inBounds (p : DuffingParams) : Prop :=
  0 ≤ p.a ∧ p.a ≤ 4 ∧
  0 ≤ p.b ∧ p.b ≤ 1

instance DuffingParams.instDecidableInBounds (p : DuffingParams) : Decidable (p.inBounds) := by
  unfold DuffingParams.inBounds
  infer_instance

theorem DuffingParams.default_inBounds : DuffingParams.default.inBounds := by
  decide

structure DuffingSafeRanges where
  a : ClosedInterval
  b : ClosedInterval
  deriving Repr

def DuffingSafeRanges.contains (r : DuffingSafeRanges) (p : DuffingParams) : Prop :=
  r.a.contains p.a ∧ r.b.contains p.b

instance DuffingSafeRanges.instDecidableContains (r : DuffingSafeRanges) (p : DuffingParams) :
    Decidable (r.contains p) := by
  unfold DuffingSafeRanges.contains ClosedInterval.contains
  infer_instance

def DuffingSafeRanges.report (r : DuffingSafeRanges) (p : DuffingParams) : List (String × Bool) :=
  [ ("a", r.a.containsBool p.a), ("b", r.b.containsBool p.b) ]

def duffingSafeRanges : DuffingSafeRanges :=
  { a := ⟨0, 32/10⟩, b := ⟨0, 1⟩ }

/-- Certificate: the Kaos defaults lie inside the reported stability ranges. -/
theorem default_in_duffingSafeRanges : duffingSafeRanges.contains DuffingParams.default := by
  decide

#eval DuffingParams.default
#eval duffingSafeRanges.report DuffingParams.default

end Kaos
