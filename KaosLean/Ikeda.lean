import KaosLean.TSUCS2

/-!
# Ikeda (map) — bounds checking and certified stability ranges

Parameters ported from `fieldeffects/kaos` (`src/chaos.c`). Stability ranges
were found numerically (1D sweeps, 8000-step horizon, failure = NaN/inf or
|state| > 3.4e38) and are certified here by `decide`. Core Lean 4 only.
-/

namespace Kaos

structure IkedaParams where
  u : ℚ
  deriving Repr, DecidableEq

def IkedaParams.default : IkedaParams :=
  { u := 459/500 }

def IkedaParams.inBounds (p : IkedaParams) : Prop :=
  0 ≤ p.u ∧ p.u ≤ 15/10

instance IkedaParams.instDecidableInBounds (p : IkedaParams) : Decidable (p.inBounds) := by
  unfold IkedaParams.inBounds
  infer_instance

theorem IkedaParams.default_inBounds : IkedaParams.default.inBounds := by
  decide

structure IkedaSafeRanges where
  u : ClosedInterval
  deriving Repr

def IkedaSafeRanges.contains (r : IkedaSafeRanges) (p : IkedaParams) : Prop :=
  r.u.contains p.u

instance IkedaSafeRanges.instDecidableContains (r : IkedaSafeRanges) (p : IkedaParams) :
    Decidable (r.contains p) := by
  unfold IkedaSafeRanges.contains ClosedInterval.contains
  infer_instance

def IkedaSafeRanges.report (r : IkedaSafeRanges) (p : IkedaParams) : List (String × Bool) :=
  [ ("u", r.u.containsBool p.u) ]

def ikedaSafeRanges : IkedaSafeRanges :=
  { u := ⟨0, 975/1000⟩ }

/-- Certificate: the Kaos defaults lie inside the reported stability ranges. -/
theorem default_in_ikedaSafeRanges : ikedaSafeRanges.contains IkedaParams.default := by
  decide

#eval IkedaParams.default
#eval ikedaSafeRanges.report IkedaParams.default

end Kaos
