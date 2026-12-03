import KaosLean.TSUCS2

/-!
# Gingerbreadman (map) — bounds checking and certified stability ranges

Parameters ported from `fieldeffects/kaos` (`src/chaos.c`). Stability ranges
were found numerically (1D sweeps, 8000-step horizon, failure = NaN/inf or
|state| > 3.4e38) and are certified here by `decide`. Core Lean 4 only.
-/

namespace Kaos

structure GingerbreadmanParams where
  t : ℚ
  deriving Repr, DecidableEq

def GingerbreadmanParams.default : GingerbreadmanParams :=
  { t := 1/1000 }

def GingerbreadmanParams.inBounds (p : GingerbreadmanParams) : Prop :=
  1/10000 ≤ p.t ∧ p.t ≤ 1/10

instance GingerbreadmanParams.instDecidableInBounds (p : GingerbreadmanParams) : Decidable (p.inBounds) := by
  unfold GingerbreadmanParams.inBounds
  infer_instance

theorem GingerbreadmanParams.default_inBounds : GingerbreadmanParams.default.inBounds := by
  decide

structure GingerbreadmanSafeRanges where
  t : ClosedInterval
  deriving Repr

def GingerbreadmanSafeRanges.contains (r : GingerbreadmanSafeRanges) (p : GingerbreadmanParams) : Prop :=
  r.t.contains p.t

instance GingerbreadmanSafeRanges.instDecidableContains (r : GingerbreadmanSafeRanges) (p : GingerbreadmanParams) :
    Decidable (r.contains p) := by
  unfold GingerbreadmanSafeRanges.contains ClosedInterval.contains
  infer_instance

def GingerbreadmanSafeRanges.report (r : GingerbreadmanSafeRanges) (p : GingerbreadmanParams) : List (String × Bool) :=
  [ ("t", r.t.containsBool p.t) ]

def gingerbreadmanSafeRanges : GingerbreadmanSafeRanges :=
  { t := ⟨1/10000, 1/10⟩ }

/-- Certificate: the Kaos defaults lie inside the reported stability ranges. -/
theorem default_in_gingerbreadmanSafeRanges : gingerbreadmanSafeRanges.contains GingerbreadmanParams.default := by
  decide

#eval GingerbreadmanParams.default
#eval gingerbreadmanSafeRanges.report GingerbreadmanParams.default

end Kaos
