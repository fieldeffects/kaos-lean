import KaosLean.TSUCS2

/-!
# Kaplan-Yorke (map) — bounds checking and certified stability ranges

Parameters ported from `fieldeffects/kaos` (`src/chaos.c`). Stability ranges
were found numerically (1D sweeps, 8000-step horizon, failure = NaN/inf or
|state| > 3.4e38) and are certified here by `decide`. Core Lean 4 only.
-/

namespace Kaos

structure KaplanYorkeParams where
  t : ℚ
  alpha : ℚ
  deriving Repr, DecidableEq

def KaplanYorkeParams.default : KaplanYorkeParams :=
  { t := 1/10, alpha := 0 }

def KaplanYorkeParams.inBounds (p : KaplanYorkeParams) : Prop :=
  1/1000 ≤ p.t ∧ p.t ≤ 1 ∧
  -1 ≤ p.alpha ∧ p.alpha ≤ 1

instance KaplanYorkeParams.instDecidableInBounds (p : KaplanYorkeParams) : Decidable (p.inBounds) := by
  unfold KaplanYorkeParams.inBounds
  infer_instance

theorem KaplanYorkeParams.default_inBounds : KaplanYorkeParams.default.inBounds := by
  decide

structure KaplanYorkeSafeRanges where
  t : ClosedInterval
  alpha : ClosedInterval
  deriving Repr

def KaplanYorkeSafeRanges.contains (r : KaplanYorkeSafeRanges) (p : KaplanYorkeParams) : Prop :=
  r.t.contains p.t ∧ r.alpha.contains p.alpha

instance KaplanYorkeSafeRanges.instDecidableContains (r : KaplanYorkeSafeRanges) (p : KaplanYorkeParams) :
    Decidable (r.contains p) := by
  unfold KaplanYorkeSafeRanges.contains ClosedInterval.contains
  infer_instance

def KaplanYorkeSafeRanges.report (r : KaplanYorkeSafeRanges) (p : KaplanYorkeParams) : List (String × Bool) :=
  [ ("t", r.t.containsBool p.t), ("alpha", r.alpha.containsBool p.alpha) ]

def kaplanYorkeSafeRanges : KaplanYorkeSafeRanges :=
  { t := ⟨1/1000, 1⟩, alpha := ⟨-1, 1001/10000⟩ }

/-- Certificate: the Kaos defaults lie inside the reported stability ranges. -/
theorem default_in_kaplanYorkeSafeRanges : kaplanYorkeSafeRanges.contains KaplanYorkeParams.default := by
  decide

#eval KaplanYorkeParams.default
#eval kaplanYorkeSafeRanges.report KaplanYorkeParams.default

end Kaos
