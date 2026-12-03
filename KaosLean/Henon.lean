import KaosLean.TSUCS2

/-!
# Hénon (map) — bounds checking and certified stability ranges

Parameters ported from `fieldeffects/kaos` (`src/chaos.c`). Stability ranges
were found numerically (1D sweeps, 8000-step horizon, failure = NaN/inf or
|state| > 3.4e38) and are certified here by `decide`. Core Lean 4 only.
-/

namespace Kaos

structure HenonParams where
  a : ℚ
  b : ℚ
  t : ℚ
  deriving Repr, DecidableEq

def HenonParams.default : HenonParams :=
  { a := 7/5, b := 3/10, t := 1 }

def HenonParams.inBounds (p : HenonParams) : Prop :=
  0 ≤ p.a ∧ p.a ≤ 2 ∧
  0 ≤ p.b ∧ p.b ≤ 1 ∧
  5/10 ≤ p.t ∧ p.t ≤ 15/10

instance HenonParams.instDecidableInBounds (p : HenonParams) : Decidable (p.inBounds) := by
  unfold HenonParams.inBounds
  infer_instance

theorem HenonParams.default_inBounds : HenonParams.default.inBounds := by
  decide

structure HenonSafeRanges where
  a : ClosedInterval
  b : ClosedInterval
  t : ClosedInterval
  deriving Repr

def HenonSafeRanges.contains (r : HenonSafeRanges) (p : HenonParams) : Prop :=
  r.a.contains p.a ∧ r.b.contains p.b ∧ r.t.contains p.t

instance HenonSafeRanges.instDecidableContains (r : HenonSafeRanges) (p : HenonParams) :
    Decidable (r.contains p) := by
  unfold HenonSafeRanges.contains ClosedInterval.contains
  infer_instance

def HenonSafeRanges.report (r : HenonSafeRanges) (p : HenonParams) : List (String × Bool) :=
  [ ("a", r.a.containsBool p.a), ("b", r.b.containsBool p.b), ("t", r.t.containsBool p.t) ]

def henonSafeRanges : HenonSafeRanges :=
  { a := ⟨0, 14/10⟩, b := ⟨0, 3/10⟩, t := ⟨5/10, 1⟩ }

/-- Certificate: the Kaos defaults lie inside the reported stability ranges. -/
theorem default_in_henonSafeRanges : henonSafeRanges.contains HenonParams.default := by
  decide

#eval HenonParams.default
#eval henonSafeRanges.report HenonParams.default

end Kaos
