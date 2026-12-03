/-!
# Closed intervals over `ℚ` and generic safe-range certificates

Shared infrastructure for the per-system modules: a `ClosedInterval` over `ℚ`
with a decidable membership test, an explicit empty interval used to record
that a parameter has no stable range at all, and generic helpers that turn
parallel lists of intervals and parameter values into a decidable containment
predicate and a per-parameter report. Core Lean 4 only.
-/

namespace Kaos

/-- Closed interval over `ℚ`. -/
structure ClosedInterval where
  lo : ℚ
  hi : ℚ
  deriving Repr

def ClosedInterval.contains (I : ClosedInterval) (x : ℚ) : Prop :=
  I.lo ≤ x ∧ x ≤ I.hi

instance ClosedInterval.instDecidableContains (I : ClosedInterval) (x : ℚ) :
    Decidable (I.contains x) := by
  unfold ClosedInterval.contains
  infer_instance

def ClosedInterval.containsBool (I : ClosedInterval) (x : ℚ) : Bool :=
  decide (I.contains x)

/-- The empty interval (`lo > hi`), which contains no point. Safe-range
records use it for parameters with no stable points at all. -/
def ClosedInterval.empty : ClosedInterval := ⟨1, 0⟩

theorem ClosedInterval.not_mem_empty (x : ℚ) : ¬ ClosedInterval.empty.contains x := by
  intro h
  exact absurd (le_trans h.1 h.2) (by decide)

/-- Boolean containment of a value list in a parallel interval list. -/
def intervalContainsAllBool : List ClosedInterval → List ℚ → Bool
  | [], _ => true
  | _, [] => false
  | I :: Is, v :: vs => I.containsBool v && intervalContainsAllBool Is vs

/-- Every value lies in its interval; decidable via the Boolean helper. -/
def intervalContainsAll (Is : List ClosedInterval) (vs : List ℚ) : Prop :=
  intervalContainsAllBool Is vs = true

instance instDecidableIntervalContainsAll (Is : List ClosedInterval) (vs : List ℚ) :
    Decidable (intervalContainsAll Is vs) := by
  unfold intervalContainsAll
  infer_instance

/-- Per-parameter report from parallel lists of names, intervals and values. -/
def intervalReport : List String → List ClosedInterval → List ℚ → List (String × Bool)
  | [], _, _ => []
  | _ :: _, [], _ => []
  | _ :: _, _ :: _, [] => []
  | n :: ns, I :: Is, v :: vs => (n, I.containsBool v) :: intervalReport ns Is vs

end Kaos
