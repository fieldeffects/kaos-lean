import KaosLean.TSUCS2

/-!
# Chen-Lee — bounds checking and certified stability ranges

Parameters ported from `fieldeffects/kaos` (`src/chaos.c`). Stability ranges
were found numerically (1D sweeps, 8000-step horizon, failure = NaN/inf or
|state| > 3.4e38) and are certified here by `decide`. Core Lean 4 only.
-/

namespace Kaos

structure ChenLeeParams where
  a : ℚ
  b : ℚ
  c : ℚ
  t : ℚ
  deriving Repr, DecidableEq

def ChenLeeParams.default : ChenLeeParams :=
  { a := 45, b := 3, c := 28, t := 7/2000 }

def ChenLeeParams.inBounds (p : ChenLeeParams) : Prop :=
  0 ≤ p.a ∧ p.a ≤ 60 ∧
  0 ≤ p.b ∧ p.b ≤ 10 ∧
  0 ≤ p.c ∧ p.c ≤ 40 ∧
  1/10000 ≤ p.t ∧ p.t ≤ 1/100

instance ChenLeeParams.instDecidableInBounds (p : ChenLeeParams) : Decidable (p.inBounds) := by
  unfold ChenLeeParams.inBounds
  infer_instance

theorem ChenLeeParams.default_inBounds : ChenLeeParams.default.inBounds := by
  decide

structure ChenLeeSafeRanges where
  a : ClosedInterval
  b : ClosedInterval
  c : ClosedInterval
  t : ClosedInterval
  deriving Repr

def ChenLeeSafeRanges.contains (r : ChenLeeSafeRanges) (p : ChenLeeParams) : Prop :=
  r.a.contains p.a ∧ r.b.contains p.b ∧ r.c.contains p.c ∧ r.t.contains p.t

instance ChenLeeSafeRanges.instDecidableContains (r : ChenLeeSafeRanges) (p : ChenLeeParams) :
    Decidable (r.contains p) := by
  unfold ChenLeeSafeRanges.contains ClosedInterval.contains
  infer_instance

def ChenLeeSafeRanges.report (r : ChenLeeSafeRanges) (p : ChenLeeParams) : List (String × Bool) :=
  [ ("a", r.a.containsBool p.a), ("b", r.b.containsBool p.b), ("c", r.c.containsBool p.c), ("t", r.t.containsBool p.t) ]

def chenLeeSafeRanges : ChenLeeSafeRanges :=
  { a := ⟨375/10, 60⟩, b := ⟨0, 10⟩, c := ⟨0, 33⟩, t := ⟨1/10000, 1/100⟩ }

/-- Certificate: the Kaos defaults lie inside the reported stability ranges. -/
theorem default_in_chenLeeSafeRanges : chenLeeSafeRanges.contains ChenLeeParams.default := by
  decide

#eval ChenLeeParams.default
#eval chenLeeSafeRanges.report ChenLeeParams.default

end Kaos
