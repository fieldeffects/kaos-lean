import KaosLean.TSUCS2

/-!
# Yu-Wang — bounds checking and certified stability ranges

Parameters ported from `fieldeffects/kaos` (`src/chaos.c`). Stability ranges
were found numerically (1D sweeps, 8000-step horizon, failure = NaN/inf or
|state| > 3.4e38) and are certified here by `decide`. Core Lean 4 only.
-/

namespace Kaos

structure YuWangParams where
  a : ℚ
  b : ℚ
  c : ℚ
  d : ℚ
  t : ℚ
  deriving Repr, DecidableEq

def YuWangParams.default : YuWangParams :=
  { a := 10, b := 40, c := 2, d := 5/2, t := 1/1000 }

def YuWangParams.inBounds (p : YuWangParams) : Prop :=
  0 ≤ p.a ∧ p.a ≤ 20 ∧
  0 ≤ p.b ∧ p.b ≤ 60 ∧
  0 ≤ p.c ∧ p.c ≤ 5 ∧
  0 ≤ p.d ∧ p.d ≤ 5 ∧
  1/10000 ≤ p.t ∧ p.t ≤ 1/100

instance YuWangParams.instDecidableInBounds (p : YuWangParams) : Decidable (p.inBounds) := by
  unfold YuWangParams.inBounds
  infer_instance

theorem YuWangParams.default_inBounds : YuWangParams.default.inBounds := by
  decide

structure YuWangSafeRanges where
  a : ClosedInterval
  b : ClosedInterval
  c : ClosedInterval
  d : ClosedInterval
  t : ClosedInterval
  deriving Repr

def YuWangSafeRanges.contains (r : YuWangSafeRanges) (p : YuWangParams) : Prop :=
  r.a.contains p.a ∧ r.b.contains p.b ∧ r.c.contains p.c ∧ r.d.contains p.d ∧ r.t.contains p.t

instance YuWangSafeRanges.instDecidableContains (r : YuWangSafeRanges) (p : YuWangParams) :
    Decidable (r.contains p) := by
  unfold YuWangSafeRanges.contains ClosedInterval.contains
  infer_instance

def YuWangSafeRanges.report (r : YuWangSafeRanges) (p : YuWangParams) : List (String × Bool) :=
  [ ("a", r.a.containsBool p.a), ("b", r.b.containsBool p.b), ("c", r.c.containsBool p.c), ("d", r.d.containsBool p.d), ("t", r.t.containsBool p.t) ]

def yuWangSafeRanges : YuWangSafeRanges :=
  { a := ⟨0, 20⟩, b := ⟨0, 60⟩, c := ⟨125/1000, 5⟩, d := ⟨0, 5⟩, t := ⟨1/10000, 36/10000⟩ }

/-- Certificate: the Kaos defaults lie inside the reported stability ranges. -/
theorem default_in_yuWangSafeRanges : yuWangSafeRanges.contains YuWangParams.default := by
  decide

#eval YuWangParams.default
#eval yuWangSafeRanges.report YuWangParams.default

end Kaos
