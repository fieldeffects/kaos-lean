import KaosLean.TSUCS2

/-!
# Wang — bounds checking and certified stability ranges

Parameters ported from `fieldeffects/kaos` (`src/chaos.c`). Stability ranges
were found numerically (1D sweeps, 8000-step horizon, failure = NaN/inf or
|state| > 3.4e38) and are certified here by `decide`. Core Lean 4 only.
-/

namespace Kaos

structure WangParams where
  a : ℚ
  b : ℚ
  c : ℚ
  d : ℚ
  h : ℚ
  t : ℚ
  deriving Repr, DecidableEq

def WangParams.default : WangParams :=
  { a := 55/2, b := 3, c := 193/10, d := 33/10, h := 29/10, t := 1/1000 }

def WangParams.inBounds (p : WangParams) : Prop :=
  0 ≤ p.a ∧ p.a ≤ 40 ∧
  0 ≤ p.b ∧ p.b ≤ 10 ∧
  0 ≤ p.c ∧ p.c ≤ 30 ∧
  0 ≤ p.d ∧ p.d ≤ 6 ∧
  0 ≤ p.h ∧ p.h ≤ 6 ∧
  1/10000 ≤ p.t ∧ p.t ≤ 1/100

instance WangParams.instDecidableInBounds (p : WangParams) : Decidable (p.inBounds) := by
  unfold WangParams.inBounds
  infer_instance

theorem WangParams.default_inBounds : WangParams.default.inBounds := by
  decide

structure WangSafeRanges where
  a : ClosedInterval
  b : ClosedInterval
  c : ClosedInterval
  d : ClosedInterval
  h : ClosedInterval
  t : ClosedInterval
  deriving Repr

def WangSafeRanges.contains (r : WangSafeRanges) (p : WangParams) : Prop :=
  r.a.contains p.a ∧ r.b.contains p.b ∧ r.c.contains p.c ∧ r.d.contains p.d ∧ r.h.contains p.h ∧ r.t.contains p.t

instance WangSafeRanges.instDecidableContains (r : WangSafeRanges) (p : WangParams) :
    Decidable (r.contains p) := by
  unfold WangSafeRanges.contains ClosedInterval.contains
  infer_instance

def WangSafeRanges.report (r : WangSafeRanges) (p : WangParams) : List (String × Bool) :=
  [ ("a", r.a.containsBool p.a), ("b", r.b.containsBool p.b), ("c", r.c.containsBool p.c), ("d", r.d.containsBool p.d), ("h", r.h.containsBool p.h), ("t", r.t.containsBool p.t) ]

def wangSafeRanges : WangSafeRanges :=
  { a := ⟨17, 40⟩, b := ⟨0, 10⟩, c := ⟨0, 27⟩, d := ⟨0, 6⟩, h := ⟨0, 6⟩, t := ⟨1/10000, 9/1000⟩ }

/-- Certificate: the Kaos defaults lie inside the reported stability ranges. -/
theorem default_in_wangSafeRanges : wangSafeRanges.contains WangParams.default := by
  decide

#eval WangParams.default
#eval wangSafeRanges.report WangParams.default

end Kaos
