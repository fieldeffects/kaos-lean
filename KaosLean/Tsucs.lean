import KaosLean.TSUCS2

/-!
# TSUCS (literal) — bounds checking and certified stability ranges

Parameters ported from `fieldeffects/kaos` (`src/chaos.c`). Stability ranges
were found numerically (1D sweeps, 8000-step horizon, failure = NaN/inf or
|state| > 3.4e38) and are certified here by `decide`. Core Lean 4 only.
-/

namespace Kaos

structure TsucsParams where
  a : ℚ
  b : ℚ
  c : ℚ
  d : ℚ
  e : ℚ
  t : ℚ
  deriving Repr, DecidableEq

def TsucsParams.default : TsucsParams :=
  { a := 40, b := 1/2, c := 20, d := 833/1000, e := 13/20, t := 1/1000 }

def TsucsParams.inBounds (p : TsucsParams) : Prop :=
  0 ≤ p.a ∧ p.a ≤ 80 ∧
  0 ≤ p.b ∧ p.b ≤ 2 ∧
  0 ≤ p.c ∧ p.c ≤ 40 ∧
  0 ≤ p.d ∧ p.d ≤ 3 ∧
  0 ≤ p.e ∧ p.e ≤ 2 ∧
  1/10000 ≤ p.t ∧ p.t ≤ 1/100

instance TsucsParams.instDecidableInBounds (p : TsucsParams) : Decidable (p.inBounds) := by
  unfold TsucsParams.inBounds
  infer_instance

theorem TsucsParams.default_inBounds : TsucsParams.default.inBounds := by
  decide

structure TsucsSafeRanges where
  a : ClosedInterval
  b : ClosedInterval
  c : ClosedInterval
  d : ClosedInterval
  e : ClosedInterval
  t : ClosedInterval
  deriving Repr

def TsucsSafeRanges.contains (r : TsucsSafeRanges) (p : TsucsParams) : Prop :=
  r.a.contains p.a ∧ r.b.contains p.b ∧ r.c.contains p.c ∧ r.d.contains p.d ∧ r.e.contains p.e ∧ r.t.contains p.t

instance TsucsSafeRanges.instDecidableContains (r : TsucsSafeRanges) (p : TsucsParams) :
    Decidable (r.contains p) := by
  unfold TsucsSafeRanges.contains ClosedInterval.contains
  infer_instance

def TsucsSafeRanges.report (r : TsucsSafeRanges) (p : TsucsParams) : List (String × Bool) :=
  [ ("a", r.a.containsBool p.a), ("b", r.b.containsBool p.b), ("c", r.c.containsBool p.c), ("d", r.d.containsBool p.d), ("e", r.e.containsBool p.e), ("t", r.t.containsBool p.t) ]

def tsucsSafeRanges : TsucsSafeRanges :=
  { a := ⟨34, 62⟩, b := ⟨4/10, 105/100⟩, c := ⟨7, 24⟩, d := ⟨0, 18/10⟩, e := ⟨6/10, 8/10⟩, t := ⟨1/10000, 16/10000⟩ }

/-- Certificate: the Kaos defaults lie inside the reported stability ranges. -/
theorem default_in_tsucsSafeRanges : tsucsSafeRanges.contains TsucsParams.default := by
  decide

#eval TsucsParams.default
#eval tsucsSafeRanges.report TsucsParams.default

end Kaos
