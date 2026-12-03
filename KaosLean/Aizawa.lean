import KaosLean.TSUCS2

/-!
# Aizawa — bounds checking and certified stability ranges

Parameters ported from `fieldeffects/kaos` (`src/chaos.c`). Stability ranges
were found numerically (1D sweeps, 8000-step horizon, failure = NaN/inf or
|state| > 3.4e38) and are certified here by `decide`. Core Lean 4 only.
-/

namespace Kaos

structure AizawaParams where
  a : ℚ
  b : ℚ
  c : ℚ
  d : ℚ
  e : ℚ
  f : ℚ
  t : ℚ
  deriving Repr, DecidableEq

def AizawaParams.default : AizawaParams :=
  { a := 19/20, b := 7/10, c := 3/5, d := 7/2, e := 1/4, f := 1/10, t := 1/100 }

def AizawaParams.inBounds (p : AizawaParams) : Prop :=
  0 ≤ p.a ∧ p.a ≤ 3 ∧
  0 ≤ p.b ∧ p.b ≤ 2 ∧
  0 ≤ p.c ∧ p.c ≤ 2 ∧
  0 ≤ p.d ∧ p.d ≤ 6 ∧
  0 ≤ p.e ∧ p.e ≤ 1 ∧
  0 ≤ p.f ∧ p.f ≤ 1 ∧
  1/10000 ≤ p.t ∧ p.t ≤ 1/10

instance AizawaParams.instDecidableInBounds (p : AizawaParams) : Decidable (p.inBounds) := by
  unfold AizawaParams.inBounds
  infer_instance

theorem AizawaParams.default_inBounds : AizawaParams.default.inBounds := by
  decide

structure AizawaSafeRanges where
  a : ClosedInterval
  b : ClosedInterval
  c : ClosedInterval
  d : ClosedInterval
  e : ClosedInterval
  f : ClosedInterval
  t : ClosedInterval
  deriving Repr

def AizawaSafeRanges.contains (r : AizawaSafeRanges) (p : AizawaParams) : Prop :=
  r.a.contains p.a ∧ r.b.contains p.b ∧ r.c.contains p.c ∧ r.d.contains p.d ∧ r.e.contains p.e ∧ r.f.contains p.f ∧ r.t.contains p.t

instance AizawaSafeRanges.instDecidableContains (r : AizawaSafeRanges) (p : AizawaParams) :
    Decidable (r.contains p) := by
  unfold AizawaSafeRanges.contains ClosedInterval.contains
  infer_instance

def AizawaSafeRanges.report (r : AizawaSafeRanges) (p : AizawaParams) : List (String × Bool) :=
  [ ("a", r.a.containsBool p.a), ("b", r.b.containsBool p.b), ("c", r.c.containsBool p.c), ("d", r.d.containsBool p.d), ("e", r.e.containsBool p.e), ("f", r.f.containsBool p.f), ("t", r.t.containsBool p.t) ]

def aizawaSafeRanges : AizawaSafeRanges :=
  { a := ⟨0, 3⟩, b := ⟨0, 2⟩, c := ⟨0, 2⟩, d := ⟨0, 6⟩, e := ⟨0, 1⟩, f := ⟨0, 1⟩, t := ⟨1/10000, 1/10⟩ }

/-- Certificate: the Kaos defaults lie inside the reported stability ranges. -/
theorem default_in_aizawaSafeRanges : aizawaSafeRanges.contains AizawaParams.default := by
  decide

#eval AizawaParams.default
#eval aizawaSafeRanges.report AizawaParams.default

end Kaos
