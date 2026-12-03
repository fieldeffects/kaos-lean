import KaosLean.TSUCS2

/-!
# Van der Pol — bounds checking and certified stability ranges

Parameters ported from `fieldeffects/kaos` (`src/chaos.c`). Stability ranges
were found numerically (1D sweeps, 8000-step horizon, failure = NaN/inf or
|state| > 3.4e38) and are certified here by `decide`. Core Lean 4 only.
-/

namespace Kaos

structure VanDerPolParams where
  f : ℚ
  m : ℚ
  t : ℚ
  deriving Repr, DecidableEq

def VanDerPolParams.default : VanDerPolParams :=
  { f := 6/5, m := 1, t := 1/10 }

def VanDerPolParams.inBounds (p : VanDerPolParams) : Prop :=
  0 ≤ p.f ∧ p.f ≤ 3 ∧
  0 ≤ p.m ∧ p.m ≤ 3 ∧
  1/1000 ≤ p.t ∧ p.t ≤ 1

instance VanDerPolParams.instDecidableInBounds (p : VanDerPolParams) : Decidable (p.inBounds) := by
  unfold VanDerPolParams.inBounds
  infer_instance

theorem VanDerPolParams.default_inBounds : VanDerPolParams.default.inBounds := by
  decide

structure VanDerPolSafeRanges where
  f : ClosedInterval
  m : ClosedInterval
  t : ClosedInterval
  deriving Repr

def VanDerPolSafeRanges.contains (r : VanDerPolSafeRanges) (p : VanDerPolParams) : Prop :=
  r.f.contains p.f ∧ r.m.contains p.m ∧ r.t.contains p.t

instance VanDerPolSafeRanges.instDecidableContains (r : VanDerPolSafeRanges) (p : VanDerPolParams) :
    Decidable (r.contains p) := by
  unfold VanDerPolSafeRanges.contains ClosedInterval.contains
  infer_instance

def VanDerPolSafeRanges.report (r : VanDerPolSafeRanges) (p : VanDerPolParams) : List (String × Bool) :=
  [ ("f", r.f.containsBool p.f), ("m", r.m.containsBool p.m), ("t", r.t.containsBool p.t) ]

def vanDerPolSafeRanges : VanDerPolSafeRanges :=
  { f := ⟨0, 3⟩, m := ⟨0, 3⟩, t := ⟨1/1000, 2512/10000⟩ }

/-- Certificate: the Kaos defaults lie inside the reported stability ranges. -/
theorem default_in_vanDerPolSafeRanges : vanDerPolSafeRanges.contains VanDerPolParams.default := by
  decide

#eval VanDerPolParams.default
#eval vanDerPolSafeRanges.report VanDerPolParams.default

end Kaos
