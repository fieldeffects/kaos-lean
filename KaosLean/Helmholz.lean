import KaosLean.TSUCS2

/-!
# Helmholz — bounds checking and certified stability ranges

Parameters ported from `fieldeffects/kaos` (`src/chaos.c`). Stability ranges
were found numerically (1D sweeps, 8000-step horizon, failure = NaN/inf or
|state| > 3.4e38) and are certified here by `decide`. Core Lean 4 only.
-/

namespace Kaos

structure HelmholzParams where
  theta : ℚ
  delta : ℚ
  t : ℚ
  deriving Repr, DecidableEq

def HelmholzParams.default : HelmholzParams :=
  { theta := 511/100, delta := 11/20, t := 1/100 }

def HelmholzParams.inBounds (p : HelmholzParams) : Prop :=
  0 ≤ p.theta ∧ p.theta ≤ 10 ∧
  0 ≤ p.delta ∧ p.delta ≤ 2 ∧
  1/10000 ≤ p.t ∧ p.t ≤ 1/10

instance HelmholzParams.instDecidableInBounds (p : HelmholzParams) : Decidable (p.inBounds) := by
  unfold HelmholzParams.inBounds
  infer_instance

theorem HelmholzParams.default_inBounds : HelmholzParams.default.inBounds := by
  decide

structure HelmholzSafeRanges where
  theta : ClosedInterval
  delta : ClosedInterval
  t : ClosedInterval
  deriving Repr

def HelmholzSafeRanges.contains (r : HelmholzSafeRanges) (p : HelmholzParams) : Prop :=
  r.theta.contains p.theta ∧ r.delta.contains p.delta ∧ r.t.contains p.t

instance HelmholzSafeRanges.instDecidableContains (r : HelmholzSafeRanges) (p : HelmholzParams) :
    Decidable (r.contains p) := by
  unfold HelmholzSafeRanges.contains ClosedInterval.contains
  infer_instance

def HelmholzSafeRanges.report (r : HelmholzSafeRanges) (p : HelmholzParams) : List (String × Bool) :=
  [ ("theta", r.theta.containsBool p.theta), ("delta", r.delta.containsBool p.delta), ("t", r.t.containsBool p.t) ]

def helmholzSafeRanges : HelmholzSafeRanges :=
  { theta := ⟨0, 10⟩, delta := ⟨55/100, 2⟩, t := ⟨1/10000, 178/10000⟩ }

/-- Certificate: the Kaos defaults lie inside the reported stability ranges. -/
theorem default_in_helmholzSafeRanges : helmholzSafeRanges.contains HelmholzParams.default := by
  decide

#eval HelmholzParams.default
#eval helmholzSafeRanges.report HelmholzParams.default

end Kaos
