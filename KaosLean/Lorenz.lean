/-!
# Lorenz parameter bounds checking and certified stability ranges

Formalization of the Lorenz system parameters from the Kaos repo
(`fieldeffects/kaos`, `src/chaos.c` `lorenz_init`/`lorenz_iterate`), with
decidable bounds checking and machine-checked certificates for the
empirically reported stability ranges. Same structure as `KaosLean/TSUCS2.lean`.

Parameters are modeled over `ℚ`; dependency-free (Lean 4 core only).
-/

namespace Kaos

/-- Parameters of the Lorenz system as used in the Kaos repo:
`a b c` are the system coefficients, `t` the timestep, `delta` a step multiplier. -/
structure LorenzParams where
  a : ℚ
  b : ℚ
  c : ℚ
  t : ℚ
  delta : ℚ
  deriving Repr, DecidableEq

/-- Default parameters, ported from `lorenz_init` in `src/chaos.c` of the Kaos repo. -/
def LorenzParams.default : LorenzParams :=
  { a := 10
    b := 28
    c := 8 / 3
    t := 1 / 100
    delta := 1 }

/-- Validity bounds: coefficients strictly positive within ceilings, timestep in `(0, 1]`. -/
def LorenzParams.inBounds (p : LorenzParams) : Prop :=
  0 < p.a ∧ p.a ≤ 30 ∧
  0 < p.b ∧ p.b ≤ 60 ∧
  0 < p.c ∧ p.c ≤ 5 ∧
  0 < p.delta ∧ p.delta ≤ 2 ∧
  0 < p.t ∧ p.t ≤ 1

instance LorenzParams.instDecidableInBounds (p : LorenzParams) : Decidable (p.inBounds) := by
  unfold LorenzParams.inBounds
  infer_instance

/-- The default parameters from the Kaos repo satisfy the validity bounds. -/
theorem LorenzParams.default_inBounds : LorenzParams.default.inBounds := by
  decide

/-- Boolean bounds check, for runtime-style use. -/
def LorenzParams.check (p : LorenzParams) : Bool :=
  decide (p.inBounds)

/-- Per-parameter bounds report. -/
def LorenzParams.report (p : LorenzParams) : List (String × Bool) :=
  [ ("a in (0, 30]",   decide (0 < p.a ∧ p.a ≤ 30))
  , ("b in (0, 60]",   decide (0 < p.b ∧ p.b ≤ 60))
  , ("c in (0, 5]",    decide (0 < p.c ∧ p.c ≤ 5))
  , ("delta in (0, 2]", decide (0 < p.delta ∧ p.delta ≤ 2))
  , ("t in (0, 1]",    decide (0 < p.t ∧ p.t ≤ 1)) ]

/-- Per-parameter certified stability ranges. -/
structure LorenzSafeRanges where
  a : ClosedInterval
  b : ClosedInterval
  c : ClosedInterval
  delta : ClosedInterval
  t : ClosedInterval
  deriving Repr

def LorenzSafeRanges.contains (r : LorenzSafeRanges) (p : LorenzParams) : Prop :=
  r.a.contains p.a ∧ r.b.contains p.b ∧ r.c.contains p.c ∧
  r.delta.contains p.delta ∧ r.t.contains p.t

instance LorenzSafeRanges.instDecidableContains (r : LorenzSafeRanges) (p : LorenzParams) :
    Decidable (r.contains p) := by
  unfold LorenzSafeRanges.contains ClosedInterval.contains
  infer_instance

def LorenzSafeRanges.containsBool (r : LorenzSafeRanges) (p : LorenzParams) : Bool :=
  decide (r.contains p)

def LorenzSafeRanges.report (r : LorenzSafeRanges) (p : LorenzParams) : List (String × Bool) :=
  [ ("a", r.a.containsBool p.a)
  , ("b", r.b.containsBool p.b)
  , ("c", r.c.containsBool p.c)
  , ("delta", r.delta.containsBool p.delta)
  , ("t", r.t.containsBool p.t) ]

/-- Stability ranges reported by 1D sweeps (201 pts/param, 10000 Euler steps,
failure = NaN/inf or |state| > 3.4e38). Lorenz is stable over the whole scanned
range for every parameter; bounds are the scanned ranges, as exact rationals. -/
def lorenzSafeRanges : LorenzSafeRanges :=
  { a := ⟨1, 30⟩
    b := ⟨1, 60⟩
    c := ⟨1 / 2, 5⟩
    delta := ⟨1 / 10, 2⟩
    t := ⟨1 / 10000, 1 / 20⟩ }

/-- Certificate: the Kaos Lorenz defaults lie inside the reported
stability ranges. -/
theorem default_in_lorenzSafeRanges : lorenzSafeRanges.contains LorenzParams.default := by
  decide

example : LorenzParams.check LorenzParams.default = true := by
  decide

example : LorenzParams.check { LorenzParams.default with a := 0 } = false := by
  decide

#eval LorenzParams.default
#eval LorenzParams.report LorenzParams.default
#eval lorenzSafeRanges.report LorenzParams.default
#eval lorenzSafeRanges.containsBool LorenzParams.default

end Kaos
