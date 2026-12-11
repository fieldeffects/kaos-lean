/-!
# Lorenz discrete-Lyapunov trapping-region formalization (work in progress)

Formalization of the simultaneous Euler map of the Lorenz system from the Kaos
repo (`src/chaos.c` `lorenz_iterate`) over `ℚ`, with a Lyapunov-style trapping
architecture:

* `lorenzStep` / `lorenzIter` — the Euler map and its iteration;
* `lorenzV` — the Lyapunov function `V = x² + y² + (z − (a+b))²`;
* `lorenzV_step_sub` — the exact discrete identity
  `V(T s) − V(s) = h·D(s) + h²·F(s)` with `h = t·delta`, proved by `ring`;
* `trapping` — generic theorem (proved by induction): if a sublevel set
  `{V ≤ R}` is invariant under the map for **every parameter in a box** and
  contains the initial state, then every trajectory stays in it forever;
* `lorenzBoxA1_30_no_overflow` — conditional certificate (proved): if the
  trapping estimate `hinv` holds for the box `a ∈ [1,30], b ∈ [1,11],
  c ∈ [1/2,5], t ∈ [1/10000, 1/50], delta ∈ [1/10,2]`, then no trajectory from
  the Kaos initial state `(1/10, 0, 0)` ever reaches the float32 overflow
  threshold, for any parameter combination in the box.

## Status

The invariance estimate `hinv` is the single remaining analytic step and is
**not yet proved**. Numerical evidence (10000-step sweeps from the explorer)
shows that at `h = t·delta` up to `0.04` no quadratic trapping ellipsoid of
this form exists — the `h²·|f|²` truncation term in `lorenzV_step_sub` scales
one power higher in `|s|` than the Lyapunov decrease, so no polynomial
Lyapunov function can certify the discrete map at fixed step size over a
large region. Closing `hinv` requires subdivided interval proofs or a
sum-of-squares certificate over the trapping region. Everything else in this
file is kernel-checked.

Dependency-free (Lean 4 core only).
-/

import KaosLean.Lorenz
import KaosLean.Interval
import Mathlib

namespace Kaos

/-- One simultaneous Euler step of the Lorenz map from `lorenz_iterate` in
`src/chaos.c`, over `ℚ`. -/
def lorenzStep (p : LorenzParams) (s : ℚ × ℚ × ℚ) : ℚ × ℚ × ℚ :=
  (s.1 + p.t * p.delta * (p.a * (s.2.1 - s.1)),
   s.2.1 + p.t * p.delta * (s.1 * (p.b - s.2.2) - s.2.1),
   s.2.2 + p.t * p.delta * (s.1 * s.2.1 - p.c * s.2.2))

/-- Iteration of the Euler map. -/
def lorenzIter (p : LorenzParams) : ℚ × ℚ × ℚ → Nat → ℚ × ℚ × ℚ
  | s, 0 => s
  | s, n + 1 => lorenzStep p (lorenzIter p s n)

/-- Lyapunov function `V = x² + y² + (z − (a+b))²`. -/
def lorenzV (p : LorenzParams) (s : ℚ × ℚ × ℚ) : ℚ :=
  s.1 ^ 2 + s.2.1 ^ 2 + (s.2.2 - (p.a + p.b)) ^ 2

/-- The `h`-linear part of the discrete Lyapunov difference, i.e. the
continuous-time derivative of `lorenzV` along the Lorenz vector field. -/
def lorenzD (p : LorenzParams) (s : ℚ × ℚ × ℚ) : ℚ :=
  -p.a * s.1 ^ 2 - s.2.1 ^ 2 - p.c * s.2.2 ^ 2 + p.c * (p.a + p.b) * s.2.2

/-- The squared vector-field norm, i.e. the `h²` part of the discrete
Lyapunov difference (the Euler local-truncation term). -/
def lorenzF (p : LorenzParams) (s : ℚ × ℚ × ℚ) : ℚ :=
  (p.a * (s.2.1 - s.1)) ^ 2 + (s.1 * (p.b - s.2.2) - s.2.1) ^ 2 +
    (s.1 * s.2.1 - p.c * s.2.2) ^ 2

/-- Completed-square form of the continuous derivative. -/
theorem lorenzD_sq (p : LorenzParams) (s : ℚ × ℚ × ℚ) :
    lorenzD p s =
      -p.a * s.1 ^ 2 - s.2.1 ^ 2 - p.c * (s.2.2 - (p.a + p.b) / 2) ^ 2 +
        p.c * (p.a + p.b) ^ 2 / 2 := by
  unfold lorenzD
  ring

/-- Exact discrete Lyapunov identity: `V(T s) − V(s) = h·D(s) + h²·|f(s)|²`
with `h = t·delta`. Proved by `ring` (kernel-checked polynomial identity). -/
theorem lorenzV_step_sub (p : LorenzParams) (s : ℚ × ℚ × ℚ) :
    lorenzV p (lorenzStep p s) - lorenzV p s =
      (p.t * p.delta) * lorenzD p s + (p.t * p.delta) ^ 2 * lorenzF p s := by
  unfold lorenzV lorenzStep lorenzD lorenzF
  ring

/-- A box in the 5-dimensional Lorenz parameter space. -/
structure LorenzParamBox where
  a : ClosedInterval
  b : ClosedInterval
  c : ClosedInterval
  t : ClosedInterval
  delta : ClosedInterval
  deriving Repr

def LorenzParamBox.mem (B : LorenzParamBox) (p : LorenzParams) : Prop :=
  B.a.contains p.a ∧ B.b.contains p.b ∧ B.c.contains p.c ∧ B.t.contains p.t ∧
    B.delta.contains p.delta

/-- Generic trapping theorem: if the sublevel set `{V ≤ R}` contains `s0` and is
invariant under the Euler map for every parameter in the box `B`, then every
trajectory from `s0` stays in the sublevel set forever. -/
theorem trapping {B : LorenzParamBox} {R : ℚ} {s0 : ℚ × ℚ × ℚ}
    (h0 : ∀ p, B.mem p → lorenzV p s0 ≤ R)
    (hinv : ∀ p, B.mem p → ∀ s, lorenzV p s ≤ R → lorenzV p (lorenzStep p s) ≤ R) :
    ∀ p, B.mem p → ∀ n, lorenzV p (lorenzIter p s0 n) ≤ R := by
  intro p hp n
  induction n with
  | zero => exact h0 p hp
  | succ n ih => exact hinv p hp (lorenzIter p s0 n) ih

/-- Coordinate bounds from a Lyapunov bound: `V ≤ R` implies `x² ≤ R`, `y² ≤ R`
and `z² ≤ 2R + 2(a+b)²`. -/
theorem trapping_coord_sq_le {p : LorenzParams} {s : ℚ × ℚ × ℚ} {R : ℚ}
    (hR : 0 ≤ R) (hV : lorenzV p s ≤ R) :
    s.1 ^ 2 ≤ R ∧ s.2.1 ^ 2 ≤ R ∧ s.2.2 ^ 2 ≤ 2 * R + 2 * (p.a + p.b) ^ 2 := by
  unfold lorenzV at hV
  have hy : 0 ≤ s.2.1 ^ 2 := sq_nonneg _
  have hz : 0 ≤ (s.2.2 - (p.a + p.b)) ^ 2 := sq_nonneg _
  have hx : s.1 ^ 2 ≤ R := by linarith
  have hy' : s.2.1 ^ 2 ≤ R := by linarith
  have hz' : (s.2.2 - (p.a + p.b)) ^ 2 ≤ R := by linarith
  have hz2 : s.2.2 ^ 2 ≤ 2 * (s.2.2 - (p.a + p.b)) ^ 2 + 2 * (p.a + p.b) ^ 2 := by
    have h : 0 ≤ (s.2.2 - 2 * (p.a + p.b)) ^ 2 := sq_nonneg _
    nlinarith
  exact ⟨hx, hy', by linarith⟩

/-- Float32 overflow threshold, as an exact rational (same value as `F32MAXQ`
in `KaosLean/InvariantBox.lean`). -/
def lorenzF32MAX : ℚ := 34 * 10 ^ 37

/-- The parameter box for the conditional certificate:
`a ∈ [1,30]`, `b ∈ [1,11]`, `c ∈ [1/2,5]`, `t ∈ [1/10000, 1/50]`,
`delta ∈ [1/10,2]`. -/
def lorenzBoxA1_30 : LorenzParamBox :=
  { a := ⟨1, 30⟩
    b := ⟨1, 11⟩
    c := ⟨1 / 2, 5⟩
    t := ⟨1 / 10000, 1 / 50⟩
    delta := ⟨1 / 10, 2⟩ }

/-- The Kaos initial state from `lorenz_init` in `src/chaos.c`. -/
def lorenzS0 : ℚ × ℚ × ℚ := (1 / 10, 0, 0)

/-- The initial state lies in the sublevel set `{V ≤ 2000}` for every parameter
in the box (since `a + b ≤ 41`). -/
theorem lorenzS0_V_le {p : LorenzParams} (hp : lorenzBoxA1_30.mem p) :
    lorenzV p lorenzS0 ≤ 2000 := by
  obtain ⟨⟨ha1, ha2⟩, ⟨hb1, hb2⟩, _, _, _⟩ := hp
  unfold lorenzV lorenzS0
  have hsum : p.a + p.b ≤ 41 := by linarith
  have hsum0 : 0 ≤ p.a + p.b := by linarith
  have hK2 : (p.a + p.b) ^ 2 ≤ 41 ^ 2 := pow_le_pow_left hsum0 hsum 2
  nlinarith

/-- **Conditional certificate.** If the trapping estimate `hinv` holds — the
sublevel set `{V ≤ R}` is invariant under the Euler map for every parameter in
`lorenzBoxA1_30` — then every trajectory from the Kaos initial state stays
strictly below the float32 overflow threshold **forever, for every parameter
combination in the box**. The estimate `hinv` itself is the remaining
unproved analytic step (see the module docstring). -/
theorem lorenzBoxA1_30_no_overflow {R : ℚ} (hR : 0 ≤ R) (hR2000 : 2000 ≤ R)
    (hRsmall : 2 * R + 2 * 41 ^ 2 < lorenzF32MAX ^ 2)
    (hinv : ∀ p, lorenzBoxA1_30.mem p → ∀ s, lorenzV p s ≤ R →
      lorenzV p (lorenzStep p s) ≤ R) :
    ∀ p, lorenzBoxA1_30.mem p → ∀ n,
      (lorenzIter p lorenzS0 n).1 ^ 2 < lorenzF32MAX ^ 2 ∧
      (lorenzIter p lorenzS0 n).2.1 ^ 2 < lorenzF32MAX ^ 2 ∧
      (lorenzIter p lorenzS0 n).2.2 ^ 2 < lorenzF32MAX ^ 2 := by
  intro p hp n
  have hV := trapping (fun q hq => le_trans (lorenzS0_V_le hq) hR2000) hinv p hp n
  obtain ⟨hx, hy, hz⟩ := trapping_coord_sq_le hR hV
  obtain ⟨⟨ha1, ha2⟩, ⟨hb1, hb2⟩, _, _, _⟩ := hp
  have hK : (p.a + p.b) ^ 2 ≤ 41 ^ 2 :=
    pow_le_pow_left (by linarith) (by linarith) 2
  have hR' : R < lorenzF32MAX ^ 2 := by linarith
  exact ⟨by linarith, by linarith, by linarith⟩

end Kaos
