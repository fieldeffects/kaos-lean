/-!
# Generic trapping-region certificates for all Kaos systems (work in progress)

Generic version of the Lorenz trapping architecture (`KaosLean/LorenzTrapping.lean`):
for any parameter box, map `step`, and squared norm `sqNorm`, the theorem
`conditional_safe` (proved by induction, kernel-checked) states:

  if the sublevel set `{sqNorm ≤ R}` contains the initial state and is invariant
  under `step` for **every parameter in the box**, then every trajectory stays in it
  forever, hence every coordinate stays below the float32 overflow threshold.

Each polynomial system from the Kaos repo then gets a `<sys>_conditional_safe`
theorem over its reported safe-range box, with the invariance estimate as an
explicit (still unproved) hypothesis `hinv`. Ikeda, Kaplan-Yorke and Yu-Wang are
excluded: their maps use `cos`/`exp`/`mod`, which are not expressible over `ℚ`.
-/

import KaosLean.InvariantBox
import KaosLean.LorenzTrapping
import KaosLean.Roessler
import KaosLean.Hopf
import KaosLean.Helmholz
import KaosLean.Sprott
import KaosLean.SprottLinz
import KaosLean.SprottLinzD
import KaosLean.Sprott6
import KaosLean.RayleighBenard
import KaosLean.Wang
import KaosLean.Tsucs
import KaosLean.Aizawa
import KaosLean.Halvorsen
import KaosLean.Duffing
import KaosLean.Henon
import KaosLean.Gingerbreadman
import KaosLean.VanDerPol
import KaosLean.RabinovichFabrikant
import KaosLean.ChenLee
import KaosLean.Chua
import Mathlib

namespace Kaos

/-- Iteration of a parameterized map. -/
def iter {P S : Type} (step : P → S → S) (p : P) : S → Nat → S
  | s, 0 => s
  | s, n + 1 => step p (iter step p s n)

/-- Squared norm and coordinate list for 2D / 3D / 4D rational states. -/
def sqNorm2 (s : ℚ × ℚ) : ℚ := s.1 ^ 2 + s.2 ^ 2
def coords2 (s : ℚ × ℚ) : List ℚ := [s.1, s.2]
def sqNorm3 (s : ℚ × ℚ × ℚ) : ℚ := s.1 ^ 2 + s.2.1 ^ 2 + s.2.2 ^ 2
def coords3 (s : ℚ × ℚ × ℚ) : List ℚ := [s.1, s.2.1, s.2.2]
def sqNorm4 (s : ℚ × ℚ × ℚ × ℚ) : ℚ := s.1 ^ 2 + s.2.1 ^ 2 + s.2.2.1 ^ 2 + s.2.2.2 ^ 2
def coords4 (s : ℚ × ℚ × ℚ × ℚ) : List ℚ := [s.1, s.2.1, s.2.2.1, s.2.2.2]

theorem sqNorm2_ge {s : ℚ × ℚ} {c : ℚ} (h : c ∈ coords2 s) : c ^ 2 ≤ sqNorm2 s := by
  simp only [coords2, List.mem_cons, List.mem_singleton] at h
  rcases h with rfl | rfl
  · unfold sqNorm2; linarith [sq_nonneg s.2]
  · unfold sqNorm2; linarith [sq_nonneg s.1]

theorem sqNorm3_ge {s : ℚ × ℚ × ℚ} {c : ℚ} (h : c ∈ coords3 s) : c ^ 2 ≤ sqNorm3 s := by
  simp only [coords3, List.mem_cons, List.mem_singleton] at h
  rcases h with rfl | rfl | rfl
  · unfold sqNorm3; linarith [sq_nonneg s.2.1, sq_nonneg s.2.2]
  · unfold sqNorm3; linarith [sq_nonneg s.1, sq_nonneg s.2.2]
  · unfold sqNorm3; linarith [sq_nonneg s.1, sq_nonneg s.2.1]

theorem sqNorm4_ge {s : ℚ × ℚ × ℚ × ℚ} {c : ℚ} (h : c ∈ coords4 s) : c ^ 2 ≤ sqNorm4 s := by
  simp only [coords4, List.mem_cons, List.mem_singleton] at h
  rcases h with rfl | rfl | rfl | rfl
  · unfold sqNorm4; linarith [sq_nonneg s.2.1, sq_nonneg s.2.2.1, sq_nonneg s.2.2.2]
  · unfold sqNorm4; linarith [sq_nonneg s.1, sq_nonneg s.2.2.1, sq_nonneg s.2.2.2]
  · unfold sqNorm4; linarith [sq_nonneg s.1, sq_nonneg s.2.1, sq_nonneg s.2.2.2]
  · unfold sqNorm4; linarith [sq_nonneg s.1, sq_nonneg s.2.1, sq_nonneg s.2.2.1]

/-- Radius of the trapping sublevel set used in the conditional certificates:
comfortably below the float32 overflow threshold squared. -/
def trapR : ℚ := 10 ^ 76

/-- Generic conditional certificate (proved by induction, kernel-checked):
if `{sqNorm ≤ R}` contains `s0` and is invariant under `step` for every parameter
in `box`, then no trajectory from `s0` ever reaches the float32 overflow
threshold, for any parameter combination in the box. -/
theorem conditional_safe {P S : Type} (step : P → S → S) (sqNorm : S → ℚ)
    (coords : S → List ℚ) (box : P → Prop) (s0 : S) (R : ℚ)
    (hR : 0 ≤ R) (hRsmall : R < lorenzF32MAX ^ 2)
    (hcoords : ∀ s c, c ∈ coords s → c ^ 2 ≤ sqNorm s)
    (h0 : ∀ p, box p → sqNorm s0 ≤ R)
    (hinv : ∀ p, box p → ∀ s, sqNorm s ≤ R → sqNorm (step p s) ≤ R) :
    ∀ p, box p → ∀ n : Nat, ∀ c ∈ coords (iter step p s0 n), c ^ 2 < lorenzF32MAX ^ 2 := by
  intro p hp n c hc
  have hV : sqNorm (iter step p s0 n) ≤ R := by
    induction n with
    | zero => exact h0 p hp
    | succ n ih => exact hinv p hp _ ih
  have h := hcoords _ c hc
  linarith

/-! ## 3D systems -/

def stepQ (p : TSUCS2Params) (s : ℚ × ℚ × ℚ) : ℚ × ℚ × ℚ :=
  (s.1 + p.t * (p.a * (s.2.1 - s.1) + p.b * s.1 * s.2.2),
   s.2.1 + p.t * (p.c * s.1 - s.1 * s.2.2 + p.d * s.2.1),
   s.2.2 + p.t * (p.e * s.2.2 + s.1 * s.2.1 - p.f * s.1 * s.1))

theorem tsucs2_conditional_safe
    (hinv : ∀ p : TSUCS2Params, standardSafeRanges.contains p →
      ∀ s, sqNorm3 s ≤ trapR → sqNorm3 (stepQ p s) ≤ trapR) :
    ∀ p : TSUCS2Params, standardSafeRanges.contains p → ∀ n : Nat,
      ∀ c ∈ coords3 (iter stepQ p (1, 1, 1) n), c ^ 2 < lorenzF32MAX ^ 2 :=
  conditional_safe stepQ sqNorm3 coords3 (fun p => standardSafeRanges.contains p) (1, 1, 1)
    trapR (by norm_num) (by norm_num) sqNorm3_ge (fun _ _ => by norm_num) hinv

theorem lorenz_conditional_safe
    (hinv : ∀ p : LorenzParams, lorenzSafeRanges.contains p →
      ∀ s, sqNorm3 s ≤ trapR → sqNorm3 (lorenzStep p s) ≤ trapR) :
    ∀ p : LorenzParams, lorenzSafeRanges.contains p → ∀ n : Nat,
      ∀ c ∈ coords3 (iter lorenzStep p lorenzS0 n), c ^ 2 < lorenzF32MAX ^ 2 :=
  conditional_safe lorenzStep sqNorm3 coords3 (fun p => lorenzSafeRanges.contains p) lorenzS0
    trapR (by norm_num) (by norm_num) sqNorm3_ge (fun _ _ => by norm_num) hinv

def roesslerStep (p : RoesslerParams) (s : ℚ × ℚ × ℚ) : ℚ × ℚ × ℚ :=
  (s.1 + p.t * (-s.2.1 - s.2.2),
   s.2.1 + p.t * (s.1 + p.a * s.2.1),
   s.2.2 + p.t * (p.b + s.2.2 * (s.1 - p.c)))

theorem roessler_conditional_safe
    (hinv : ∀ p : RoesslerParams, roesslerSafeRanges.contains p →
      ∀ s, sqNorm3 s ≤ trapR → sqNorm3 (roesslerStep p s) ≤ trapR) :
    ∀ p : RoesslerParams, roesslerSafeRanges.contains p → ∀ n : Nat,
      ∀ c ∈ coords3 (iter roesslerStep p (1, 1, 1) n), c ^ 2 < lorenzF32MAX ^ 2 :=
  conditional_safe roesslerStep sqNorm3 coords3 (fun p => roesslerSafeRanges.contains p) (1, 1, 1)
    trapR (by norm_num) (by norm_num) sqNorm3_ge (fun _ _ => by norm_num) hinv

def helmholzStep (p : HelmholzParams) (s : ℚ × ℚ × ℚ) : ℚ × ℚ × ℚ :=
  (s.1 + p.t * s.2.1,
   s.2.1 + p.t * p.theta * s.2.2,
   s.2.2 + p.t * (-s.2.2 - p.delta * s.2.1 - s.1 - s.1 * s.1))

theorem helmholz_conditional_safe
    (hinv : ∀ p : HelmholzParams, helmholzSafeRanges.contains p →
      ∀ s, sqNorm3 s ≤ trapR → sqNorm3 (helmholzStep p s) ≤ trapR) :
    ∀ p : HelmholzParams, helmholzSafeRanges.contains p → ∀ n : Nat,
      ∀ c ∈ coords3 (iter helmholzStep p (1 / 10, 1 / 10, 1 / 10) n), c ^ 2 < lorenzF32MAX ^ 2 :=
  conditional_safe helmholzStep sqNorm3 coords3 (fun p => helmholzSafeRanges.contains p) (1 / 10, 1 / 10, 1 / 10)
    trapR (by norm_num) (by norm_num) sqNorm3_ge (fun _ _ => by norm_num) hinv

def sprottStep (p : SprottParams) (s : ℚ × ℚ × ℚ) : ℚ × ℚ × ℚ :=
  (s.1 + p.t * s.2.1,
   s.2.1 + p.t * (s.2.1 * s.2.2 - s.1),
   s.2.2 + p.t * (1 - s.2.1 * s.2.1))

theorem sprott_conditional_safe
    (hinv : ∀ p : SprottParams, sprottSafeRanges.contains p →
      ∀ s, sqNorm3 s ≤ trapR → sqNorm3 (sprottStep p s) ≤ trapR) :
    ∀ p : SprottParams, sprottSafeRanges.contains p → ∀ n : Nat,
      ∀ c ∈ coords3 (iter sprottStep p (1 / 10, 1 / 10, 1 / 10) n), c ^ 2 < lorenzF32MAX ^ 2 :=
  conditional_safe sprottStep sqNorm3 coords3 (fun p => sprottSafeRanges.contains p) (1 / 10, 1 / 10, 1 / 10)
    trapR (by norm_num) (by norm_num) sqNorm3_ge (fun _ _ => by norm_num) hinv

def sprottLinzStep (p : SprottLinzParams) (s : ℚ × ℚ × ℚ) : ℚ × ℚ × ℚ :=
  (s.1 + p.t * (s.2.1 + s.2.2),
   s.2.1 + p.t * (s.2.1 * p.a - s.1),
   s.2.2 + p.t * (s.1 * s.1 - s.2.2))

theorem sprottlinz_conditional_safe
    (hinv : ∀ p : SprottLinzParams, sprottLinzSafeRanges.contains p →
      ∀ s, sqNorm3 s ≤ trapR → sqNorm3 (sprottLinzStep p s) ≤ trapR) :
    ∀ p : SprottLinzParams, sprottLinzSafeRanges.contains p → ∀ n : Nat,
      ∀ c ∈ coords3 (iter sprottLinzStep p (1 / 10, 1 / 10, 1 / 10) n), c ^ 2 < lorenzF32MAX ^ 2 :=
  conditional_safe sprottLinzStep sqNorm3 coords3 (fun p => sprottLinzSafeRanges.contains p) (1 / 10, 1 / 10, 1 / 10)
    trapR (by norm_num) (by norm_num) sqNorm3_ge (fun _ _ => by norm_num) hinv

def sprottLinzDStep (p : SprottLinzDParams) (s : ℚ × ℚ × ℚ) : ℚ × ℚ × ℚ :=
  (s.1 - p.t * s.2.1,
   s.2.1 + p.t * (s.1 + s.2.2),
   s.2.2 + p.t * (s.1 * s.2.2 + p.a * s.2.1 * s.2.1))

theorem sprottlinzd_conditional_safe
    (hinv : ∀ p : SprottLinzDParams, sprottLinzDSafeRanges.contains p →
      ∀ s, sqNorm3 s ≤ trapR → sqNorm3 (sprottLinzDStep p s) ≤ trapR) :
    ∀ p : SprottLinzDParams, sprottLinzDSafeRanges.contains p → ∀ n : Nat,
      ∀ c ∈ coords3 (iter sprottLinzDStep p (1 / 10, 1 / 10, 1 / 10) n), c ^ 2 < lorenzF32MAX ^ 2 :=
  conditional_safe sprottLinzDStep sqNorm3 coords3 (fun p => sprottLinzDSafeRanges.contains p) (1 / 10, 1 / 10, 1 / 10)
    trapR (by norm_num) (by norm_num) sqNorm3_ge (fun _ _ => by norm_num) hinv

def sprott6Step (p : Sprott6Params) (s : ℚ × ℚ × ℚ) : ℚ × ℚ × ℚ :=
  (s.1 + p.t * s.2.1 * p.a,
   s.2.1 - p.t * (s.2.1 * s.2.2 + s.1),
   s.2.2 + p.t * (p.b * s.2.1 * s.2.1 - p.c * s.1 - p.d))

theorem sprott6_conditional_safe
    (hinv : ∀ p : Sprott6Params, sprott6SafeRanges.contains p →
      ∀ s, sqNorm3 s ≤ trapR → sqNorm3 (sprott6Step p s) ≤ trapR) :
    ∀ p : Sprott6Params, sprott6SafeRanges.contains p → ∀ n : Nat,
      ∀ c ∈ coords3 (iter sprott6Step p (1 / 10, 1 / 10, 1 / 10) n), c ^ 2 < lorenzF32MAX ^ 2 :=
  conditional_safe sprott6Step sqNorm3 coords3 (fun p => sprott6SafeRanges.contains p) (1 / 10, 1 / 10, 1 / 10)
    trapR (by norm_num) (by norm_num) sqNorm3_ge (fun _ _ => by norm_num) hinv

def rayleighBenardStep (p : RayleighBenardParams) (s : ℚ × ℚ × ℚ) : ℚ × ℚ × ℚ :=
  (p.t * (-p.a * s.1 + p.a * s.2.1),
   p.t * (p.r * s.1 - s.2.1 - s.1 * s.2.2),
   p.t * (s.1 * s.2.1 - p.b * s.2.2))

theorem rayleighbenard_conditional_safe
    (hinv : ∀ p : RayleighBenardParams, rayleighBenardSafeRanges.contains p →
      ∀ s, sqNorm3 s ≤ trapR → sqNorm3 (rayleighBenardStep p s) ≤ trapR) :
    ∀ p : RayleighBenardParams, rayleighBenardSafeRanges.contains p → ∀ n : Nat,
      ∀ c ∈ coords3 (iter rayleighBenardStep p (1 / 100, 0, 0) n), c ^ 2 < lorenzF32MAX ^ 2 :=
  conditional_safe rayleighBenardStep sqNorm3 coords3 (fun p => rayleighBenardSafeRanges.contains p) (1 / 100, 0, 0)
    trapR (by norm_num) (by norm_num) sqNorm3_ge (fun _ _ => by norm_num) hinv

def tsucsStep (p : TsucsParams) (s : ℚ × ℚ × ℚ) : ℚ × ℚ × ℚ :=
  (s.1 + p.t * (p.a * (s.2.1 - s.1) + p.b * s.1 * s.2.2),
   s.2.1 + p.t * (p.c * s.2.1 - s.1 * s.2.2),
   s.2.2 + p.t * (p.d * s.2.2 + s.1 * s.2.1 - p.e * s.1 * s.1))

theorem tsucs_conditional_safe
    (hinv : ∀ p : TsucsParams, tsucsSafeRanges.contains p →
      ∀ s, sqNorm3 s ≤ trapR → sqNorm3 (tsucsStep p s) ≤ trapR) :
    ∀ p : TsucsParams, tsucsSafeRanges.contains p → ∀ n : Nat,
      ∀ c ∈ coords3 (iter tsucsStep p (1, 1, 1) n), c ^ 2 < lorenzF32MAX ^ 2 :=
  conditional_safe tsucsStep sqNorm3 coords3 (fun p => tsucsSafeRanges.contains p) (1, 1, 1)
    trapR (by norm_num) (by norm_num) sqNorm3_ge (fun _ _ => by norm_num) hinv

def aizawaStep (p : AizawaParams) (s : ℚ × ℚ × ℚ) : ℚ × ℚ × ℚ :=
  (s.1 + p.t * ((s.2.2 - p.b) * s.1 - p.d * s.2.1),
   s.2.1 + p.t * ((s.2.2 - p.b) * s.2.1 + p.d * s.1),
   s.2.2 + p.t * (p.c + p.a * s.2.2 - s.2.2 ^ 3 / 3 - (s.1 ^ 2 + s.2.1 ^ 2) * (1 + p.e * s.2.2) + p.f * s.2.2 * s.1 ^ 3))

theorem aizawa_conditional_safe
    (hinv : ∀ p : AizawaParams, aizawaSafeRanges.contains p →
      ∀ s, sqNorm3 s ≤ trapR → sqNorm3 (aizawaStep p s) ≤ trapR) :
    ∀ p : AizawaParams, aizawaSafeRanges.contains p → ∀ n : Nat,
      ∀ c ∈ coords3 (iter aizawaStep p (1 / 10, 0, 0) n), c ^ 2 < lorenzF32MAX ^ 2 :=
  conditional_safe aizawaStep sqNorm3 coords3 (fun p => aizawaSafeRanges.contains p) (1 / 10, 0, 0)
    trapR (by norm_num) (by norm_num) sqNorm3_ge (fun _ _ => by norm_num) hinv

def halvorsenStep (p : HalvorsenParams) (s : ℚ × ℚ × ℚ) : ℚ × ℚ × ℚ :=
  (s.1 + p.t * (-p.a * s.1 - 4 * s.2.1 - 4 * s.2.2 - s.2.1 * s.2.1),
   s.2.1 + p.t * (-p.a * s.2.1 - 4 * s.2.2 - 4 * s.1 - s.2.2 * s.2.2),
   s.2.2 + p.t * (-p.a * s.2.2 - 4 * s.1 - 4 * s.2.1 - s.1 * s.1))

theorem halvorsen_conditional_safe
    (hinv : ∀ p : HalvorsenParams, halvorsenSafeRanges.contains p →
      ∀ s, sqNorm3 s ≤ trapR → sqNorm3 (halvorsenStep p s) ≤ trapR) :
    ∀ p : HalvorsenParams, halvorsenSafeRanges.contains p → ∀ n : Nat,
      ∀ c ∈ coords3 (iter halvorsenStep p (1 / 10, 0, 0) n), c ^ 2 < lorenzF32MAX ^ 2 :=
  conditional_safe halvorsenStep sqNorm3 coords3 (fun p => halvorsenSafeRanges.contains p) (1 / 10, 0, 0)
    trapR (by norm_num) (by norm_num) sqNorm3_ge (fun _ _ => by norm_num) hinv

def rabinovichFabrikantStep (p : RabinovichFabrikantParams) (s : ℚ × ℚ × ℚ) : ℚ × ℚ × ℚ :=
  (s.1 + p.t * (s.2.1 * (s.1 - 1 + s.1 * s.1) + p.theta * s.1),
   s.2.1 + p.t * (s.1 * (3 * s.2.2 + 1 - s.1 * s.1) + p.theta * s.2.1),
   s.2.2 - 2 * p.t * s.2.2 * (p.alpha + s.1 * s.2.1))

theorem rabinovichfabrikant_conditional_safe
    (hinv : ∀ p : RabinovichFabrikantParams, rabinovichFabrikantSafeRanges.contains p →
      ∀ s, sqNorm3 s ≤ trapR → sqNorm3 (rabinovichFabrikantStep p s) ≤ trapR) :
    ∀ p : RabinovichFabrikantParams, rabinovichFabrikantSafeRanges.contains p → ∀ n : Nat,
      ∀ c ∈ coords3 (iter rabinovichFabrikantStep p (1 / 10, 1 / 10, 1 / 10) n), c ^ 2 < lorenzF32MAX ^ 2 :=
  conditional_safe rabinovichFabrikantStep sqNorm3 coords3 (fun p => rabinovichFabrikantSafeRanges.contains p) (1 / 10, 1 / 10, 1 / 10)
    trapR (by norm_num) (by norm_num) sqNorm3_ge (fun _ _ => by norm_num) hinv

def chenLeeStep (p : ChenLeeParams) (s : ℚ × ℚ × ℚ) : ℚ × ℚ × ℚ :=
  (s.1 + p.t * p.a * (s.2.1 - s.1),
   s.2.1 + p.t * ((p.c - p.a) * s.1 - s.1 * s.2.2 + p.c * s.2.1),
   s.2.2 + p.t * (s.1 * s.2.1 - p.b * s.2.2))

theorem chenlee_conditional_safe
    (hinv : ∀ p : ChenLeeParams, chenLeeSafeRanges.contains p →
      ∀ s, sqNorm3 s ≤ trapR → sqNorm3 (chenLeeStep p s) ≤ trapR) :
    ∀ p : ChenLeeParams, chenLeeSafeRanges.contains p → ∀ n : Nat,
      ∀ c ∈ coords3 (iter chenLeeStep p (1, 1, 1) n), c ^ 2 < lorenzF32MAX ^ 2 :=
  conditional_safe chenLeeStep sqNorm3 coords3 (fun p => chenLeeSafeRanges.contains p) (1, 1, 1)
    trapR (by norm_num) (by norm_num) sqNorm3_ge (fun _ _ => by norm_num) hinv

def chuaStep (p : ChuaParams) (s : ℚ × ℚ × ℚ) : ℚ × ℚ × ℚ :=
  (p.t * (p.alpha * (s.2.1 - s.1 - (p.ma * s.1 + (p.ma - p.mb) / 2 * (|s.1 + 1| - |s.1 - 1|)))),
   p.t * (s.1 - s.2.1 + s.2.2),
   -p.t * p.beta * s.2.1)

theorem chua_conditional_safe
    (hinv : ∀ p : ChuaParams, chuaSafeRanges.contains p →
      ∀ s, sqNorm3 s ≤ trapR → sqNorm3 (chuaStep p s) ≤ trapR) :
    ∀ p : ChuaParams, chuaSafeRanges.contains p → ∀ n : Nat,
      ∀ c ∈ coords3 (iter chuaStep p (1, 1, 1) n), c ^ 2 < lorenzF32MAX ^ 2 :=
  conditional_safe chuaStep sqNorm3 coords3 (fun p => chuaSafeRanges.contains p) (1, 1, 1)
    trapR (by norm_num) (by norm_num) sqNorm3_ge (fun _ _ => by norm_num) hinv

/-! ## 2D systems -/

def hopfStep (p : HopfParams) (s : ℚ × ℚ) : ℚ × ℚ :=
  (s.1 + p.t * (-s.2 + s.1 * (p.p - (s.1 ^ 2 + s.2 ^ 2))),
   s.2 + p.t * (s.1 + s.2 * (p.p - (s.1 ^ 2 + s.2 ^ 2))))

theorem hopf_conditional_safe
    (hinv : ∀ p : HopfParams, hopfSafeRanges.contains p →
      ∀ s, sqNorm2 s ≤ trapR → sqNorm2 (hopfStep p s) ≤ trapR) :
    ∀ p : HopfParams, hopfSafeRanges.contains p → ∀ n : Nat,
      ∀ c ∈ coords2 (iter hopfStep p (1 / 100, 1 / 100) n), c ^ 2 < lorenzF32MAX ^ 2 :=
  conditional_safe hopfStep sqNorm2 coords2 (fun p => hopfSafeRanges.contains p) (1 / 100, 1 / 100)
    trapR (by norm_num) (by norm_num) sqNorm2_ge (fun _ _ => by norm_num) hinv

def vanDerPolStep (p : VanDerPolParams) (s : ℚ × ℚ) : ℚ × ℚ :=
  (s.1 + p.t * s.2,
   s.2 + p.t * (p.m * (p.f - s.1 ^ 2) * s.2 - s.1))

theorem vanderpol_conditional_safe
    (hinv : ∀ p : VanDerPolParams, vanDerPolSafeRanges.contains p →
      ∀ s, sqNorm2 s ≤ trapR → sqNorm2 (vanDerPolStep p s) ≤ trapR) :
    ∀ p : VanDerPolParams, vanDerPolSafeRanges.contains p → ∀ n : Nat,
      ∀ c ∈ coords2 (iter vanDerPolStep p (1 / 10, 1 / 10) n), c ^ 2 < lorenzF32MAX ^ 2 :=
  conditional_safe vanDerPolStep sqNorm2 coords2 (fun p => vanDerPolSafeRanges.contains p) (1 / 10, 1 / 10)
    trapR (by norm_num) (by norm_num) sqNorm2_ge (fun _ _ => by norm_num) hinv

def duffingStep (p : DuffingParams) (s : ℚ × ℚ) : ℚ × ℚ :=
  (s.2, (p.a - p.b) * s.2 - s.2 ^ 3)

theorem duffing_conditional_safe
    (hinv : ∀ p : DuffingParams, duffingSafeRanges.contains p →
      ∀ s, sqNorm2 s ≤ trapR → sqNorm2 (duffingStep p s) ≤ trapR) :
    ∀ p : DuffingParams, duffingSafeRanges.contains p → ∀ n : Nat,
      ∀ c ∈ coords2 (iter duffingStep p (1 / 10, 1 / 10) n), c ^ 2 < lorenzF32MAX ^ 2 :=
  conditional_safe duffingStep sqNorm2 coords2 (fun p => duffingSafeRanges.contains p) (1 / 10, 1 / 10)
    trapR (by norm_num) (by norm_num) sqNorm2_ge (fun _ _ => by norm_num) hinv

def henonStep (p : HenonParams) (s : ℚ × ℚ) : ℚ × ℚ :=
  (p.t * (1 - p.a * s.1 ^ 2 + s.2), p.t * p.b * s.1)

theorem henon_conditional_safe
    (hinv : ∀ p : HenonParams, henonSafeRanges.contains p →
      ∀ s, sqNorm2 s ≤ trapR → sqNorm2 (henonStep p s) ≤ trapR) :
    ∀ p : HenonParams, henonSafeRanges.contains p → ∀ n : Nat,
      ∀ c ∈ coords2 (iter henonStep p (0, 0) n), c ^ 2 < lorenzF32MAX ^ 2 :=
  conditional_safe henonStep sqNorm2 coords2 (fun p => henonSafeRanges.contains p) (0, 0)
    trapR (by norm_num) (by norm_num) sqNorm2_ge (fun _ _ => by norm_num) hinv

def gingerbreadmanStep (p : GingerbreadmanParams) (s : ℚ × ℚ) : ℚ × ℚ :=
  (s.1 + p.t * (1 - s.2 + |s.1|), s.2 + p.t * s.1)

theorem gingerbreadman_conditional_safe
    (hinv : ∀ p : GingerbreadmanParams, gingerbreadmanSafeRanges.contains p →
      ∀ s, sqNorm2 s ≤ trapR → sqNorm2 (gingerbreadmanStep p s) ≤ trapR) :
    ∀ p : GingerbreadmanParams, gingerbreadmanSafeRanges.contains p → ∀ n : Nat,
      ∀ c ∈ coords2 (iter gingerbreadmanStep p (0, 0) n), c ^ 2 < lorenzF32MAX ^ 2 :=
  conditional_safe gingerbreadmanStep sqNorm2 coords2 (fun p => gingerbreadmanSafeRanges.contains p) (0, 0)
    trapR (by norm_num) (by norm_num) sqNorm2_ge (fun _ _ => by norm_num) hinv

/-! ## 4D systems -/

def wangStep (p : WangParams) (s : ℚ × ℚ × ℚ × ℚ) : ℚ × ℚ × ℚ × ℚ :=
  (s.1 + p.t * p.a * (s.2.1 - s.1),
   s.2.1 + p.t * (p.b * s.1 + p.c * s.2.1 - s.1 * s.2.2.1 + s.2.2.2),
   s.2.2.1 + p.t * (s.2.1 * s.2.1 - p.h * s.2.2.1),
   -p.d * s.2.1)

theorem wang_conditional_safe
    (hinv : ∀ p : WangParams, wangSafeRanges.contains p →
      ∀ s, sqNorm4 s ≤ trapR → sqNorm4 (wangStep p s) ≤ trapR) :
    ∀ p : WangParams, wangSafeRanges.contains p → ∀ n : Nat,
      ∀ c ∈ coords4 (iter wangStep p (1 / 10, 1 / 10, 1 / 10, 0) n), c ^ 2 < lorenzF32MAX ^ 2 :=
  conditional_safe wangStep sqNorm4 coords4 (fun p => wangSafeRanges.contains p) (1 / 10, 1 / 10, 1 / 10, 0)
    trapR (by norm_num) (by norm_num) sqNorm4_ge (fun _ _ => by norm_num) hinv


/-! ## Excluded systems

Ikeda, Kaplan-Yorke and Yu-Wang use `cos`/`sin`/`exp`/`mod` in their maps, which are
not expressible over `ℚ`; their parameter validity and safe-range membership
certificates are in their own modules (`default_in_…SafeRanges`), and no
trapping certificate over `ℚ` is stated here. -/

end Kaos
