/-!
# Invariant-box prover (TSUCS2)

Interval arithmetic over `ℚ` with soundness lemmas, a generic theorem
"enclosure ⊆ box ⇒ trajectories never leave the box", and two machine-checked
certificates for TSUCS2 (standard `c*x` variant, simultaneous Euler map):

1. a *negative* box certificate (`decide`): the image enclosure of the box
   [-400,400]³ at the Kaos defaults is NOT contained in the box — interval
   enclosures are expansive, so naive boxes cannot certify the chaotic regime;
2. a *positive* finite-horizon certificate (`native_decide`): the default
   parameters keep the trajectory below the float32 overflow threshold for the
   first 300 Euler steps from (1,1,1). Unlike the `decide` proofs, `native_decide`
   is compiler-trusted evaluation and is not verified by the Lean kernel.
-/

import KaosLean.TSUCS2
import Mathlib

namespace Kaos

/-- Closed interval over `ℚ`. -/
structure Ivl where
  lo : ℚ
  hi : ℚ
  deriving Repr

def Ivl.mem (I : Ivl) (x : ℚ) : Prop := I.lo ≤ x ∧ x ≤ I.hi

instance Ivl.instDecidableMem (I : Ivl) (x : ℚ) : Decidable (I.mem x) := by
  unfold Ivl.mem; infer_instance

def Ivl.add (a b : Ivl) : Ivl := ⟨a.lo + b.lo, a.hi + b.hi⟩
def Ivl.sub (a b : Ivl) : Ivl := ⟨a.lo - b.hi, a.hi - b.lo⟩
def Ivl.mul (a b : Ivl) : Ivl :=
  ⟨min (min (a.lo * b.lo) (a.lo * b.hi)) (min (a.hi * b.lo) (a.hi * b.hi)),
   max (max (a.lo * b.lo) (a.lo * b.hi)) (max (a.hi * b.lo) (a.hi * b.hi))⟩

theorem mem_add {a b : Ivl} {x y : ℚ} (hx : x ∈ a) (hy : y ∈ b) : x + y ∈ a.add b := by
  unfold Ivl.mem Ivl.add
  exact ⟨add_le_add hx.1 hy.1, add_le_add hx.2 hy.2⟩

theorem mem_sub {a b : Ivl} {x y : ℚ} (hx : x ∈ a) (hy : y ∈ b) : x - y ∈ a.sub b := by
  unfold Ivl.mem Ivl.sub
  exact ⟨sub_le_sub hx.1 hy.2, sub_le_sub hx.2 hy.1⟩

theorem mem_mul {a b : Ivl} {x y : ℚ} (hx : x ∈ a) (hy : y ∈ b) : x * y ∈ a.mul b := by
  unfold Ivl.mem Ivl.mul
  obtain ⟨hx1, hx2⟩ := hx
  obtain ⟨hy1, hy2⟩ := hy
  have hle : x * y ≤ max (max (a.lo * b.lo) (a.lo * b.hi)) (max (a.hi * b.lo) (a.hi * b.hi)) := by
    rcases le_total 0 x with hx0 | hx0
    · rcases le_total 0 y with hy0 | hy0
      · -- x ≥ 0, y ≥ 0: x*y ≤ a.hi*b.hi
        exact le_trans (mul_le_mul hx2 hy2 hy0 (le_trans hx0 hx2))
          (le_trans (le_max_right _ _) (le_max_right _ _))
      · -- x ≥ 0, y ≤ 0
        rcases le_total 0 a.lo with hal | hal
        · -- a.lo ≥ 0: x*y ≤ a.lo*b.hi
          exact le_trans (le_trans (mul_le_mul_of_nonpos_right hx1 (by linarith))
              (mul_le_mul_of_nonneg_left hy2 hal))
            (le_trans (le_max_right _ _) (le_max_left _ _))
        · -- a.lo < 0: x*y ≤ 0 ≤ a.lo*b.lo
          have h0 : x * y ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hx0 (by linarith)
          have hp1 : 0 ≤ a.lo * b.lo := mul_nonneg_of_nonpos_of_nonpos (by linarith) (by linarith)
          exact le_trans h0 (le_trans hp1 (le_trans (le_max_left _ _) (le_max_left _ _)))
    · rcases le_total 0 y with hy0 | hy0
      · -- x ≤ 0, y ≥ 0
        rcases le_total a.hi 0 with hah | hah
        · -- a.hi ≤ 0: x*y ≤ a.hi*b.lo
          exact le_trans (le_trans (mul_le_mul_of_nonneg_right hx2 hy0)
              (mul_le_mul_of_nonpos_left hy1 hah))
            (le_trans (le_max_left _ _) (le_max_right _ _))
        · -- a.hi > 0: x*y ≤ 0 ≤ a.hi*b.hi
          have h0 : x * y ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (by linarith) hy0
          have hp4 : 0 ≤ a.hi * b.hi := mul_nonneg hah (le_trans hy0 hy2)
          exact le_trans h0 (le_trans hp4 (le_trans (le_max_right _ _) (le_max_right _ _)))
      · -- x ≤ 0, y ≤ 0: x*y ≤ a.lo*b.lo
        exact le_trans (le_trans (mul_le_mul_of_nonpos_right hx1 (by linarith))
            (mul_le_mul_of_nonpos_left hy1 (by linarith)))
          (le_trans (le_max_left _ _) (le_max_left _ _))
  have hge : min (min (a.lo * b.lo) (a.lo * b.hi)) (min (a.hi * b.lo) (a.hi * b.hi)) ≤ x * y := by
    rcases le_total 0 x with hx0 | hx0
    · rcases le_total 0 y with hy0 | hy0
      · -- x ≥ 0, y ≥ 0: a.lo*b.lo ≤ x*y if a.lo,b.lo ≥ 0, else p1 ≤ 0 ≤ x*y
        rcases le_total 0 a.lo with hal | hal
        · rcases le_total 0 b.lo with hbl | hbl
          · exact le_trans (min_le_left _ _) (le_trans (min_le_left _ _)
              (mul_le_mul hx1 hy1 hbl hx0))
          · have hp1 : a.lo * b.lo ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hal (by linarith)
            have h0 : 0 ≤ x * y := mul_nonneg hx0 hy0
            exact le_trans (min_le_left _ _) (le_trans (min_le_left _ _) (le_trans hp1 h0))
        · have hp1 : a.lo * b.lo ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith)
          have h0 : 0 ≤ x * y := mul_nonneg hx0 hy0
          exact le_trans (min_le_left _ _) (le_trans (min_le_left _ _) (le_trans hp1 h0))
      · -- x ≥ 0, y ≤ 0: a.hi*b.lo ≤ x*y
        exact le_trans (min_le_right _ _) (le_trans (min_le_left _ _)
          (le_trans (mul_le_mul_of_nonpos_right hx2 (by linarith))
            (mul_le_mul_of_nonneg_left hy1 (le_trans hx0 hx2))))
    · rcases le_total 0 y with hy0 | hy0
      · -- x ≤ 0, y ≥ 0: a.lo*b.hi ≤ x*y
        exact le_trans (min_le_left _ _) (le_trans (min_le_right _ _)
          (le_trans (mul_le_mul_of_nonneg_right hx1 hy0)
            (mul_le_mul_of_nonpos_left hy2 (by linarith))))
      · -- x ≤ 0, y ≤ 0: a.hi*b.hi ≤ x*y
        rcases le_total a.hi 0 with hah | hah
        · exact le_trans (min_le_right _ _) (le_trans (min_le_right _ _)
            (le_trans (mul_le_mul_of_nonpos_right hx2 (by linarith))
              (mul_le_mul_of_nonpos_left hy2 hah)))
        · have hp4 : a.hi * b.hi ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hah (by linarith)
          have h0 : 0 ≤ x * y := mul_nonneg_of_nonpos_of_nonpos (by linarith) (by linarith)
          exact le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (le_trans hp4 h0))
  exact ⟨hge, hle⟩

/-! ## TSUCS2 (standard variant), simultaneous Euler map -/

def stepQ (p : TSUCS2Params) (s : ℚ × ℚ × ℚ) : ℚ × ℚ × ℚ :=
  (s.1 + p.t * (p.a * (s.2.1 - s.1) + p.b * s.1 * s.2.2),
   s.2.1 + p.t * (p.c * s.1 - s.1 * s.2.2 + p.d * s.2.1),
   s.2.2 + p.t * (p.e * s.2.2 + s.1 * s.2.1 - p.f * s.1 * s.1))

def tsucs2Enc (p : TSUCS2Params) (B : Ivl × Ivl × Ivl) : Ivl × Ivl × Ivl :=
  let Bx := B.1; let By := B.2.1; let Bz := B.2.2
  let a : Ivl := ⟨p.a, p.a⟩; let b : Ivl := ⟨p.b, p.b⟩; let c : Ivl := ⟨p.c, p.c⟩
  let d : Ivl := ⟨p.d, p.d⟩; let e : Ivl := ⟨p.e, p.e⟩; let f : Ivl := ⟨p.f, p.f⟩
  let t : Ivl := ⟨p.t, p.t⟩
  (Bx.add (t.mul ((a.mul (By.sub Bx)).add (b.mul (Bx.mul Bz)))),
   By.add (t.mul (((c.mul Bx).sub (Bx.mul Bz)).add (d.mul By))),
   Bz.add (t.mul (((e.mul Bz).add (Bx.mul By)).add ((⟨0, 0⟩ : Ivl).sub (f.mul (Bx.mul Bx))))))

def Ivl3.mem (B : Ivl × Ivl × Ivl) (s : ℚ × ℚ × ℚ) : Prop :=
  s.1 ∈ B.1 ∧ s.2.1 ∈ B.2.1 ∧ s.2.2 ∈ B.2.2

def Ivl3.subset (E B : Ivl × Ivl × Ivl) : Prop :=
  B.1.lo ≤ E.1.lo ∧ E.1.hi ≤ B.1.hi ∧
  B.2.1.lo ≤ E.2.1.lo ∧ E.2.1.hi ≤ B.2.1.hi ∧
  B.2.2.lo ≤ E.2.2.lo ∧ E.2.2.hi ≤ B.2.2.hi

instance Ivl3.instDecidableSubset (E B : Ivl × Ivl × Ivl) : Decidable (Ivl3.subset E B) := by
  unfold Ivl3.subset; infer_instance

theorem stepQ_mem {p : TSUCS2Params} {B : Ivl × Ivl × Ivl} {s : ℚ × ℚ × ℚ}
    (hs : s ∈ B) : stepQ p s ∈ tsucs2Enc p B := by
  obtain ⟨hx, hy, hz⟩ := hs
  unfold stepQ tsucs2Enc Ivl3.mem
  have hx' : s.1 + p.t * (p.a * (s.2.1 - s.1) + p.b * s.1 * s.2.2) ∈
      B.1.add (⟨p.t, p.t⟩).mul ((⟨p.a, p.a⟩).mul (B.2.1.sub B.1)).add ((⟨p.b, p.b⟩).mul (B.1.mul B.2.2)) := by
    apply mem_add hx
    apply mem_mul (⟨le_refl _, le_refl _⟩ : (⟨p.t, p.t⟩ : Ivl).mem p.t)
    apply mem_add
    · apply mem_mul (⟨le_refl _, le_refl _⟩ : (⟨p.a, p.a⟩ : Ivl).mem p.a)
      exact mem_sub hy hx
    · apply mem_mul (⟨le_refl _, le_refl _⟩ : (⟨p.b, p.b⟩ : Ivl).mem p.b)
      exact mem_mul hx hz
  have hy' : s.2.1 + p.t * (p.c * s.1 - s.1 * s.2.2 + p.d * s.2.1) ∈
      B.2.1.add (⟨p.t, p.t⟩).mul (((⟨p.c, p.c⟩).mul B.1).sub (B.1.mul B.2.2)).add ((⟨p.d, p.d⟩).mul B.2.1) := by
    apply mem_add hy
    apply mem_mul (⟨le_refl _, le_refl _⟩ : (⟨p.t, p.t⟩ : Ivl).mem p.t)
    apply mem_add
    · apply mem_sub
      · exact mem_mul (⟨le_refl _, le_refl _⟩ : (⟨p.c, p.c⟩ : Ivl).mem p.c) hx
      · exact mem_mul hx hz
    · exact mem_mul (⟨le_refl _, le_refl _⟩ : (⟨p.d, p.d⟩ : Ivl).mem p.d) hy
  have hz' : s.2.2 + p.t * (p.e * s.2.2 + s.1 * s.2.1 - p.f * s.1 * s.1) ∈
      B.2.2.add (⟨p.t, p.t⟩).mul (((⟨p.e, p.e⟩).mul B.2.2).add (B.1.mul B.2.1)).add ((⟨0, 0⟩ : Ivl).sub ((⟨p.f, p.f⟩).mul (B.1.mul B.1))) := by
    apply mem_add hz
    apply mem_mul (⟨le_refl _, le_refl _⟩ : (⟨p.t, p.t⟩ : Ivl).mem p.t)
    apply mem_add
    · apply mem_add
      · exact mem_mul (⟨le_refl _, le_refl _⟩ : (⟨p.e, p.e⟩ : Ivl).mem p.e) hz
      · exact mem_mul hx hy
    · apply mem_sub (⟨le_refl _, le_refl _⟩ : (⟨0, 0⟩ : Ivl).mem 0)
      exact mem_mul (⟨le_refl _, le_refl _⟩ : (⟨p.f, p.f⟩ : Ivl).mem p.f) (mem_mul hx hx)
  exact ⟨hx', hy', hz'⟩

def iterQ (p : TSUCS2Params) : ℚ × ℚ × ℚ → Nat → ℚ × ℚ × ℚ
  | s, 0 => s
  | s, n + 1 => stepQ p (iterQ p s n)

/-- Generic invariant-box theorem: if the one-step enclosure is contained in the
box, every trajectory starting in the box stays in the box forever (hence never
reaches float32 overflow). -/
theorem invariant_of_subset {p : TSUCS2Params} {B : Ivl × Ivl × Ivl}
    (hsub : Ivl3.subset (tsucs2Enc p B) B) :
    ∀ n : Nat, ∀ s : ℚ × ℚ × ℚ, s ∈ B → iterQ p s n ∈ B := by
  intro n
  induction n with
  | zero => intro s hs; exact hs
  | succ n ih =>
    intro s hs
    have h1 : stepQ p (iterQ p s n) ∈ tsucs2Enc p B := stepQ_mem (ih s hs)
    unfold Ivl3.mem at h1 ⊢
    unfold Ivl3.subset at hsub
    exact ⟨le_trans hsub.1 h1.1, le_trans h1.2 hsub.2.1,
           le_trans hsub.2.2.1 h1.2.1, le_trans h1.2.2.1 hsub.2.2.2.1,
           le_trans hsub.2.2.2.2.1 h1.2.2.2.1, le_trans h1.2.2.2.2 hsub.2.2.2.2.2⟩

/-! ## Certificates for TSUCS2 at the Kaos defaults -/

def box400 : Ivl × Ivl × Ivl := (⟨-400, 400⟩, ⟨-400, 400⟩, ⟨-400, 400⟩)

/-- Negative box certificate: the image enclosure of [-400,400]³ is NOT contained
in the box (the enclosure is expansive) — proved by `decide`. -/
theorem box400_not_invariant :
    ¬ Ivl3.subset (tsucs2Enc TSUCS2Params.default box400) box400 := by
  decide

/-- Positive finite-horizon certificate: the default parameters keep the
simultaneous Euler trajectory from (1,1,1) below the float32 overflow threshold
(3.4e38) for the first 300 steps — proved by `native_decide`, which is
compiler-trusted (not kernel-checked, unlike the `decide` certificates). -/
def F32MAXQ : ℚ := 34 * 10 ^ 37

def boundedAux (p : TSUCS2Params) (s : ℚ × ℚ × ℚ) : Nat → Bool
  | 0 => true
  | n + 1 =>
    let s' := stepQ p s
    if -F32MAXQ ≤ s'.1 ∧ s'.1 ≤ F32MAXQ ∧
       -F32MAXQ ≤ s'.2.1 ∧ s'.2.1 ≤ F32MAXQ ∧
       -F32MAXQ ≤ s'.2.2 ∧ s'.2.2 ≤ F32MAXQ then
      boundedAux p s' n
    else
      false

theorem tsucs2_default_bounded_300 :
    boundedAux TSUCS2Params.default (1, 1, 1) 300 = true := by
  native_decide

end Kaos
