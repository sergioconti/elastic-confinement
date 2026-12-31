/-
Copyright (c) 2026 Sergio Conti, Francesco Maggi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sergio Conti, Francesco Maggi
-/
import Confinement.Isotropy.Corrugate

/-!
# The entries of the defect, and finitely many corrugations

[CM], proof of Lemma 5.3. The defect divided by a smooth version `bar ^ 2` of `β²` is a matrix with
scale invariant estimates. It is decomposed into squares, which are then removed one after the
other.
-/

open Set Metric Filter Topology
open scoped ContDiff

namespace Confinement

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)

local notation "ℝ³" => Fin 3 → ℝ

/-- The entries of the defect, with the vector field given by its components. -/
noncomputable def Sm (G : ℝ² → ℝ) (Z : Fin 2 → ℝ² → ℝ) (y : ℝ²) (i j : Fin 2) : ℝ :=
  (fderiv ℝ (Z j) y (e i) + fderiv ℝ (Z i) y (e j)) / 2 - fderiv ℝ G y (e i) * fderiv ℝ G y (e j)

lemma clm_expand (L : ℝ² →L[ℝ] ℝ) (d : ℝ²) : L d = d 0 * L (e 0) + d 1 * L (e 1) := by
  conv_lhs => rw [show d = d 0 • (e 0 : ℝ²) + d 1 • e 1 by ext j; fin_cases j <;> simp [e]]
  simp

lemma qs_eq_Qf (G : ℝ² → ℝ) (Z : Fin 2 → ℝ² → ℝ) (y d : ℝ²) :
    qs G Z y d = Qf ![Sm G Z y 0 0, Sm G Z y 0 1, Sm G Z y 1 1] d := by
  simp only [qs, Qf, Sm, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  rw [clm_expand (fderiv ℝ (Z 0) y) d, clm_expand (fderiv ℝ (Z 1) y) d,
    clm_expand (fderiv ℝ G y) d]
  ring

lemma skew {E : Fin 2 → ℝ² →L[ℝ] ℝ} (hE : ∀ d : ℝ², E 0 d * d 0 + E 1 d * d 1 = 0) (i j : Fin 2) :
    E j (e i) + E i (e j) = 0 := by
  have h0 := hE (e 0)
  have h1 := hE (e 1)
  have h2 := hE (e 0 + e 1)
  simp [e] at h0 h1 h2
  simp only [e]
  fin_cases i <;> fin_cases j <;> simp <;> linarith

variable {c₁ C₁ : ℝ} {G : Dat c₁ C₁ → ℝ² → ℝ} {Z : Dat c₁ C₁ → Fin 2 → ℝ² → ℝ}

/-- The defect does not depend on the gauge, so it has scale invariant estimates. -/
theorem Tame.sym_Sm (h : Tame G Z) (i j : Fin 2) : Sym Pnt.x Pnt.l (fun a : Pnt c₁ C₁ ↦ a.b ^ 2)
    fun a y ↦ Sm (G a.1.1) (Z a.1.1) y i j := by
  have hs := h.smooth_G
  have hs' := h.smooth_Z
  obtain ⟨p, r, E, s, hE, hG, hZ⟩ := h
  have hx := Pnt.l_pos (c₁ := c₁) (C₁ := C₁)
  have hb : ∀ a : Pnt c₁ C₁, 0 ≤ a.b := fun a ↦ a.b_pos.le
  have hb2 : ∀ a : Pnt c₁ C₁, 0 ≤ a.b ^ 2 := fun a ↦ sq_nonneg _
  have h1 : ∀ i j, Sym Pnt.x Pnt.l (fun a : Pnt c₁ C₁ ↦ a.b ^ 2) fun a y ↦
      fderiv ℝ (gV (p a) (p a (e j)) (E a j) (s a j) (G a.1.1) (Z a.1.1 j)) y (e i) := fun i j ↦
    ((hZ j).fderiv_apply (e i)).mono hx zero_le_one fun a ↦ by
      rw [one_mul, mul_div_cancel_right₀ _ a.l_pos.ne']
  have h2 := ((h1 i j).add (h1 j i)).const_smul hx (c := fun _ ↦ (1 / 2 : ℝ))
    (K := 1 / 2) (by norm_num) fun a ↦ by rw [abs_of_pos (by norm_num)]
  have h3 := ((Tame.sym_grad hs hG i).mul hx hb (Tame.sym_grad hs hG j)).const_smul hx
    (w' := fun a ↦ a.b ^ 2) (c := fun _ ↦ (-1 : ℝ)) (K := 1) zero_le_one
    fun a ↦ by simp [sq]
  refine (h2.add h3).congr fun a ↦ ?_
  filter_upwards [eventually_diff (hs a), eventually_diff (hs' a i), eventually_diff (hs' a j)]
    with y y1 y2 y3
  rw [fderiv_gV y1 y2, fderiv_gV y1 y3]
  simp only [Sm, add_apply, sub_apply, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul]
  linear_combination (1 / 2) * skew (hE a) i j

/-- A smooth function comparable to `β`. -/
noncomputable def bar (D : Dat c₁ C₁) : ℝ² → ℝ := smo D.l (1 / 4) D.R.β

lemma bar_off (D : Dat c₁ C₁) {y : ℝ²} (hy : y ∉ D.R.Ω) : bar D y = 0 := by
  have h : D.l y ≤ 0 := by simp [Dat.l, D.h.β_zero y hy]
  have hl : ∀ x y, |D.l x - D.l y| ≤ ‖x - y‖ := D.h.scale_lip
  unfold bar smo
  refine Finset.sum_eq_zero fun c _ ↦ ?_
  rw [glueC_off hl _ h, mul_zero]

lemma locInt_β (D : Dat c₁ C₁) : MeasureTheory.LocallyIntegrable D.R.β := by
  have h : LipschitzWith D.R.A.toNNReal D.R.β := LipschitzWith.of_dist_le_mul fun x y ↦ by
    rw [Real.dist_eq, dist_eq_norm, Real.coe_toNNReal _ D.h.A_pos.le]
    exact D.h.β_lip x y
  exact locInt_of_lip h

lemma bar_mem (a : Pnt c₁ C₁) : 3 / 4 * a.b ≤ bar a.1.1 a.x ∧ bar a.1.1 a.x ≤ 5 / 4 * a.b := by
  have hl : ∀ x y, |a.1.1.l x - a.1.1.l y| ≤ ‖x - y‖ := a.1.1.h.scale_lip
  constructor
  · refine le_smo hl (by norm_num) (locInt_β _) a.l_pos (.of_forall fun y hy ↦ ?_)
    have := (abs_le.1 (a.1.1.h.near hy)).1
    linarith
  · refine smo_le hl (by norm_num) (locInt_β _) a.l_pos (.of_forall fun y hy ↦ ?_)
    have := (abs_le.1 (a.1.1.h.near hy)).2
    linarith

lemma sym_bar : Sym Pnt.x Pnt.l (fun a : Pnt c₁ C₁ ↦ a.b) fun a ↦ bar a.1.1 := by
  have h := sym_smo (x := Pnt.x) (l := fun a : Pnt c₁ C₁ ↦ a.1.1.l) (θ := 1 / 4)
    (fun a ↦ a.1.1.h.scale_lip) Pnt.l_pos (by norm_num) (w := fun a ↦ 5 / 4 * a.b)
    (g := fun a ↦ a.1.1.R.β) (fun a ↦ locInt_β _) fun a y hy ↦ by
      have h1 := abs_le.1 (a.1.1.h.near hy)
      have h2 := a.b_pos
      rw [abs_le]
      constructor <;> linarith [h1.1, h1.2]
  exact h.mono Pnt.l_pos (by norm_num) fun a ↦ le_rfl

/-- The normalized defect, minus `ι Id`. -/
noncomputable def Nm (G : Dat c₁ C₁ → ℝ² → ℝ) (Z : Dat c₁ C₁ → Fin 2 → ℝ² → ℝ) (ι : ℝ)
    (D : Dat c₁ C₁) (y : ℝ²) : ℝ³ :=
  ![Sm (G D) (Z D) y 0 0 / bar D y ^ 2 - ι, Sm (G D) (Z D) y 0 1 / bar D y ^ 2,
    Sm (G D) (Z D) y 1 1 / bar D y ^ 2 - ι]

lemma Qf_Nm (ι : ℝ) (D : Dat c₁ C₁) (y d : ℝ²) (h : bar D y ≠ 0) :
    bar D y ^ 2 * Qf (Nm G Z ι D y) d = qs (G D) (Z D) y d - ι * bar D y ^ 2 * ‖d‖ ^ 2 := by
  rw [qs_eq_Qf, normSq]
  simp only [Qf, Nm, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  field_simp
  ring

theorem Tame.sym_Nm (h : Tame G Z) (ι : ℝ) :
    Sym Pnt.x Pnt.l (fun _ : Pnt c₁ C₁ ↦ 1) fun a ↦ Nm G Z ι a.1.1 := by
  have hx := Pnt.l_pos (c₁ := c₁) (C₁ := C₁)
  have h1 : ∀ _ : Pnt c₁ C₁, (0 : ℝ) ≤ 1 := fun _ ↦ zero_le_one
  have hb2 : ∀ a : Pnt c₁ C₁, 0 ≤ a.b ^ 2 := fun a ↦ sq_nonneg _
  have u1 : Sym Pnt.x Pnt.l (fun _ : Pnt c₁ C₁ ↦ 1) fun a y ↦ (a.b)⁻¹ • bar a.1.1 y :=
    sym_bar.const_smul hx zero_le_one fun a ↦ by
      rw [abs_of_pos (inv_pos.2 a.b_pos), inv_mul_cancel₀ a.b_pos.ne', one_mul]
  have u2 : ContDiffOn ℝ ∞ (fun t : ℝ ↦ (t ^ 2)⁻¹) (Ioi 0) := fun t ht ↦
    ((contDiffAt_id.pow 2).inv (pow_ne_zero 2 (ne_of_gt ht))).contDiffWithinAt
  have u3 := u1.comp isOpen_Ioi u2 (isCompact_Icc (a := 3 / 4) (b := 5 / 4))
    (fun t ht ↦ (show (0 : ℝ) < 3 / 4 by norm_num).trans_le ht.1) hx fun a ↦ by
      have h2 := bar_mem a
      have h3 := a.b_pos
      rw [smul_eq_mul, inv_mul_eq_div]
      exact ⟨(le_div_iff₀ h3).2 h2.1, (div_le_iff₀ h3).2 h2.2⟩
  have u4 : ∀ i j, Sym Pnt.x Pnt.l (fun _ : Pnt c₁ C₁ ↦ 1) fun a y ↦
      Sm (G a.1.1) (Z a.1.1) y i j / bar a.1.1 y ^ 2 := fun i j ↦ by
    have u5 := (h.sym_Sm i j).const_smul hx (c := fun a ↦ (a.b ^ 2)⁻¹) zero_le_one
      fun a ↦ by
        have := pow_pos a.b_pos 2
        rw [abs_of_pos (inv_pos.2 this), inv_mul_cancel₀ this.ne', one_mul]
    have u6 := u5.mul hx h1 u3
    simp only [mul_one] at u6
    refine u6.congr fun a ↦ .of_forall fun y ↦ ?_
    have := a.b_pos.ne'
    simp only [smul_eq_mul]
    rw [mul_pow, mul_inv, inv_pow, inv_inv]
    field_simp
  have u7 : Sym Pnt.x Pnt.l (fun _ : Pnt c₁ C₁ ↦ 1) fun _ _ ↦ -ι :=
    Sym.const hx h1 (abs_nonneg ι) fun _ ↦ by simp
  let L := fun k : Fin 3 ↦ ContinuousLinearMap.toSpanSingleton ℝ (Pi.single k 1 : ℝ³)
  have u8 := ((((u4 0 0).add u7).clm (L 0)).add ((u4 0 1).clm (L 1))).add
    (((u4 1 1).add u7).clm (L 2))
  refine u8.congr fun a ↦ .of_forall fun y ↦ ?_
  ext k
  fin_cases k <;> simp [L, Nm, sub_eq_add_neg]

/-- **Finitely many corrugations.** The constant in the bounds for the change of the pair does not
depend on the error `ε`. -/
theorem exists_passes {κ : Type*} (s : Finset κ) (c : κ → Col) (v : κ → ℝ²)
    {b : κ → Dat c₁ C₁ → ℝ² → ℝ} (hT : Tame G Z)
    (hb : ∀ k, Sym Pnt.x Pnt.l (fun a : Pnt c₁ C₁ ↦ a.b) fun a ↦ b k a.1.1) :
    ∃ C, 0 ≤ C ∧ ∀ ε, 0 < ε → ε ≤ 1 →
      ∃ (G' : Dat c₁ C₁ → ℝ² → ℝ) (Z' : Dat c₁ C₁ → Fin 2 → ℝ² → ℝ), Tame G' Z' ∧
      ∀ a : Pnt c₁ C₁,
        (∀ d, |qs (G' a.1.1) (Z' a.1.1) a.x d - (qs (G a.1.1) (Z a.1.1) a.x d -
          ∑ k ∈ s, (part a.1.1.l (c k) a.x * b k a.1.1 a.x * dot (v k) d) ^ 2)| ≤
            ε * a.b ^ 2 * ‖d‖ ^ 2) ∧
        |G' a.1.1 a.x - G a.1.1 a.x| ≤ C * (a.b * a.l) ∧
        ‖fderiv ℝ (G' a.1.1) a.x - fderiv ℝ (G a.1.1) a.x‖ ≤ C * a.b ∧
        ∀ j, |Z' a.1.1 j a.x - Z a.1.1 j a.x| ≤
            C * (a.b * (a.b + ‖fderiv ℝ (G a.1.1) a.x‖)) * a.l ∧
          ‖fderiv ℝ (Z' a.1.1 j) a.x - fderiv ℝ (Z a.1.1 j) a.x‖ ≤
            C * (a.b * (a.b + ‖fderiv ℝ (G a.1.1) a.x‖)) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    refine ⟨0, le_rfl, fun ε hε _ ↦ ⟨G, Z, hT, fun a ↦ ⟨fun d ↦ ?_, by simp, by simp,
      fun j ↦ by simp⟩⟩⟩
    simp only [Finset.sum_empty, sub_zero, sub_self, abs_zero]
    positivity
  | insert k s hk ih =>
    obtain ⟨C, hC, h⟩ := ih
    obtain ⟨P, hP, hbP⟩ := (hb k).le_zero
    set W := P * ‖v k‖ with hW
    have hW0 : 0 ≤ W := by positivity
    refine ⟨C + (2 * W + 1) + (4 * W + 1 + W ^ 2 + 1) * (1 + C), by positivity,
      fun ε hε hε1 ↦ ?_⟩
    obtain ⟨G', Z', hT', h'⟩ := h (ε / 2) (by positivity) (by linarith)
    obtain ⟨G'', Z'', hT'', h''⟩ := exists_corrugate hT' (c k) (v k) (hb k) (half_pos hε)
    refine ⟨G'', Z'', hT'', fun a ↦ ?_⟩
    obtain ⟨p1, p2, p3, p4⟩ := h' a
    obtain ⟨q1, q2, q3, q4⟩ := h'' a
    have hba := a.b_pos
    have hla := a.l_pos
    set t := ‖fderiv ℝ (G a.1.1) a.x‖ with ht
    have ht0 : 0 ≤ t := norm_nonneg _
    set t' := ‖fderiv ℝ (G' a.1.1) a.x‖ with ht'
    have ht0' : 0 ≤ t' := norm_nonneg _
    have htt : a.b + t' ≤ (1 + C) * (a.b + t) := by
      have h1 : t' ≤ C * a.b + t := by
        have := norm_le_norm_add_norm_sub' (fderiv ℝ (G' a.1.1) a.x) (fderiv ℝ (G a.1.1) a.x)
        linarith
      nlinarith [mul_nonneg hC ht0]
    have hbk : |b k a.1.1 a.x| * ‖v k‖ ≤ W * a.b := by
      calc _ ≤ P * a.b * ‖v k‖ := by gcongr; exact hbP a
        _ = _ := by rw [hW]; ring
    have hX : 0 ≤ a.b * (a.b + t) := by positivity
    have hXC : 0 ≤ C * (a.b * (a.b + t)) := by positivity
    have hWX : 0 ≤ W * (a.b * (a.b + t)) := by positivity
    refine ⟨fun d ↦ ?_, ?_, ?_, fun j ↦ ⟨?_, ?_⟩⟩
    · rw [Finset.sum_insert hk]
      have h1 := abs_le.1 (p1 d)
      have h2 := abs_le.1 (q1 d)
      rw [abs_le]
      constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]
    · refine (abs_sub_le _ (G' a.1.1 a.x) _).trans ((add_le_add q2 p2).trans ?_)
      rw [← add_mul]
      have : 0 ≤ (4 * W + 1 + W ^ 2 + 1) * (1 + C) := by positivity
      exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    · refine (norm_sub_le_norm_sub_add_norm_sub _ (fderiv ℝ (G' a.1.1) a.x) _).trans
        ((add_le_add q3 p3).trans ?_)
      have h1 : 0 ≤ (4 * W + 1 + W ^ 2 + 1) * (1 + C) * a.b := by positivity
      nlinarith
    · refine (abs_sub_le _ (Z' a.1.1 j a.x) _).trans ((add_le_add (q4 j).1 (p4 j).1).trans ?_)
      have h1 : ε / 2 * (a.b * (a.b + t') * a.l) ≤ 1 * (a.b * ((1 + C) * (a.b + t)) * a.l) := by
        have : ε / 2 ≤ 1 := by linarith
        gcongr
      refine (add_le_add h1 le_rfl).trans ?_
      rw [show 1 * (a.b * ((1 + C) * (a.b + t)) * a.l) + C * (a.b * (a.b + t)) * a.l =
        ((1 + C) + C) * (a.b * (a.b + t)) * a.l by ring]
      refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ?_ hX) hla.le
      nlinarith [mul_nonneg hW0 hC, mul_nonneg (sq_nonneg W) hC, sq_nonneg W]
    · refine (norm_sub_le_norm_sub_add_norm_sub _ (fderiv ℝ (Z' a.1.1 j) a.x) _).trans
        ((add_le_add (q4 j).2 (p4 j).2).trans ?_)
      have h1 : (4 * |b k a.1.1 a.x| * ‖v k‖ + ε / 2 * a.b) * t' ≤
          (4 * W + 1) * (a.b * t') := by
        rw [show (4 * W + 1) * (a.b * t') = (4 * (W * a.b) + 1 * a.b) * t' by ring,
          mul_assoc 4]
        gcongr
        linarith
      have h2 : |b k a.1.1 a.x| ^ 2 * ‖v k‖ ^ 2 + ε / 2 * a.b ^ 2 ≤ (W ^ 2 + 1) * (a.b * a.b) := by
        rw [← mul_pow, show (W ^ 2 + 1) * (a.b * a.b) = (W * a.b) ^ 2 + 1 * a.b ^ 2 by ring]
        gcongr
        linarith
      have h3 : (4 * W + 1) * (a.b * t') + (W ^ 2 + 1) * (a.b * a.b) ≤
          (4 * W + 1 + W ^ 2 + 1) * (a.b * (a.b + t')) := by
        have e1 : 0 ≤ (W ^ 2 + 1) * (a.b * t') := by positivity
        have e2 : 0 ≤ (4 * W + 1) * (a.b * a.b) := by positivity
        linarith
      have h4 : (4 * W + 1 + W ^ 2 + 1) * (a.b * (a.b + t')) ≤
          (4 * W + 1 + W ^ 2 + 1) * (a.b * ((1 + C) * (a.b + t))) := by gcongr
      have h5 : 0 ≤ (2 * W + 1) * (a.b * (a.b + t)) := by positivity
      linarith

end Confinement
