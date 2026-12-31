/-
Copyright (c) 2026 Sergio Conti, Francesco Maggi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sergio Conti, Francesco Maggi
-/
import Confinement.Isotropy.Passes

/-!
# Restoring isotropy

[CM], Lemma 5.3: a pair with a defect between two multiples of `β² Id` can be changed to an
admissible pair. Only the constant `Cδ`, which bounds the second derivatives, depends on `δ`.
-/

open Set Metric Filter Topology
open scoped ContDiff NNReal

namespace Confinement

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)

/-- A function which vanishes outside of `Ω` and is small close to the boundary is Lipschitz if it
is Lipschitz on the segments contained in `Ω`. -/
lemma lip_ext {E : Type*} [NormedAddCommGroup E] {Ω : Set ℝ²} {l : ℝ² → ℝ}
    (hl : ∀ x y, |l x - l y| ≤ ‖x - y‖) (hl0 : ∀ x ∉ Ω, l x = 0) {u : ℝ² → E} {K : ℝ}
    (hK : 0 ≤ K) (hu0 : ∀ x ∉ Ω, u x = 0) (hu : ∀ x ∈ Ω, ‖u x‖ ≤ K * l x)
    (hseg : ∀ x y, segment ℝ x y ⊆ Ω → ‖u x - u y‖ ≤ K * ‖x - y‖) : LipschitzWith K.toNNReal u := by
  refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
  rw [Real.coe_toNNReal _ hK, dist_eq_norm, dist_eq_norm]
  by_cases h : segment ℝ x y ⊆ Ω
  · exact hseg x y h
  · obtain ⟨z, hz, hzΩ⟩ := not_subset.1 h
    have h1 : ∀ w, ‖u w‖ ≤ K * ‖w - z‖ := fun w ↦ by
      by_cases hw : w ∈ Ω
      · refine (hu w hw).trans ?_
        gcongr
        have h2 := hl w z
        rw [hl0 z hzΩ, sub_zero] at h2
        exact (le_abs_self _).trans h2
      · rw [hu0 w hw, norm_zero]; positivity
    have h2 := dist_add_dist_of_mem_segment hz
    rw [dist_eq_norm, dist_eq_norm, dist_eq_norm] at h2
    calc _ ≤ ‖u x‖ + ‖u y‖ := norm_sub_le _ _
      _ ≤ K * ‖x - z‖ + K * ‖y - z‖ := add_le_add (h1 x) (h1 y)
      _ = K * ‖x - y‖ := by rw [← mul_add, norm_sub_rev y z, h2]

/-- The mean value theorem on a segment contained in an open set. -/
lemma seg_le {f : ℝ² → ℝ} {Ω : Set ℝ²} {K : ℝ} (hd : ∀ x ∈ Ω, DifferentiableAt ℝ f x)
    (hK : ∀ x ∈ Ω, ‖fderiv ℝ f x‖ ≤ K) {x y : ℝ²} (h : segment ℝ x y ⊆ Ω) :
    |f x - f y| ≤ K * ‖x - y‖ :=
  (convex_segment x y).norm_image_sub_le_of_norm_hasFDerivWithin_le
    (fun z hz ↦ (hd z (h hz)).hasFDerivAt.hasFDerivWithinAt) (fun z hz ↦ hK z (h hz))
    (right_mem_segment ℝ x y) (left_mem_segment ℝ x y)

lemma clm_norm_le (L : ℝ² →L[ℝ] ℝ) : ‖L‖ ≤ |L (e 0)| + |L (e 1)| := by
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun d ↦ ?_
  rw [clm_expand L d, Real.norm_eq_abs, add_mul]
  have hdj : ∀ j, |d j| ≤ ‖d‖ := fun j ↦ by simpa using PiLp.norm_apply_le d j
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, abs_mul, mul_comm |d 0|, mul_comm |d 1|]
  gcongr
  exacts [hdj 0, hdj 1]

lemma vec_norm_le (w : ℝ²) : ‖w‖ ≤ |w 0| + |w 1| := by
  refine abs_le_of_sq_le_sq' ?_ (by positivity) |>.2
  rw [normSq]
  nlinarith [abs_nonneg (w 0), abs_nonneg (w 1), sq_abs (w 0), sq_abs (w 1),
    mul_nonneg (abs_nonneg (w 0)) (abs_nonneg (w 1))]

/-- The entries of a small quadratic form. -/
lemma frob_le {S : Fin 2 → Fin 2 → ℝ} {κ : ℝ} (hκ : 0 ≤ κ) (hS : S 1 0 = S 0 1)
    (h : ∀ d : ℝ², |Qf ![S 0 0, S 0 1, S 1 1] d| ≤ κ * ‖d‖ ^ 2) : frob S ≤ 4 * κ := by
  have h0 := abs_le.1 (h !₂[1, 0])
  have h1 := abs_le.1 (h !₂[0, 1])
  have h2 := abs_le.1 (h !₂[1, 1])
  rw [normSq] at h0 h1 h2
  simp only [Fin.isValue, Matrix.cons_val_zero, one_pow, Matrix.cons_val_one,
    Matrix.cons_val_fin_one, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero,
    mul_one, Qf, mul_zero, Matrix.cons_val, zero_add] at h0 h1 h2
  have a0 : S 0 0 ^ 2 ≤ κ ^ 2 := sq_le_sq' (by linarith) (by linarith)
  have a1 : S 1 1 ^ 2 ≤ κ ^ 2 := sq_le_sq' (by linarith) (by linarith)
  have a2 : S 0 1 ^ 2 ≤ (2 * κ) ^ 2 := sq_le_sq' (by linarith) (by linarith)
  rw [frob, Real.sqrt_le_left (by positivity)]
  simp only [Fin.sum_univ_two, hS]
  nlinarith [sq_nonneg κ]

/-- The result of Lemma 5.3 for the families, inside of the sets. -/
theorem exists_iso_family {c₁ C₁ : ℝ} (hc : 0 < c₁) (hC : 0 ≤ C₁) :
    ∃ C ι : ℝ, 1 ≤ C ∧ 0 < ι ∧ ∀ ε, 0 < ε → ε ≤ 1 →
      ∃ (G : Dat c₁ C₁ → ℝ² → ℝ) (Z : Dat c₁ C₁ → Fin 2 → ℝ² → ℝ), Tame G Z ∧
      ∀ a : Pnt c₁ C₁,
        (∀ d, |qs (G a.1.1) (Z a.1.1) a.x d - ι * bar a.1.1 a.x ^ 2 * ‖d‖ ^ 2| ≤
          ε * a.b ^ 2 * ‖d‖ ^ 2) ∧
        |G a.1.1 a.x - a.1.1.F a.x| ≤ C * (a.b * a.l) ∧
        ‖fderiv ℝ (G a.1.1) a.x - fderiv ℝ a.1.1.F a.x‖ ≤ C * a.b ∧
        ∀ (K : ℝ≥0) (M : ℝ), LipschitzWith K a.1.1.V → ‖fderiv ℝ a.1.1.F a.x‖ ≤ M → ∀ j,
          |Z a.1.1 j a.x - a.1.1.V a.x j| ≤ C * (K + a.b * (M + a.b)) * a.l ∧
          ‖fderiv ℝ (Z a.1.1 j) a.x‖ ≤ C * (K + a.b * (M + a.b)) := by
  obtain ⟨G₁, Z₁, C₂, hC₂, hT₁, h₁⟩ := exists_smooth hc hC
  set ι := c₁ / 10 with hι
  have hι0 : 0 < ι := by positivity
  -- the normalized defect is in a compact set of positive matrices
  obtain ⟨C₃, hC₃, hN₃⟩ := (hT₁.sym_Nm 0).le_zero
  have hK : ∀ a : Pnt c₁ C₁, Nm G₁ Z₁ ι a.1.1 a.x ∈ Kset (c₁ / 10) (2 * C₃) := by
    intro a d
    have hb := a.b_pos
    obtain ⟨b1, b2⟩ := bar_mem a
    have hbar : 0 < bar a.1.1 a.x := by linarith
    rw [← normSq]
    have hd := sq_nonneg ‖d‖
    constructor
    · have h1 := (h₁ a).2.2.1 d
      have h2 := Qf_Nm (G := G₁) (Z := Z₁) ι a.1.1 a.x d hbar.ne'
      have h3 : bar a.1.1 a.x ^ 2 ≤ 25 / 16 * a.b ^ 2 := by nlinarith
      have h4 : c₁ / 5 * (bar a.1.1 a.x ^ 2 * ‖d‖ ^ 2) ≤
          c₁ / 5 * (25 / 16 * a.b ^ 2 * ‖d‖ ^ 2) := by
        gcongr
      have h5 : 0 ≤ c₁ * (a.b ^ 2 * ‖d‖ ^ 2) := by positivity
      refine le_of_mul_le_mul_left ?_ (pow_pos hbar 2)
      rw [h2, hι]
      linarith
    · have h2 := hN₃ a
      rw [mul_one, pi_norm_le_iff_of_nonneg hC₃] at h2
      have k0 := abs_le.1 (h2 0)
      have k1 := abs_le.1 (h2 1)
      have k2 := abs_le.1 (h2 2)
      simp only [Nm, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, sub_zero]
        at k0 k1 k2
      simp only [Qf, Nm, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      rw [normSq]
      nlinarith [sq_nonneg (d 0 + d 1), sq_nonneg (d 0 - d 1), sq_nonneg (d 0), sq_nonneg (d 1)]
  -- the decomposition
  obtain ⟨κ, _, v, b, U, hU, hKU, hb, hdec⟩ := exists_decompose (by positivity : 0 < c₁ / 10)
    (2 * C₃)
  have hx := Pnt.l_pos (c₁ := c₁) (C₁ := C₁)
  have hB : ∀ k : Col × κ, Sym Pnt.x Pnt.l (fun a : Pnt c₁ C₁ ↦ a.b)
      fun a y ↦ bar a.1.1 y * b k.2 (Nm G₁ Z₁ ι a.1.1 y) := fun k ↦ by
    have := sym_bar.mul hx (fun a ↦ a.b_pos.le)
      ((hT₁.sym_Nm ι).comp hU (hb k.2) (isCompact_Kset _ _) hKU hx hK)
    simpa only [mul_one] using this
  obtain ⟨C₄, hC₄, hp⟩ := exists_passes (Finset.univ : Finset (Col × κ)) (fun k ↦ k.1)
    (fun k ↦ v k.2) (b := fun k D y ↦ bar D y * b k.2 (Nm G₁ Z₁ ι D y)) hT₁ hB
  refine ⟨1 + C₂ + C₄ * (2 + C₂), ι, by nlinarith [mul_nonneg hC₄ hC₂], hι0, fun ε hε hε1 ↦ ?_⟩
  obtain ⟨G, Z, hT, h⟩ := hp ε hε hε1
  refine ⟨G, Z, hT, fun a ↦ ?_⟩
  obtain ⟨p1, p2, p3, p4⟩ := h a
  obtain ⟨-, -, -, q2, q3, q4⟩ := h₁ a
  have hba := a.b_pos
  have hla := a.l_pos
  have hCC := mul_nonneg hC₄ hC₂
  refine ⟨fun d ↦ ?_, ?_, ?_, fun K M hK' hM j ↦ ?_⟩
  · have hbar : bar a.1.1 a.x ≠ 0 := by
      have := (bar_mem a).1
      exact ne_of_gt (by linarith)
    have h2 := Qf_Nm (G := G₁) (Z := Z₁) ι a.1.1 a.x d hbar
    have hsum : ∑ k : Col × κ, (part a.1.1.l k.1 a.x *
        (bar a.1.1 a.x * b k.2 (Nm G₁ Z₁ ι a.1.1 a.x)) * dot (v k.2) d) ^ 2 =
        bar a.1.1 a.x ^ 2 * Qf (Nm G₁ Z₁ ι a.1.1 a.x) d := by
      rw [hdec _ (hK a) d, Fintype.sum_prod_type]
      have h3 : ∀ c : Col, ∑ m : κ, (part a.1.1.l c a.x *
          (bar a.1.1 a.x * b m (Nm G₁ Z₁ ι a.1.1 a.x)) * dot (v m) d) ^ 2 =
          part a.1.1.l c a.x ^ 2 * (bar a.1.1 a.x ^ 2 *
            ∑ m : κ, (b m (Nm G₁ Z₁ ι a.1.1 a.x) * dot (v m) d) ^ 2) := fun c ↦ by
        rw [Finset.mul_sum, Finset.mul_sum]
        exact Finset.sum_congr rfl fun m _ ↦ by ring
      rw [Finset.sum_congr rfl fun c _ ↦ h3 c, ← Finset.sum_mul,
        sum_part_sq (l := a.1.1.l) a.1.1.h.scale_lip (hx a), one_mul]
    have h4 := p1 d
    rw [hsum, h2, sub_sub_cancel] at h4
    exact h4
  · refine (abs_sub_le _ (G₁ a.1.1 a.x) _).trans ((add_le_add p2 q2).trans ?_)
    rw [← add_mul]
    exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)
  · refine (norm_sub_le_norm_sub_add_norm_sub _ (fderiv ℝ (G₁ a.1.1) a.x) _).trans
      ((add_le_add p3 q3).trans ?_)
    rw [← add_mul]
    exact mul_le_mul_of_nonneg_right (by linarith) hba.le
  · have hM0 : 0 ≤ M := (norm_nonneg _).trans hM
    have hK0 : (0 : ℝ) ≤ K := K.2
    have ht : a.b + ‖fderiv ℝ (G₁ a.1.1) a.x‖ ≤ (1 + C₂) * (M + a.b) := by
      have h1 := norm_le_norm_add_norm_sub' (fderiv ℝ (G₁ a.1.1) a.x) (fderiv ℝ a.1.1.F a.x)
      nlinarith [mul_nonneg hC₂ hM0]
    have hX : 0 ≤ a.b * (M + a.b) := by positivity
    have h2 : C₄ * (a.b * (a.b + ‖fderiv ℝ (G₁ a.1.1) a.x‖)) ≤
        C₄ * (1 + C₂) * (a.b * (M + a.b)) := by
      calc _ ≤ C₄ * (a.b * ((1 + C₂) * (M + a.b))) := by gcongr
        _ = _ := by ring
    have h3 : C₄ * (a.b * (a.b + ‖fderiv ℝ (G₁ a.1.1) a.x‖)) + C₂ * K ≤
        (1 + C₂ + C₄ * (2 + C₂)) * (K + a.b * (M + a.b)) := by
      have e1 : 0 ≤ (1 + C₂ + C₄) * (a.b * (M + a.b)) := by positivity
      have e2 : 0 ≤ (1 + C₄ * (2 + C₂)) * K := by positivity
      linarith
    constructor
    · refine (abs_sub_le _ (Z₁ a.1.1 j a.x) _).trans
        ((add_le_add (p4 j).1 (q4 K hK' j).1).trans ?_)
      rw [← add_mul]
      exact mul_le_mul_of_nonneg_right h3 hla.le
    · have h4 := norm_le_norm_add_norm_sub' (fderiv ℝ (Z a.1.1 j) a.x) (fderiv ℝ (Z₁ a.1.1 j) a.x)
      linarith [(p4 j).2, (q4 K hK' j).2]

end Confinement
