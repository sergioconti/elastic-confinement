/-
Copyright (c) 2026 Sergio Conti, Francesco Maggi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sergio Conti, Francesco Maggi
-/
import Confinement.Iteration.Periodic

/-!
# Proposition 3.1 implies Proposition 2.1

[CM], Section 3.1. The iteration is organized in a different way, see `Periodic.lean`.
-/

open MeasureTheory Set Filter Topology
open scoped ContDiff NNReal ENNReal

namespace Confinement

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)

/-- The factors in [CM], (3.3) are small if `ρ` is small. -/
private lemma exists_rho {Cb ρ₀ : ℝ} (hCb : 0 < Cb) (hρ₀ : 0 < ρ₀) : ∃ ρ, 0 < ρ ∧ ρ ≤ ρ₀ ∧
    Cb * ρ ^ (1 / 3 : ℝ) ≤ 1 / 2 ∧ Cb * ρ ^ (7 / 3 : ℝ) ≤ 1 / 2 := by
  have h0 : 0 < (2 * Cb)⁻¹ := by positivity
  set ρ := min ρ₀ (min 1 ((2 * Cb)⁻¹ ^ (3 : ℝ))) with hρ
  have hρ0 : 0 < ρ := lt_min hρ₀ (lt_min one_pos (by positivity))
  have hρ1 : ρ ≤ 1 := (min_le_right _ _).trans (min_le_left _ _)
  have h1 : ρ ^ (1 / 3 : ℝ) ≤ (2 * Cb)⁻¹ := by
    calc _ ≤ ((2 * Cb)⁻¹ ^ (3 : ℝ)) ^ (1 / 3 : ℝ) := by
          gcongr
          exact (min_le_right _ _).trans (min_le_right _ _)
      _ = _ := by rw [← Real.rpow_mul h0.le]; norm_num
  have h2 : Cb * ρ ^ (1 / 3 : ℝ) ≤ 1 / 2 := by
    calc _ ≤ Cb * (2 * Cb)⁻¹ := by gcongr
      _ = _ := by field_simp
  refine ⟨ρ, hρ0, min_le_left _ _, h2, le_trans ?_ h2⟩
  exact mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow_of_exponent_ge hρ0 hρ1 (by norm_num)) hCb.le

private lemma contDiff_defect {F : ℝ² → ℝ} {V : ℝ² → ℝ²} (hF : ContDiff ℝ ∞ F)
    (hV : ContDiff ℝ ∞ V) (i j : Fin 2) : ContDiff ℝ ∞ fun q ↦ defect F V q i j := by
  have h1 : ∀ i j : Fin 2, ContDiff ℝ ∞ fun q ↦ fderiv ℝ V q (e i) j := fun i j ↦
    (EuclideanSpace.proj j : ℝ² →L[ℝ] ℝ).contDiff.comp
      ((hV.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const)
  exact (((h1 i j).add (h1 j i)).div_const 2).sub ((contDiff_pd hF i).mul (contDiff_pd hF j))

/-- The initial pair is admissible, if `A` is large. -/
private lemma exists_admissible {δ Cδ c₀ ℓ b : ℝ} (hCδ : 0 < Cδ) (hℓ : 0 < ℓ) (hb : 0 < b)
    {F : ℝ² → ℝ} {V : ℝ² → ℝ²} (hF : ContDiff ℝ ∞ F) (hV : ContDiff ℝ ∞ V)
    {T : ℤ × ℤ → ℝ²} (hpF : ∀ k q, F (q + lat ℓ k) = F q)
    (hpV : ∀ k q, V (q + lat ℓ k) = V q + T k)
    (hd : ∀ q, frob (fun i j ↦ defect F V q i j - if i = j then b ^ 2 else 0) ≤ δ * b ^ 2) :
    ∃ A, c₀ * b ≤ ℓ * A ∧ Admissible δ Cδ F V ⟨univ, fun _ ↦ b, A⟩ := by
  have h1 : ∀ k q i j, defect F V (q + lat ℓ k) i j = defect F V q i j := by
    intro k q i j
    have a1 : fderiv ℝ F (q + lat ℓ k) = fderiv ℝ F q := by
      rw [← fderiv_comp_add_right]
      exact congrArg (fun g ↦ fderiv ℝ g q) (funext (hpF k))
    have a2 : fderiv ℝ V (q + lat ℓ k) = fderiv ℝ V q := by
      rw [← fderiv_comp_add_right, funext (hpV k), fderiv_add_const]
    rw [defect, defect, a1, a2]
  obtain ⟨K, hK⟩ := exists_bound hℓ (g := fun q ↦ frob (hess F q)) (by
    have := continuous_hess hF
    unfold frob
    fun_prop) fun k q ↦ by rw [hess_per (hpF k)]
  have h2 : ∀ i j, ∃ K, ∀ q, ‖fderiv ℝ (fun x ↦ defect F V x i j) q‖ ≤ K := fun i j ↦
    exists_bound hℓ ((contDiff_defect hF hV i j).continuous_fderiv (by simp)).norm fun k q ↦ by
      rw [← fderiv_comp_add_right (f := fun x ↦ defect F V x i j)]
      simp only [h1]
  choose K' hK' using h2
  set S := ∑ i, ∑ j, |K' i j|
  have hS : ∀ i j, K' i j ≤ S := fun i j ↦ (le_abs_self _).trans
    ((Finset.single_le_sum (f := fun j ↦ |K' i j|) (fun _ _ ↦ abs_nonneg _)
      (Finset.mem_univ j)).trans (Finset.single_le_sum (f := fun i ↦ ∑ j, |K' i j|)
        (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _) (Finset.mem_univ i)))
  set A := max 1 (max K (max (S / (Cδ * b)) (c₀ * b / ℓ)))
  have A1 : 1 ≤ A := le_max_left _ _
  have A2 : K ≤ A := (le_max_left _ _).trans (le_max_right _ _)
  have A3 : S / (Cδ * b) ≤ A :=
    (le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
  have A4 : c₀ * b / ℓ ≤ A :=
    (le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
  rw [div_le_iff₀ (by positivity)] at A3 A4
  refine ⟨A, by linarith, ⟨isOpen_univ, hF.contDiffOn, hV.contDiffOn, one_pos.trans_le A1,
    fun _ _ ↦ hb, by simp, fun q q' ↦ ?_, fun q _ ↦ (hK q).trans A2, fun q _ ↦ hd q,
    fun q _ i j ↦ ?_⟩⟩
  · simp only [sub_self, abs_zero]
    exact mul_nonneg (zero_le_one.trans A1) (norm_nonneg _)
  · refine (hK' i j q).trans ((hS i j).trans ?_)
    simp only
    linarith

theorem correction_of_oneStep (h : OneStep) : Correction := by
  obtain ⟨δ, Cδ, C, Cb, ρ₀, c₀, hδ, hCδ, hC, hCb, hρ₀, h⟩ := h
  obtain ⟨ρ, hρ, hρ', hα, hα'⟩ := exists_rho hCb hρ₀
  obtain ⟨Cρ, hloc, hper⟩ := h ρ hρ hρ'
  set α := Cb * ρ ^ (1 / 3 : ℝ) with hαd
  have hα0 : 0 < α := by positivity
  refine ⟨δ, C * (12 * C + 5), hδ, fun ℓ b M F₀ V₀ L hℓ hb hF hV hp hM hd ↦ ?_⟩
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM 0)
  have hlF : LipschitzWith M.toNNReal F₀ :=
    lipschitzWith_of_nnNorm_fderiv_le (hF.differentiable (by simp)) fun q ↦ by
      rw [← NNReal.coe_le_coe, coe_nnNorm, Real.coe_toNNReal _ hM0]
      exact hM q
  have hpF := per_lat (g := F₀) fun q i ↦ (hp q i).1
  have hpV : ∀ k q, V₀ (q + lat ℓ k) = V₀ q + L (lat ℓ k) := fun k q ↦ by
    have := per_lat (g := fun q ↦ V₀ q - L q) (fun q i ↦ by
      rw [(hp q i).2, map_add, map_smul]
      abel) k q
    simp only [map_add] at this
    rw [sub_eq_iff_eq_add] at this
    rw [this]
    abel
  have hd' : ∀ q, frob (fun i j ↦ defect F₀ V₀ q i j - if i = j then b ^ 2 else 0) ≤
      δ * b ^ 2 := fun q ↦ Real.sqrt_le_iff.2 ⟨by positivity, hd q⟩
  -- `V₀` is Lipschitz
  obtain ⟨K₃, hK₃⟩ := exists_bound hℓ (g := fun q ↦ ‖fderiv ℝ V₀ q‖)
    (hV.continuous_fderiv (by simp)).norm fun k q ↦ by
      rw [← fderiv_comp_add_right, funext (hpV k), fderiv_add_const]
  have hlV : LipschitzWith K₃.toNNReal V₀ :=
    lipschitzWith_of_nnNorm_fderiv_le (hV.differentiable (by simp)) fun q ↦ by
      rw [← NNReal.coe_le_coe, coe_nnNorm]
      exact (hK₃ q).trans (Real.le_coe_toNNReal K₃)
  obtain ⟨A, hA, hadm⟩ := exists_admissible (c₀ := c₀) hCδ hℓ hb hF hV hpF hpV hd'
  -- the first step
  obtain ⟨F₁, V₁, h₁, R, H⟩ := hper F₀ V₀ L ℓ b A M hℓ hb hA hM0 hlF hp hadm
  have hCb0 : 0 ≤ C * b := by positivity
  have hl₁ : LipschitzWith (M + C * b).toNNReal F₁ := by
    have := hlF.add H.lip_F
    rw [← Real.toNNReal_add hM0 hCb0] at this
    simpa using this
  have hlV₁ : LipschitzWith (K₃.toNNReal + (C * b * (M + b)).toNNReal) V₁ := by
    simpa using hlV.add H.lip_V
  -- the corrections on the sets
  have hαb : α * b ≤ b / 2 := by nlinarith
  choose G W g I using fun n ↦ exists_correction (B := α * b) hδ hC hα hα'
    (add_nonneg hM0 hCb0) (by positivity) hloc hl₁ ⟨_, hlV₁⟩ (H.bounded n) (H.admissible n)
    (H.β_le n)
  obtain ⟨F, V, a1, a2, a3, a4, a5⟩ := exists_periodic (by simp) hℓ hF hlF hlV hpF hpV H I
  have lF := a1.add H.lip_F
  have lV := a2.add H.lip_V
  simp only [sub_add_sub_cancel] at lF lV
  have dF := hlF.add lF
  have dV := hlV.add lV
  simp only [add_sub_cancel] at dF dV
  refine ⟨F, V, ⟨_, dF⟩, ⟨_, dV⟩, a3, fun q i ↦ ?_, ?_, ?_, a5⟩
  · obtain ⟨k, hk⟩ := exists_lat_eq (ℓ := ℓ) i
    rw [← map_smul, ← hk]
    exact a4 k q
  · filter_upwards [dF.ae_differentiableAt (μ := (volume : Measure ℝ²))] with q hq
    rw [← fderiv_fun_sub hq (hF.differentiable (by simp) q)]
    refine (norm_fderiv_le_of_lipschitz ℝ lF).trans ?_
    push_cast
    rw [Real.coe_toNNReal _ (by positivity), Real.coe_toNNReal _ hCb0]
    have : 0 ≤ C * C * b := by positivity
    nlinarith
  · filter_upwards [dV.ae_differentiableAt (μ := (volume : Measure ℝ²))] with q hq
    rw [← fderiv_fun_sub hq (hV.differentiable (by simp) q)]
    refine (norm_fderiv_le_of_lipschitz ℝ lV).trans ?_
    push_cast
    rw [Real.coe_toNNReal _ (by positivity), Real.coe_toNNReal _ (by positivity)]
    have e1 : 4 * C * (α * b) ≤ 2 * C * b := by nlinarith
    have e2 : M + C * b + 4 * C * (α * b) + α * b ≤ (3 * C + 1) * (M + b) := by
      have : 0 ≤ C * M := by positivity
      nlinarith
    calc _ ≤ 2 * (2 * C * b * ((3 * C + 1) * (M + b))) + C * b * (M + b) := by gcongr
      _ = _ := by ring

end Confinement
