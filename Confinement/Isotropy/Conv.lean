/-
Copyright (c) 2026 Sergio Conti, Francesco Maggi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sergio Conti, Francesco Maggi
-/
import Confinement.Isotropy.Symbols

/-!
# Derivatives of mollified functions

If `|g| ≤ M` on the ball of radius `ε` around `x`, the `n`-th derivative of the mollification of `g`
at scale `ε` is at most `Cₙ M ε⁻ⁿ` at `x`. No regularity of `g` is needed.
-/

open MeasureTheory Set Metric Filter Topology
open scoped ContDiff Convolution

namespace Confinement

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)

/-- The convolution `∫ g(y) φ(x - y) dy`. -/
noncomputable def conv {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] (g : ℝ² → ℝ)
    (φ : ℝ² → E) : ℝ² → E := g ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] φ

lemma conv_apply {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] (g : ℝ² → ℝ) (φ : ℝ² → E)
    (x : ℝ²) : conv g φ x = ∫ y, g y • φ (x - y) := rfl

section

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {g : ℝ² → ℝ} {φ : ℝ² → E}

lemma contDiff_conv (hg : LocallyIntegrable g) (hφ : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ) :
    ContDiff ℝ ∞ (conv g φ) :=
  hc.contDiff_convolution_right _ hg hφ

lemma fderiv_conv (hg : LocallyIntegrable g) (hφ : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ) :
    fderiv ℝ (conv g φ) = conv g (fderiv ℝ φ) := by
  ext1 x
  rw [conv, (hc.hasFDerivAt_convolution_right _ hg (hφ.of_le (by simp)) x).fderiv]
  rfl

/-- The estimate at scale one. -/
theorem exists_conv_bound (n : ℕ) : ∀ {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {φ : ℝ² → E}, ContDiff ℝ ∞ φ → tsupport φ ⊆ closedBall 0 1 → ∃ C, 0 ≤ C ∧
      ∀ (g : ℝ² → ℝ) (x : ℝ²) (M : ℝ), LocallyIntegrable g → (∀ y ∈ closedBall x 1, |g y| ≤ M) →
        ‖iteratedFDeriv ℝ n (conv g φ) x‖ ≤ C * M := by
  induction n with
  | zero =>
    intro E _ _ φ hφ hs
    have hc : HasCompactSupport φ := HasCompactSupport.of_support_subset_isCompact
      (isCompact_closedBall 0 1) ((subset_tsupport _).trans hs)
    refine ⟨∫ y, ‖φ y‖, integral_nonneg fun _ ↦ norm_nonneg _, fun g x M hg hM ↦ ?_⟩
    rw [norm_iteratedFDeriv_zero, conv_apply]
    have hi : Integrable fun y ↦ ‖φ (x - y)‖ :=
      ((hφ.continuous.integrable_of_hasCompactSupport hc).norm).comp_sub_left x
    calc _ ≤ ∫ y, M * ‖φ (x - y)‖ := by
          refine norm_integral_le_of_norm_le (hi.const_mul M) (.of_forall fun y ↦ ?_)
          rw [norm_smul, Real.norm_eq_abs]
          by_cases hy : y ∈ closedBall x 1
          · gcongr
            exact hM y hy
          · have : φ (x - y) = 0 := by
              by_contra h
              have h1 := hs (subset_tsupport _ h)
              rw [mem_closedBall_zero_iff, ← dist_eq_norm, dist_comm] at h1
              exact hy h1
            simp [this]
      _ = _ := by rw [integral_const_mul, integral_sub_left_eq_self (fun y ↦ ‖φ y‖), mul_comm]
  | succ n ih =>
    intro E _ _ φ hφ hs
    have hc : HasCompactSupport φ := HasCompactSupport.of_support_subset_isCompact
      (isCompact_closedBall 0 1) ((subset_tsupport _).trans hs)
    obtain ⟨C, hC, h⟩ := ih (φ := fderiv ℝ φ) (hφ.fderiv_right (by simp))
      ((tsupport_fderiv_subset ℝ).trans hs)
    refine ⟨C, hC, fun g x M hg hM ↦ ?_⟩
    rw [← norm_iteratedFDeriv_fderiv, fderiv_conv hg hφ hc]
    exact h g x M hg hM

end

/-- The mollifier at scale `ε`. -/
noncomputable def moll (φ : ℝ² → ℝ) (ε : ℝ) (y : ℝ²) : ℝ := (ε ^ 2)⁻¹ * φ (ε⁻¹ • y)

lemma conv_moll {φ : ℝ² → ℝ} {ε : ℝ} (hε : 0 < ε) (g : ℝ² → ℝ) (x : ℝ²) :
    conv g (moll φ ε) x = conv (fun y ↦ g (ε • y)) φ (ε⁻¹ • x) := by
  simp only [conv_apply, moll, smul_eq_mul]
  have h := Measure.integral_comp_smul (volume : Measure ℝ²)
    (fun y ↦ g y * ((ε ^ 2)⁻¹ * φ (ε⁻¹ • (x - y)))) ε
  simp only [finrank_euclideanSpace, Fintype.card_fin, smul_eq_mul, abs_of_pos (inv_pos.2
    (pow_pos hε 2))] at h
  have h2 : ∀ y, g (ε • y) * ((ε ^ 2)⁻¹ * φ (ε⁻¹ • (x - ε • y))) =
      (ε ^ 2)⁻¹ * (g (ε • y) * φ (ε⁻¹ • x - y)) := fun y ↦ by
    rw [smul_sub, inv_smul_smul₀ hε.ne']
    ring
  simp only [h2] at h
  rw [integral_const_mul] at h
  exact (mul_left_cancel₀ (inv_pos.2 (pow_pos hε 2)).ne' h).symm

/-- The estimate at scale `ε`. -/
theorem exists_moll_bound {φ : ℝ² → ℝ} (hφ : ContDiff ℝ ∞ φ) (hs : tsupport φ ⊆ closedBall 0 1)
    (n : ℕ) : ∃ C, 0 ≤ C ∧ ∀ (g : ℝ² → ℝ) (x : ℝ²) (M ε : ℝ), 0 < ε → LocallyIntegrable g →
      (∀ y ∈ closedBall x ε, |g y| ≤ M) →
        ‖iteratedFDeriv ℝ n (conv g (moll φ ε)) x‖ ≤ C * M / ε ^ n := by
  obtain ⟨C, hC, h⟩ := exists_conv_bound n hφ hs
  have hc : HasCompactSupport φ := HasCompactSupport.of_support_subset_isCompact
    (isCompact_closedBall 0 1) ((subset_tsupport _).trans hs)
  refine ⟨C, hC, fun g x M ε hε hg hM ↦ ?_⟩
  have hg' : LocallyIntegrable fun y ↦ g (ε • y) := by
    rw [locallyIntegrable_iff] at hg ⊢
    intro K hK
    have h2 := hg _ (hK.image (continuous_const_smul ε))
    have h3 := (integrable_indicator_iff (hK.image (continuous_const_smul ε)).measurableSet).2 h2
    have h4 := h3.comp_smul hε.ne'
    rw [← integrable_indicator_iff hK.measurableSet]
    refine h4.congr (.of_forall fun y ↦ ?_)
    change ((fun x ↦ ε • x) '' K).indicator g (ε • y) = K.indicator (fun y ↦ g (ε • y)) y
    by_cases hy : y ∈ K
    · rw [indicator_of_mem hy, indicator_of_mem (mem_image_of_mem (fun x ↦ ε • x) hy)]
    · rw [indicator_of_notMem hy, indicator_of_notMem]
      rintro ⟨z, hz, hzy⟩
      exact hy ((smul_right_injective ℝ² hε.ne' hzy) ▸ hz)
  have h1 : conv g (moll φ ε) = fun x ↦ conv (fun y ↦ g (ε • y)) φ (ε⁻¹ • x) :=
    funext fun x ↦ conv_moll hε g x
  have h2 := iteratedFDeriv_comp_const_smul (i := n) ε⁻¹ (f := conv (fun y ↦ g (ε • y)) φ)
    ((contDiff_conv hg' hφ hc).of_le (by exact_mod_cast (le_top : (n : ℕ∞) ≤ ⊤)))
  rw [h1, h2]
  simp only [norm_smul, norm_pow, norm_inv, Real.norm_eq_abs, abs_of_pos hε]
  rw [inv_pow, div_eq_inv_mul]
  gcongr
  refine h _ _ M hg' fun y hy ↦ hM _ ?_
  rw [mem_closedBall, dist_eq_norm] at hy ⊢
  have h3 : ε • y - x = ε • (y - ε⁻¹ • x) := by rw [smul_sub, smul_inv_smul₀ hε.ne']
  rw [h3, norm_smul, Real.norm_eq_abs, abs_of_pos hε]
  nlinarith

end Confinement
