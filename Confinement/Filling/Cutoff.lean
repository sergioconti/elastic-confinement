/-
Copyright (c) 2026 Sergio Conti, Francesco Maggi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sergio Conti, Francesco Maggi
-/
import Confinement.Isotropy.Average

/-!
# A cutoff function and second derivatives of mollified functions
-/

open MeasureTheory Set Metric Filter Topology
open scoped ContDiff NNReal

namespace Confinement

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)

lemma norm_fderiv_sub_le_of_iter {f : ℝ² → ℝ} (hf : ContDiff ℝ ∞ f) {C : ℝ}
    (h : ∀ x, ‖iteratedFDeriv ℝ 2 f x‖ ≤ C) (y y' : ℝ²) :
    ‖fderiv ℝ f y - fderiv ℝ f y'‖ ≤ C * ‖y - y'‖ := by
  have hd : ContDiff ℝ ∞ (fderiv ℝ f) := hf.fderiv_right (by simp)
  refine convex_univ.norm_image_sub_le_of_norm_fderiv_le (𝕜 := ℝ)
    (fun x _ ↦ (hd.differentiable (by simp)) x) (fun x _ ↦ ?_) (mem_univ y') (mem_univ y)
  rw [← norm_iteratedFDeriv_one, norm_iteratedFDeriv_fderiv]
  exact h x

lemma lip_abs {g : ℝ² → ℝ} {K : ℝ≥0} (hg : LipschitzWith K g) (x y : ℝ²) :
    |g x - g y| ≤ K * ‖x - y‖ := by
  have := hg.dist_le_mul x y
  rwa [Real.dist_eq, dist_eq_norm] at this

/-- A cutoff function between two level sets of a `1`-Lipschitz function. -/
theorem exists_cutoff : ∃ C : ℝ, 0 ≤ C ∧ ∀ (b : ℝ² → ℝ) (s : ℝ), 0 < s →
    (∀ x y, |b x - b y| ≤ ‖x - y‖) → ∃ η : ℝ² → ℝ, ContDiff ℝ ∞ η ∧ (∀ y, 0 ≤ η y ∧ η y ≤ 1) ∧
      (∀ y, b y ≤ 17 / 8 * s → η y = 0) ∧ (∀ y, 21 / 8 * s ≤ b y → η y = 1) ∧
      (∀ y, ‖fderiv ℝ η y‖ ≤ C / s) ∧
      ∀ y y', ‖fderiv ℝ η y - fderiv ℝ η y'‖ ≤ C / s ^ 2 * ‖y - y'‖ := by
  obtain ⟨C₁, hC₁, h₁⟩ := exists_moll_bound ker_smooth ker_tsupport 1
  obtain ⟨C₂, hC₂, h₂⟩ := exists_moll_bound ker_smooth ker_tsupport 2
  refine ⟨8 * C₁ + 64 * C₂, by positivity, fun b s hs hb ↦ ?_⟩
  have hbc : Continuous b := (LipschitzWith.of_dist_le_mul (K := 1) fun x y ↦ by
    simpa [Real.dist_eq, dist_eq_norm] using hb x y).continuous
  set φ : ℝ² → ℝ := fun y ↦ min 1 (max 0 ((b y - 9 / 4 * s) / (s / 4))) with hφ
  have hφi : LocallyIntegrable φ := (by fun_prop : Continuous φ).locallyIntegrable
  have h0 : ∀ y, 0 ≤ φ y := fun y ↦ le_min zero_le_one (le_max_left _ _)
  have h1 : ∀ y, φ y ≤ 1 := fun y ↦ min_le_left _ _
  have hs8 : 0 < s / 8 := by positivity
  have hball : ∀ x, ∀ y ∈ closedBall x (s / 8), |b y - b x| ≤ s / 8 := fun x y hy ↦
    (hb y x).trans (by rwa [← dist_eq_norm])
  have hφ0 : ∀ y, b y ≤ 9 / 4 * s → φ y = 0 := fun y hy ↦ by
    have : (b y - 9 / 4 * s) / (s / 4) ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith)
      (by positivity)
    simp [hφ, max_eq_left this]
  have hφ1 : ∀ y, 5 / 2 * s ≤ b y → φ y = 1 := fun y hy ↦ by
    have : 1 ≤ (b y - 9 / 4 * s) / (s / 4) := by rw [le_div_iff₀ (by positivity)]; linarith
    exact min_eq_left (this.trans (le_max_right _ _))
  have hM : ∀ x, ∀ y ∈ closedBall x (s / 8), |φ y| ≤ 1 := fun x y _ ↦ by
    rw [abs_of_nonneg (h0 y)]
    exact h1 y
  have hsm : ContDiff ℝ ∞ (conv φ (kε (s / 8))) := contDiff_conv hφi (kε_smooth _) (kε_compact hs8)
  refine ⟨conv φ (kε (s / 8)), hsm, fun y ↦ ⟨le_conv hs8 hφi (.of_forall fun z _ ↦ h0 z),
    conv_le hs8 hφi (.of_forall fun z _ ↦ h1 z)⟩, fun y hy ↦ ?_, fun y hy ↦ ?_, fun y ↦ ?_, ?_⟩
  · refine abs_nonpos_iff.1 (abs_conv_le hs8 hφi (.of_forall fun z hz ↦ ?_))
    rw [hφ0 z (by have := abs_le.1 (hball y z hz); linarith), abs_zero]
  · refine le_antisymm (conv_le hs8 hφi (.of_forall fun z _ ↦ h1 z))
      (le_conv hs8 hφi (.of_forall fun z hz ↦ ?_))
    rw [hφ1 z (by have := abs_le.1 (hball y z hz); linarith)]
  · rw [← norm_iteratedFDeriv_one]
    refine (h₁ φ y 1 _ hs8 hφi (hM y)).trans ?_
    rw [pow_one, mul_one, div_div_eq_mul_div]
    gcongr
    linarith
  · refine norm_fderiv_sub_le_of_iter hsm fun x ↦ (h₂ φ x 1 _ hs8 hφi (hM x)).trans ?_
    rw [mul_one, div_pow, div_div_eq_mul_div]
    gcongr
    linarith

/-- The second derivatives of a mollified Lipschitz function. -/
theorem exists_conv_hess : ∃ C : ℝ, 0 ≤ C ∧ ∀ (g : ℝ² → ℝ) (K : ℝ≥0) (ε : ℝ), LipschitzWith K g →
    0 < ε → ∀ y y', ‖fderiv ℝ (conv g (kε ε)) y - fderiv ℝ (conv g (kε ε)) y'‖ ≤
      C * K / ε * ‖y - y'‖ := by
  obtain ⟨C, hC, h⟩ := exists_moll_bound ker_smooth ker_tsupport 2
  refine ⟨C, hC, fun g K ε hg hε ↦ ?_⟩
  have hgi := locInt_of_lip hg
  refine norm_fderiv_sub_le_of_iter (contDiff_conv hgi (kε_smooth ε) (kε_compact hε)) fun x ↦ ?_
  set g' : ℝ² → ℝ := fun y ↦ g y + -g x with hg'
  have hg'i : LocallyIntegrable g' := (hg.continuous.add continuous_const).locallyIntegrable
  have h1 : conv g' (kε ε) = fun y ↦ conv g (kε ε) y + -g x := funext fun y ↦ by
    have h2 := conv_affine hε (0 : ℝ² →L[ℝ] ℝ) (-g x) y
    simp only [zero_apply, zero_add] at h2
    rw [hg', conv_add hε hgi continuous_const.locallyIntegrable, h2]
  have h3 : iteratedFDeriv ℝ 2 (conv g (kε ε)) x = iteratedFDeriv ℝ 2 (conv g' (kε ε)) x := by
    have h4 : fderiv ℝ (conv g' (kε ε)) = fderiv ℝ (conv g (kε ε)) := by
      rw [h1]
      ext1 y
      exact fderiv_add_const _
    ext v
    rw [iteratedFDeriv_two_apply, iteratedFDeriv_two_apply, h4]
  rw [h3]
  refine (h g' x (K * ε) ε hε hg'i fun y hy ↦ ?_).trans (le_of_eq ?_)
  · change |g y + -g x| ≤ _
    rw [← sub_eq_add_neg, ← Real.dist_eq]
    exact (hg.dist_le_mul y x).trans (by gcongr; exact hy)
  · field_simp

end Confinement
