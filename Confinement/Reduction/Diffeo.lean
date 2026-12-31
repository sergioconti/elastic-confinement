/-
Copyright (c) 2026 Sergio Conti, Francesco Maggi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sergio Conti, Francesco Maggi
-/
import Confinement.Statement
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# The change of variables `X(q) = (q + v(q)) / 2`

For a smooth short pair the symmetric part of `DX` is at least `1/2`. Hence `X` is a diffeomorphism
of the plane.
-/

open Set Metric Filter Topology
open scoped ContDiff RealInnerProductSpace NNReal

namespace Confinement

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)

/-- A lower bound for the symmetric part of the gradient gives strong monotonicity. -/
lemma mono_of_fderiv {X : ℝ² → ℝ²} (hd : Differentiable ℝ X) {c : ℝ}
    (hmon : ∀ q d, c * ‖d‖ ^ 2 ≤ ⟪fderiv ℝ X q d, d⟫) (q q' : ℝ²) :
    c * ‖q' - q‖ ^ 2 ≤ ⟪X q' - X q, q' - q⟫ := by
  set d := q' - q with hd'
  have hder : ∀ t : ℝ, HasDerivAt (fun t : ℝ ↦ ⟪X (q + t • d), d⟫)
      ⟪fderiv ℝ X (q + t • d) d, d⟫ t := by
    intro t
    have h1 : HasDerivAt (fun t : ℝ ↦ q + t • d) d t := by
      simpa using ((hasDerivAt_id t).smul_const d).const_add q
    have h2 := (hd (q + t • d)).hasFDerivAt.comp_hasDerivAt t h1
    simpa using h2.inner ℝ (hasDerivAt_const t d)
  obtain ⟨t, -, ht⟩ := exists_hasDerivAt_eq_slope _ _ zero_lt_one
    (fun t _ ↦ (hder t).continuousAt.continuousWithinAt) (fun t _ ↦ hder t)
  have h3 := hmon (q + t • d) d
  rw [ht] at h3
  simpa [hd', inner_sub_left] using h3

/-- A smooth map with bounded gradient and `DX(q) d · d ≥ |d|² / 2` is a diffeomorphism. -/
theorem exists_inverse {X : ℝ² → ℝ²} (hX : ContDiff ℝ ∞ X) {C : ℝ} (hC : ∀ q, ‖fderiv ℝ X q‖ ≤ C)
    (hmon : ∀ q d, ‖d‖ ^ 2 / 2 ≤ ⟪fderiv ℝ X q d, d⟫) :
    ∃ Z : ℝ² → ℝ², ContDiff ℝ ∞ Z ∧ (∀ q, Z (X q) = q) ∧ ∀ x, X (Z x) = x := by
  have hd := hX.differentiable (by simp)
  have hmon' : ∀ q q', ‖q' - q‖ ^ 2 / 2 ≤ ⟪X q' - X q, q' - q⟫ := by
    intro q q'
    have h1 := mono_of_fderiv hd (c := 1 / 2) (fun q d ↦ by linarith [hmon q d]) q q'
    linarith
  have hanti : AntilipschitzWith 2 X := by
    refine AntilipschitzWith.of_le_mul_dist fun q q' ↦ ?_
    rw [dist_eq_norm, dist_eq_norm]
    have h1 := (hmon' q' q).trans (real_inner_le_norm _ _)
    rcases eq_or_lt_of_le (norm_nonneg (q - q')) with h0 | h0
    · rw [← h0]; positivity
    · push_cast
      nlinarith
  have hinj : ∀ q d, fderiv ℝ X q d = 0 → d = 0 := by
    intro q d h0
    have h1 := hmon q d
    rw [h0, inner_zero_left] at h1
    have : ‖d‖ ^ 2 = 0 := le_antisymm (by linarith) (by positivity)
    simpa using this
  have hdet : ∀ q, (fderiv ℝ X q).det ≠ 0 := by
    intro q h0
    obtain ⟨d, hd0, hd1⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
      (LinearMap.bot_lt_ker_of_det_eq_zero (f := (fderiv ℝ X q : ℝ² →ₗ[ℝ] ℝ²)) h0).ne'
    exact hd1 (hinj q d hd0)
  let A : ℝ² → ℝ² ≃L[ℝ] ℝ² := fun q ↦ (fderiv ℝ X q).toContinuousLinearEquivOfDetNeZero (hdet q)
  have hA : ∀ q, HasFDerivAt X (A q : ℝ² →L[ℝ] ℝ²) q := fun q ↦ by
    simpa [A] using (hd q).hasFDerivAt
  have hopen : IsOpenMap X := by
    refine isOpenMap_iff_nhds_le.2 fun q ↦ ?_
    have h1 : HasStrictFDerivAt X (A q : ℝ² →L[ℝ] ℝ²) q :=
      hX.contDiffAt.hasStrictFDerivAt (hA q) (by simp)
    exact h1.map_nhds_eq_of_equiv.ge
  have hlip : LipschitzWith C.toNNReal X := lipschitzWith_of_nnNorm_fderiv_le hd fun q ↦ by
    rw [← NNReal.coe_le_coe, coe_nnNorm]
    exact (hC q).trans (Real.le_coe_toNNReal C)
  have hclosed : IsClosed (range X) :=
    (hanti.isClosedEmbedding hlip.uniformContinuous).isClosed_range
  have hsurj : Function.Surjective X := range_eq_univ.1
    (IsClopen.eq_univ ⟨hclosed, hopen.isOpen_range⟩ (range_nonempty X))
  let Φ : ℝ² ≃ₜ ℝ² := (Equiv.ofBijective X ⟨hanti.injective, hsurj⟩).toHomeomorphOfContinuousOpen
    hX.continuous hopen
  exact ⟨Φ.symm, Φ.contDiff_symm hA hX, Φ.symm_apply_apply, Φ.apply_symm_apply⟩

end Confinement
