/-
Copyright (c) 2026 Sergio Conti, Francesco Maggi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sergio Conti, Francesco Maggi
-/
import Confinement.Statement
import Mathlib.Analysis.Calculus.Rademacher
import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.MeasureTheory.Measure.Hausdorff

/-!
# Strongly monotone Lipschitz maps of the plane

A Lipschitz map `X : ℝ² → ℝ²` with `(X(p) - X(q)) · (p - q) ≥ |p - q|² / 2` is a homeomorphism,
with inverse `Z` of Lipschitz constant `2` (`exists_lipschitz_inverse`). We prove the change of
variables (`BiLip.integral_eq`, `BiLip.volume_image_le`) and the formula for the gradient of
`Y ∘ Z` (`BiLip.hasFDerivAt_comp`).
-/

open MeasureTheory Set Filter Topology Metric
open scoped ENNReal NNReal RealInnerProductSpace

namespace Confinement

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)

/-- A Lipschitz map changes areas at most by the square of its Lipschitz constant. -/
theorem volume_image_lipschitz {X : ℝ² → ℝ²} {K : ℝ≥0} (hX : LipschitzWith K X) (S : Set ℝ²) :
    volume (X '' S) ≤ (K : ℝ≥0∞) ^ 2 * volume S := by
  have h2 : ((Module.finrank ℝ ℝ² : ℕ) : ℝ) = 2 := by simp
  have hH : (μH[2] : Measure ℝ²).IsAddHaarMeasure := by
    rw [← h2]
    infer_instance
  have h1 := hX.hausdorffMeasure_image_le (d := 2) (by norm_num) S
  obtain ⟨k, hk⟩ : ∃ k : ℝ≥0, (volume : Measure ℝ²) = k • (μH[2] : Measure ℝ²) :=
    ⟨_, Measure.isAddLeftInvariant_eq_smul (volume : Measure ℝ²) (μH[2] : Measure ℝ²)⟩
  rw [hk, _root_.smul_apply, _root_.smul_apply, ENNReal.smul_def, ENNReal.smul_def, smul_eq_mul,
    smul_eq_mul]
  rw [ENNReal.rpow_two] at h1
  calc (k : ℝ≥0∞) * μH[2] (X '' S) ≤ k * ((K : ℝ≥0∞) ^ 2 * μH[2] S) := by gcongr
    _ = _ := by ring

/-- `X` is Lipschitz and strongly monotone, and `Z` is its inverse. -/
structure BiLip (K : ℝ≥0) (X Z : ℝ² → ℝ²) : Prop where
  lip : LipschitzWith K X
  lip' : LipschitzWith 2 Z
  left : ∀ q, Z (X q) = q
  right : ∀ x, X (Z x) = x

/-- Strongly monotone Lipschitz maps are invertible. -/
theorem exists_lipschitz_inverse {X : ℝ² → ℝ²} {K : ℝ≥0} (hX : LipschitzWith K X)
    (hm : ∀ p q, ‖q - p‖ ^ 2 / 2 ≤ ⟪X q - X p, q - p⟫) : ∃ Z, BiLip K X Z := by
  have hanti : ∀ p q, ‖q - p‖ ≤ 2 * ‖X q - X p‖ := fun p q ↦ by
    have h1 := (hm p q).trans (real_inner_le_norm _ _)
    rcases eq_or_lt_of_le (norm_nonneg (q - p)) with h0 | h0
    · rw [← h0]; positivity
    · nlinarith
  have hsurj : Function.Surjective X := fun y ↦ by
    -- the map `q ↦ q - t (X(q) - y)` is a contraction for small `t`
    set k : ℝ := (K : ℝ) ^ 2 + 1
    have hk : 1 ≤ k := by simp only [k]; nlinarith [sq_nonneg (K : ℝ)]
    set t : ℝ := 1 / (2 * k)
    have ht : 0 < t := by positivity
    have htk : t * k = 1 / 2 := by simp only [t]; field_simp
    have ht1 : t ≤ 1 / 2 := by nlinarith
    let T : ℝ² → ℝ² := fun q ↦ q - t • (X q - y)
    let c : ℝ≥0 := ⟨√(1 - t / 2), Real.sqrt_nonneg _⟩
    have hc : c < 1 := by
      rw [← NNReal.coe_lt_coe]
      change √(1 - t / 2) < 1
      rw [Real.sqrt_lt' one_pos]
      linarith
    have hT : ContractingWith c T := by
      refine ⟨hc, LipschitzWith.of_dist_le_mul fun p q ↦ ?_⟩
      rw [dist_eq_norm, dist_eq_norm]
      change _ ≤ √(1 - t / 2) * _
      have e1 : T p - T q = (p - q) - t • (X p - X q) := by
        simp only [T]
        module
      have h1 := hm q p
      have h2 := hX.dist_le_mul p q
      rw [dist_eq_norm, dist_eq_norm] at h2
      have h3 : ‖X p - X q‖ ^ 2 ≤ k * ‖p - q‖ ^ 2 := by
        have := pow_le_pow_left₀ (norm_nonneg _) h2 2
        simp only [k]
        nlinarith [sq_nonneg ‖p - q‖]
      refine (sq_le_sq₀ (norm_nonneg _) (by positivity)).1 ?_
      rw [mul_pow, Real.sq_sqrt (by linarith), e1, norm_sub_sq_real, norm_smul, inner_smul_right,
        real_inner_comm, mul_pow, Real.norm_eq_abs, sq_abs]
      have h4 : t ^ 2 * ‖X p - X q‖ ^ 2 ≤ t / 2 * ‖p - q‖ ^ 2 := by
        calc _ ≤ t ^ 2 * (k * ‖p - q‖ ^ 2) := by gcongr
          _ = t * (t * k) * ‖p - q‖ ^ 2 := by ring
          _ = _ := by rw [htk]; ring
      nlinarith
    refine ⟨hT.fixedPoint T, ?_⟩
    have h1 : T (hT.fixedPoint T) = hT.fixedPoint T := hT.fixedPoint_isFixedPt
    have h2 : t • (X (hT.fixedPoint T) - y) = 0 := by simpa [T] using h1
    exact sub_eq_zero.1 ((smul_eq_zero.1 h2).resolve_left ht.ne')
  have hinj : Function.Injective X := fun p q h ↦ by
    have := hanti p q
    rw [h, sub_self, norm_zero, mul_zero] at this
    exact (sub_eq_zero.1 (norm_le_zero_iff.1 this)).symm
  obtain ⟨Z, hZ⟩ := hsurj.hasRightInverse
  refine ⟨Z, hX, LipschitzWith.of_dist_le_mul fun x y ↦ ?_, fun q ↦ hinj (hZ _), hZ⟩
  have := hanti (Z y) (Z x)
  rw [hZ, hZ] at this
  rw [dist_eq_norm, dist_eq_norm]
  exact this

namespace BiLip

variable {K : ℝ≥0} {X Z : ℝ² → ℝ²}

lemma volume_image_le (h : BiLip K X Z) (S : Set ℝ²) :
    volume (Z ⁻¹' S) ≤ (K : ℝ≥0∞) ^ 2 * volume S := by
  refine (measure_mono fun x hx ↦ ?_).trans (volume_image_lipschitz h.lip S)
  exact ⟨Z x, hx, h.right x⟩

lemma ae_comp (h : BiLip K X Z) {p : ℝ² → Prop} (hp : ∀ᵐ q, p q) : ∀ᵐ x, p (Z x) := by
  rw [ae_iff] at hp ⊢
  have := h.volume_image_le {q | ¬ p q}
  rw [hp, mul_zero] at this
  exact le_antisymm this zero_le

/-- The homeomorphism. -/
def homeo (h : BiLip K X Z) : ℝ² ≃ₜ ℝ² where
  toFun := X
  invFun := Z
  left_inv := h.left
  right_inv := h.right
  continuous_toFun := h.lip.continuous
  continuous_invFun := h.lip'.continuous

section Change

variable {D : Set ℝ²} {X' : ℝ² → ℝ² →L[ℝ] ℝ²}

private lemma ae_mem_image (h : BiLip K X Z) (hD : ∀ᵐ q, q ∈ D) : ∀ᵐ x, x ∈ X '' D := by
  filter_upwards [h.ae_comp hD] with x hx using ⟨Z x, hx, h.right x⟩

/-- The change of variables `x = X(q)`. -/
theorem integral_eq (h : BiLip K X Z) (hDm : MeasurableSet D) (hD : ∀ᵐ q, q ∈ D)
    (hX : ∀ q ∈ D, HasFDerivAt X (X' q) q) (g : ℝ² → ℝ) :
    ∫ x, g x = ∫ q, |(X' q).det| * g (X q) := by
  have h1 := integral_image_eq_integral_abs_det_fderiv_smul volume hDm
    (fun q hq ↦ (hX q hq).hasFDerivWithinAt) (h.homeo.injective.injOn (s := D)) g
  rw [Measure.restrict_eq_self_of_ae_mem (h.ae_mem_image hD),
    Measure.restrict_eq_self_of_ae_mem hD] at h1
  exact h1

theorem integrableOn_iff (h : BiLip K X Z) (hDm : MeasurableSet D) (hD : ∀ᵐ q, q ∈ D)
    (hX : ∀ q ∈ D, HasFDerivAt X (X' q) q) {S : Set ℝ²} (hS : MeasurableSet S) (g : ℝ² → ℝ) :
    IntegrableOn g (Z ⁻¹' S) ↔ IntegrableOn (fun q ↦ |(X' q).det| * g (X q)) S := by
  have h1 := integrableOn_image_iff_integrableOn_abs_det_fderiv_smul volume (hS.inter hDm)
    (fun q hq ↦ (hX q hq.2).hasFDerivWithinAt) (h.homeo.injective.injOn (s := S ∩ D)) g
  have e1 : (X '' (S ∩ D) : Set ℝ²) =ᵐ[volume] Z ⁻¹' S := by
    filter_upwards [h.ae_comp hD] with x hx
    refine ⟨?_, fun h2 ↦ ⟨Z x, ⟨h2, hx⟩, h.right x⟩⟩
    rintro ⟨q, hq, rfl⟩
    change Z (X q) ∈ S
    rw [h.left]
    exact hq.1
  have e2 : (S ∩ D : Set ℝ²) =ᵐ[volume] S := by
    filter_upwards [hD] with q hq
    exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, hq⟩⟩
  rw [integrableOn_congr_set_ae e1] at h1
  exact h1.trans (integrableOn_congr_set_ae e2)

/-- The derivative of the inverse, applied to the derivative of `X`. -/
theorem hasFDerivAt_comp {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (h : BiLip K X Z)
    {Y : ℝ² → E} {q : ℝ²} {A : ℝ² →L[ℝ] ℝ²} {B : ℝ² →L[ℝ] E} (hA : HasFDerivAt X A q)
    (hB : HasFDerivAt Y B q) (hdet : A.det ≠ 0) :
    ∀ d, fderiv ℝ (Y ∘ Z) (X q) (A d) = B d := by
  let A' := A.toContinuousLinearEquivOfDetNeZero hdet
  have h1 : HasFDerivAt X (A' : ℝ² →L[ℝ] ℝ²) (Z (X q)) := by
    rw [h.left]
    simpa [A'] using hA
  have h2 := HasFDerivAt.of_local_left_inverse h.lip'.continuous.continuousAt h1
    (.of_forall h.right)
  have h3 : HasFDerivAt Y B (Z (X q)) := by rwa [h.left]
  intro d
  rw [(h3.comp (X q) h2).fderiv]
  have h4 : A'.symm (A d) = d := A'.symm_apply_apply d
  change B (A'.symm (A d)) = B d
  rw [h4]

end Change

end BiLip

end Confinement
