/-
Copyright (c) 2026 Sergio Conti, Francesco Maggi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sergio Conti, Francesco Maggi
-/
import Confinement.Tools.BiLipschitz
import Confinement.Tools.BoundedSobolev

/-!
# Second derivatives under a bi-Lipschitz change of variables

* `BdSob.grad_V`: if `sym ∇V = z ⊗ z`, and `z` is bounded with weak derivatives in `L¹_loc`, then
  the same holds for `∇V`. This is the identity `∂ₖ∂ᵢVⱼ = ∂ₖSᵢⱼ + ∂ᵢSₖⱼ - ∂ⱼSₖᵢ` with `S = sym ∇V`.
* `BiLip.weak_comp`: the weak derivatives of `A ∘ X⁻¹`, for `X` bi-Lipschitz.
-/

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal ContDiff

namespace Confinement

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)

variable {N : ℝ² → ℝ}

private lemma integrable_bdd_mul {f ψ : ℝ² → ℝ} {K : ℝ} (hf : Measurable f) (hK : ∀ x, |f x| ≤ K)
    (hψ : Continuous ψ) (hs : HasCompactSupport ψ) : Integrable fun x ↦ f x * ψ x :=
  (hψ.integrable_of_hasCompactSupport hs).bdd_mul (c := K) hf.aestronglyMeasurable (.of_forall hK)

private lemma pd_pd_comm {φ : ℝ² → ℝ} (hφ : ContDiff ℝ (⊤ : ℕ∞) φ) (i k : Fin 2) (x : ℝ²) :
    fderiv ℝ (fun y ↦ fderiv ℝ φ y (e k)) x (e i) =
      fderiv ℝ (fun y ↦ fderiv ℝ φ y (e i)) x (e k) := by
  have hd : DifferentiableAt ℝ (fderiv ℝ φ) x :=
    (hφ.fderiv_right (m := 1) (by simp)).differentiable (by simp) x
  have h1 : ∀ a b : ℝ², fderiv ℝ (fun y ↦ fderiv ℝ φ y a) x b = fderiv ℝ (fderiv ℝ φ) x b a :=
    fun a b ↦ by
      rw [fderiv_clm_apply hd (differentiableAt_const a)]
      simp
  rw [h1, h1]
  exact (hφ.contDiffAt.isSymmSndFDerivAt (by simp)).eq _ _

/-- The gradient of `V` is controlled by its symmetric part. -/
theorem BdSob.grad_V (hN : LocallyIntegrable N) {V : Fin 2 → ℝ² → ℝ} {W : Fin 2 → Fin 2 → ℝ² → ℝ}
    {K : ℝ} (hW : ∀ i j, Measurable (W i j)) (hK : ∀ i j x, |W i j x| ≤ K)
    (hV : ∀ i j, HasWeakPartialDeriv i (W i j) (V j) univ) {z : Fin 2 → ℝ² → ℝ}
    {H : Fin 2 → Fin 2 → ℝ² → ℝ} (hz : ∀ i, BdSob N (z i) (H i))
    (heq : ∀ i j, ∀ᵐ x, W i j x + W j i x = 2 * (z i x * z j x)) (i j : Fin 2) :
    ∃ h, BdSob N (W i j) h := by
  let E : Fin 2 → Fin 2 → Fin 2 → ℝ² → ℝ := fun k i j x ↦ H i k x * z j x + H j k x * z i x
  have hm : ∀ i j, BdSob N (fun x ↦ z i x * z j x) fun k ↦ E k i j := fun i j ↦
    (hz i).mul hN (hz j)
  choose C hC hb using fun i j ↦ (hm i j).bdd'
  refine ⟨fun k x ↦ E k i j x + E i k j x - E j k i x, hW i j, ⟨K, hK i j⟩,
    fun k ↦ (((hm i j).meas' k).add ((hm k j).meas' i)).sub ((hm k i).meas' j),
    ⟨C i j + (C 0 j + C 1 j) + (C 0 i + C 1 i), ?_, fun k x ↦ ?_⟩, fun k φ h1 h2 h3 ↦ ?_⟩
  · linarith [hC i j, hC 0 j, hC 1 j, hC 0 i, hC 1 i]
  · have hN0 : ∀ i j, 0 ≤ C i j * N x := fun i j ↦ (abs_nonneg _).trans (hb i j 0 x)
    have e1 : ∀ j, C k j * N x ≤ C 0 j * N x + C 1 j * N x := fun j ↦ by
      fin_cases k
      · exact le_add_of_nonneg_right (hN0 1 j)
      · exact le_add_of_nonneg_left (hN0 0 j)
    have h1 := hb i j k x
    have h2 := (hb k j i x).trans (e1 j)
    have h3 := (hb k i j x).trans (e1 i)
    refine (abs_sub _ _).trans ?_
    have h4 := abs_add_le (E k i j x) (E i k j x)
    linarith
  · have cφ : ∀ k, ContDiff ℝ (⊤ : ℕ∞) fun x ↦ fderiv ℝ φ x (e k) := fun k ↦
      (h1.fderiv_right (by simp)).clm_apply contDiff_const
    have sφ : ∀ k : Fin 2, HasCompactSupport fun x ↦ fderiv ℝ φ x (e k) := fun k ↦
      h2.fderiv_apply (𝕜 := ℝ) _
    have iW : ∀ i j k, Integrable fun x ↦ W i j x * fderiv ℝ φ x (e k) := fun i j k ↦
      integrable_bdd_mul (hW i j) (hK i j) (cφ k).continuous (sφ k)
    have iE : ∀ k i j, Integrable fun x ↦ E k i j x * φ x := fun k i j ↦ by
      simpa only [smul_eq_mul, mul_comm] using
        ((hm i j).locInt' hN k).integrable_smul_left_of_hasCompactSupport h1.continuous h2
    have a1 : ∀ k i j, ∫ x, W i j x * fderiv ℝ φ x (e k) = ∫ x, W k j x * fderiv ℝ φ x (e i) := by
      intro k i j
      have e1 := hV i j _ (cφ k) (sφ k) (subset_univ _)
      have e2 := hV k j _ (cφ i) (sφ i) (subset_univ _)
      simp only [setIntegral_univ] at e1 e2
      have e3 : ∀ x, fderiv ℝ (fun y ↦ fderiv ℝ φ y (e k)) x (EuclideanSpace.single i 1) =
          fderiv ℝ (fun y ↦ fderiv ℝ φ y (e i)) x (EuclideanSpace.single k 1) := pd_pd_comm h1 i k
      simp only [e3] at e1
      linarith
    have a2 : ∀ k i j, (∫ x, W i j x * fderiv ℝ φ x (e k)) + ∫ x, W j i x * fderiv ℝ φ x (e k) =
        -(2 * ∫ x, E k i j x * φ x) := by
      intro k i j
      have e1 := (hm i j).weak k φ h1 h2 h3
      simp only [setIntegral_univ] at e1
      rw [← integral_add (iW i j k) (iW j i k), ← mul_neg, ← e1, ← integral_const_mul]
      refine integral_congr_ae ?_
      filter_upwards [heq i j] with x hx
      rw [← add_mul, hx]
      ring
    simp only [setIntegral_univ]
    have a3 : ∫ x, (E k i j x + E i k j x - E j k i x) * φ x =
        (∫ x, E k i j x * φ x) + (∫ x, E i k j x * φ x) - ∫ x, E j k i x * φ x := by
      have i1 : Integrable fun x ↦ E k i j x * φ x + E i k j x * φ x := (iE k i j).add (iE i k j)
      rw [← integral_add (iE k i j) (iE i k j), ← integral_sub i1 (iE j k i)]
      exact integral_congr_ae (.of_forall fun x ↦ by ring)
    rw [a3]
    have b1 := a2 k i j
    have b2 := a2 i k j
    have b3 := a2 j k i
    have c1 := a1 k i j
    have c2 := a1 k j i
    have c3 := a1 i j k
    change ∫ x, W i j x * fderiv ℝ φ x (e k) = _
    linarith

/-- The weak derivatives of `A ∘ X⁻¹`. Here `c / J` is the inverse of the matrix `∇X`, and `J` its
determinant. -/
theorem BiLip.weak_comp {K : ℝ≥0} {X Z : ℝ² → ℝ²} (h : BiLip K X Z) (hN : LocallyIntegrable N)
    (hN0 : ∀ x, 0 ≤ N x) {D : Set ℝ²} {X' : ℝ² → ℝ² →L[ℝ] ℝ²} (hDm : MeasurableSet D)
    (hD : ∀ᵐ q, q ∈ D) (hX : ∀ q ∈ D, HasFDerivAt X (X' q) q) {J : ℝ² → ℝ}
    {c : Fin 2 → Fin 2 → ℝ² → ℝ} (hJ : ∀ q ∈ D, |(X' q).det| = J q) (hJ0 : ∀ q, 0 < J q)
    (hc : ∀ q ∈ D, ∀ l (T : ℝ² →L[ℝ] ℝ), J q * T (e l) = ∑ k, c l k q * T (X' q (e k)))
    {A : ℝ² → ℝ} {l : Fin 2} {B : Fin 2 → Fin 2 → ℝ² → ℝ}
    (hA : ∀ k, BdSob N (fun q ↦ A q * c l k q) (B k)) :
    HasWeakPartialDeriv l (fun x ↦ (J (Z x))⁻¹ * ∑ k, B k k (Z x)) (fun x ↦ A (Z x)) univ := by
  intro φ h1 h2 _
  obtain ⟨L, hL⟩ := h1.lipschitzWith_of_hasCompactSupport h2 (by simp)
  have hψ : LipschitzWith (L * K) fun q ↦ φ (X q) := hL.comp h.lip
  have hψc : HasCompactSupport fun q ↦ φ (X q) := h2.comp_homeomorph h.homeo
  have hp := fun k ↦ (hA k).integral_lipschitz hN hN0 hψ hψc k
  simp only [setIntegral_univ]
  rw [h.integral_eq hDm hD hX fun x ↦ A (Z x) * fderiv ℝ φ x (EuclideanSpace.single l 1),
    h.integral_eq hDm hD hX fun x ↦ (J (Z x))⁻¹ * (∑ k, B k k (Z x)) * φ x]
  calc _ = ∫ q, ∑ k, A q * c l k q *
        fderiv ℝ (fun q ↦ φ (X q)) q (EuclideanSpace.single k 1) := by
        refine integral_congr_ae ?_
        filter_upwards [hD] with q hq
        have h3 : ∀ d, fderiv ℝ (fun q ↦ φ (X q)) q d = fderiv ℝ φ (X q) (X' q d) := fun d ↦ by
          have := (((h1.differentiable (by simp) (X q)).hasFDerivAt).comp q (hX q hq)).fderiv
          exact congrArg (fun T ↦ T d) this
        simp only [h3, h.left, hJ q hq]
        have h4 : J q * fderiv ℝ φ (X q) (EuclideanSpace.single l 1) =
          ∑ k, c l k q * fderiv ℝ φ (X q) (X' q (EuclideanSpace.single k 1)) :=
            hc q hq l (fderiv ℝ φ (X q))
        simp only [mul_assoc, ← Finset.mul_sum]
        rw [← h4]
        ring
    _ = ∑ k, -∫ q, B k k q * φ (X q) := by
        rw [integral_finsetSum _ fun k _ ↦ (hp k).1]
        exact Finset.sum_congr rfl fun k _ ↦ (hp k).2.2
    _ = _ := by
        rw [Finset.sum_neg_distrib, ← integral_finsetSum _ fun k _ ↦ (hp k).2.1]
        congr 1
        refine integral_congr_ae ?_
        filter_upwards [hD] with q hq
        have := (hJ0 q).ne'
        simp only [h.left, hJ q hq]
        rw [Finset.mul_sum, Finset.sum_mul, Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        field_simp

/-- Local integrability is preserved. -/
theorem BiLip.locInt_comp {K : ℝ≥0} {X Z : ℝ² → ℝ²} (h : BiLip K X Z) (hN : LocallyIntegrable N)
    {D : Set ℝ²} {X' : ℝ² → ℝ² →L[ℝ] ℝ²} (hDm : MeasurableSet D) (hD : ∀ᵐ q, q ∈ D)
    (hX : ∀ q ∈ D, HasFDerivAt X (X' q) q) {J : ℝ² → ℝ} (hJ : ∀ q ∈ D, |(X' q).det| = J q)
    (hJm : Measurable J) {M : ℝ} (hM : ∀ q, |J q| ≤ M) : LocallyIntegrable fun x ↦ N (Z x) := by
  rw [locallyIntegrable_iff]
  intro k hk
  have hk' : IsCompact (Z '' k) := hk.image h.lip'.continuous
  refine ((h.integrableOn_iff hDm hD hX hk'.measurableSet fun x ↦ N (Z x)).2 ?_).mono_set
    (subset_preimage_image Z k)
  have h1 : Integrable (fun q ↦ J q * N q) (volume.restrict (Z '' k)) :=
    (hN.integrableOn_isCompact hk').bdd_mul (c := M) hJm.aestronglyMeasurable (.of_forall hM)
  refine h1.congr (ae_restrict_of_ae ?_)
  filter_upwards [hD] with q hq
  rw [h.left, hJ q hq]

end Confinement
