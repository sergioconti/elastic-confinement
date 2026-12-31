/-
Copyright (c) 2026 Sergio Conti, Francesco Maggi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sergio Conti, Francesco Maggi
-/
import Confinement.Reduction.Energy

/-!
# Compression in the von Kármán theory

Theorem 1.3 of [CM] implies the result on compression, `VonKarmanCompression`, which is not in [CM].
-/

open MeasureTheory Set Metric Real
open scoped ENNReal ContDiff RealInnerProductSpace

namespace Confinement

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)

set_option linter.flexible false in
/-- A positive definite matrix is `LᵀL` with `L` invertible. -/
private lemma exists_factor {M : Matrix (Fin 2) (Fin 2) ℝ} (hM : M.PosDef) :
    ∃ L : ℝ² →L[ℝ] ℝ², L.det ≠ 0 ∧ ∀ q, L.adjoint (L q) = M.toEuclideanLin q := by
  -- the Cholesky decomposition
  obtain ⟨B, hB⟩ : ∃ B : Matrix (Fin 2) (Fin 2) ℝ, M = B.conjTranspose * B := by
    have h0 : 0 < M 0 0 := hM.diag_pos
    have h1 : 0 < M.det := hM.det_pos
    have h2 : M 1 0 = M 0 1 := by simpa using (hM.isHermitian.apply 0 1)
    rw [Matrix.det_fin_two, h2] at h1
    have h3 : 0 ≤ M 1 1 - M 0 1 ^ 2 / M 0 0 := by
      rw [sub_nonneg, div_le_iff₀ h0]
      linarith
    have h4 := Real.sq_sqrt h0.le
    have h5 := Real.sq_sqrt h3
    have h6 : √(M 0 0) ≠ 0 := (Real.sqrt_pos.2 h0).ne'
    refine ⟨!![√(M 0 0), M 0 1 / √(M 0 0); 0, √(M 1 1 - M 0 1 ^ 2 / M 0 0)], ?_⟩
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two, h2]
    · field_simp
      exact h4.symm
    · field_simp
    · field_simp
    · have h7 : M 0 1 / √(M 0 0) * (M 0 1 / √(M 0 0)) = M 0 1 ^ 2 / M 0 0 := by
        rw [div_mul_div_comm, ← sq, ← sq, h4]
      rw [h7, ← sq, h5]
      ring
  refine ⟨(Matrix.toEuclideanLin B).toContinuousLinearMap, ?_, fun q ↦ ?_⟩
  · have h1 : M.det ≠ 0 := hM.det_pos.ne'
    have h2 : B.det ≠ 0 := fun h ↦ h1 (by rw [hB, Matrix.det_mul, h, mul_zero])
    have h3 : LinearMap.det (Matrix.toEuclideanLin B) = B.det :=
      LinearMap.det_toLin (PiLp.basisFun 2 ℝ (Fin 2)) B
    simpa [ContinuousLinearMap.det, h3] using h2
  · refine ext_inner_right ℝ fun z ↦ ?_
    rw [ContinuousLinearMap.adjoint_inner_left]
    change ⟪Matrix.toEuclideanLin B q, Matrix.toEuclideanLin B z⟫ = _
    rw [← LinearMap.adjoint_inner_left, ← Matrix.toEuclideanLin_conjTranspose_eq_adjoint, hB]
    congr 1
    ext i
    simp [Matrix.toLpLin_apply]

/-- The integrand of the energy of the rescaled pair. -/
private lemma integrand_le {C σ : ℝ} {f : ℝ² → ℝ} {v : ℝ² → ℝ²} (h : IsSmoothPair C σ 1 f v)
    (L : ℝ² →L[ℝ] ℝ²) {l : ℝ} (hl : 0 < l) (x : ℝ²) :
    (∑ i, ∑ j, (fderiv ℝ (fun x ↦ -(1 / 2 : ℝ) • L.adjoint (l • v (l⁻¹ • L x))) x (e i) j +
        fderiv ℝ (fun x ↦ -(1 / 2 : ℝ) • L.adjoint (l • v (l⁻¹ • L x))) x (e j) i +
        fderiv ℝ (fun x ↦ l • f (l⁻¹ • L x)) x (e i) *
          fderiv ℝ (fun x ↦ l • f (l⁻¹ • L x)) x (e j)) ^ 2) +
      (σ * l) ^ 2 * ∑ i, ∑ j,
        fderiv ℝ (fderiv ℝ fun x ↦ l • f (l⁻¹ • L x)) x (e i) (e j) ^ 2 ≤
    4 * ‖L‖ ^ 4 * ((∑ i, ∑ j, defect f v (l⁻¹ • L x) i j ^ 2) +
      σ ^ 2 * hessSq f v (l⁻¹ • L x)) := by
  set y := l⁻¹ • L x
  have hdf := h.smooth_f.differentiable (by simp)
  have hdv := h.smooth_v.differentiable (by simp)
  have hne : ∀ i : Fin 2, ‖L (e i)‖ ≤ ‖L‖ := fun i ↦ (L.le_opNorm _).trans (by simp [e])
  have hw : ∀ i j : Fin 2,
      fderiv ℝ (fun x ↦ -(1 / 2 : ℝ) • L.adjoint (l • v (l⁻¹ • L x))) x (e i) j =
      -(1 / 2) * ⟪fderiv ℝ v y (L (e i)), L (e j)⟫ := by
    intro i j
    have h1 : DifferentiableAt ℝ (fun x ↦ l • v (l⁻¹ • L x)) x :=
      ((hdv _).comp x ((L.differentiable x).const_smul l⁻¹)).const_smul l
    have h2 := (((L.adjoint).hasFDerivAt.comp x h1.hasFDerivAt).const_smul (-(1 / 2 : ℝ))).fderiv
    have h3 := congrArg (fun T ↦ T (e i)) h2
    have h4 := congrArg (fun z : ℝ² ↦ z j) h3
    refine h4.trans ?_
    rw [fderiv_rescale hdv L hl.ne']
    rw [← ContinuousLinearMap.adjoint_inner_left]
    simp [e, y, PiLp.inner_apply]
  have hstr : ∀ i j : Fin 2,
      fderiv ℝ (fun x ↦ -(1 / 2 : ℝ) • L.adjoint (l • v (l⁻¹ • L x))) x (e i) j +
        fderiv ℝ (fun x ↦ -(1 / 2 : ℝ) • L.adjoint (l • v (l⁻¹ • L x))) x (e j) i +
        fderiv ℝ (fun x ↦ l • f (l⁻¹ • L x)) x (e i) *
          fderiv ℝ (fun x ↦ l • f (l⁻¹ • L x)) x (e j) =
      -∑ k, ∑ m, L (e i) k * L (e j) m * defect f v y k m := by
    intro i j
    rw [hw, hw, fderiv_rescale hdf L hl.ne']
    simp only [ContinuousLinearMap.comp_apply]
    change _ + fderiv ℝ f y (L (e i)) * fderiv ℝ f y (L (e j)) = _
    generalize L (e i) = a
    generalize L (e j) = b
    rw [clm_basis (fderiv ℝ v y) a, clm_basis (fderiv ℝ v y) b, clm_basis (fderiv ℝ f y) a,
      clm_basis (fderiv ℝ f y) b]
    simp only [Fin.sum_univ_two, PiLp.inner_apply, defect, RCLike.inner_apply, conj_trivial,
      PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    ring
  have hhess : ∀ i j : Fin 2, fderiv ℝ (fderiv ℝ fun x ↦ l • f (l⁻¹ • L x)) x (e i) (e j) =
      l⁻¹ * ∑ k, ∑ m, L (e i) k * L (e j) m * fderiv ℝ (fderiv ℝ f) y (e k) (e m) := by
    intro i j
    rw [fderiv_fderiv_rescale h.smooth_f L hl.ne', smul_eq_mul]
    change _ * fderiv ℝ (fderiv ℝ f) y (L (e i)) (L (e j)) = _
    rw [bilin_basis]
    simp only [smul_eq_mul]
  have hL4 : ∀ i j : Fin 2, ‖L (e i)‖ ^ 2 * ‖L (e j)‖ ^ 2 ≤ ‖L‖ ^ 4 := fun i j ↦ by
    calc _ ≤ ‖L‖ ^ 2 * ‖L‖ ^ 2 := by gcongr <;> exact hne _
      _ = _ := by ring
  have b1 : ∀ i j : Fin 2, (-∑ k, ∑ m, L (e i) k * L (e j) m * defect f v y k m) ^ 2 ≤
      ‖L‖ ^ 4 * ∑ k, ∑ m, defect f v y k m ^ 2 := fun i j ↦ by
    rw [neg_sq]
    exact (sq_bilin_le _ _ _).trans (by gcongr; exact hL4 i j)
  have b2 : ∀ i j : Fin 2, (σ * l) ^ 2 * (l⁻¹ * ∑ k, ∑ m, L (e i) k * L (e j) m *
      fderiv ℝ (fderiv ℝ f) y (e k) (e m)) ^ 2 ≤ σ ^ 2 * (‖L‖ ^ 4 * hessSq f v y) := fun i j ↦ by
    have h1 := sq_bilin_le (L (e i)) (L (e j)) fun k m ↦ fderiv ℝ (fderiv ℝ f) y (e k) (e m)
    have h2 : ∑ k, ∑ m, fderiv ℝ (fderiv ℝ f) y (e k) (e m) ^ 2 ≤ hessSq f v y :=
      le_add_of_nonneg_right (by positivity)
    calc _ = σ ^ 2 * (∑ k, ∑ m, L (e i) k * L (e j) m *
          fderiv ℝ (fderiv ℝ f) y (e k) (e m)) ^ 2 := by field_simp
      _ ≤ σ ^ 2 * (‖L (e i)‖ ^ 2 * ‖L (e j)‖ ^ 2 *
          ∑ k, ∑ m, fderiv ℝ (fderiv ℝ f) y (e k) (e m) ^ 2) := by gcongr
      _ ≤ _ := by gcongr; exact hL4 i j
  simp_rw [hstr, hhess]
  simp only [Fin.sum_univ_two] at b1 b2 ⊢
  linarith [b1 0 0, b1 0 1, b1 1 0, b1 1 1, b2 0 0, b2 0 1, b2 1 0, b2 1 1]

private lemma energy_const (h : ℝ) (A : ℝ² →L[ℝ] ℝ²) :
    0 ≤ vonKarmanEnergy h (fun q ↦ A q) (fun _ ↦ 0) ∧
      vonKarmanEnergy h (fun q ↦ A q) (fun _ ↦ 0) =
        vonKarmanEnergy 0 (fun q ↦ A q) (fun _ ↦ 0) := by
  simp only [vonKarmanEnergy_eq]
  refine ⟨integral_nonneg fun x ↦ by positivity, ?_⟩
  simp

theorem vonKarmanCompression_of_solution (hsol : VonKarmanSolution) : VonKarmanCompression := by
  intro M hM
  obtain ⟨L, hL, hLM⟩ := exists_factor hM
  obtain ⟨C, hC, hpair⟩ := exists_smooth_pair hsol
  obtain ⟨c, hc, hint⟩ := exists_lintegral_pair_le L hL C hC
  -- the ratio between the period and `ε`
  set a : ℝ := (1 + ‖L‖ * C + C)⁻¹ with ha
  have ha0 : 0 < a := by positivity
  have ha1 : a ≤ 1 := inv_le_one_of_one_le₀ (by have : 0 ≤ ‖L‖ * C := by positivity
                                                linarith)
  have haC : a * (‖L‖ * C + C) ≤ 1 := by
    rw [ha, inv_mul_le_one₀ (by positivity)]
    linarith
  let A : ℝ² →L[ℝ] ℝ² := -(1 / 2 : ℝ) • (M.toEuclideanLin).toContinuousLinearMap
  set E₀ := vonKarmanEnergy 0 (fun q ↦ A q) (fun _ ↦ 0)
  have hE₀ : 0 ≤ E₀ := (energy_const 0 A).1
  refine ⟨(4 * ‖L‖ ^ 4 * c + E₀) / a ^ 2, fun h ε hh hhε hε ↦ ?_⟩
  have hε0 : 0 < ε := hh.trans_le hhε
  have hlog : 0 ≤ log (ε / h) := log_nonneg ((one_le_div hh).2 hhε)
  rcases le_or_gt h (a * ε) with hle | hgt
  · -- the rescaled pair
    set l := a * ε with hl
    have hl0 : 0 < l := by positivity
    have hl1 : l ≤ 1 := by nlinarith
    set σ := h / l with hσ
    have hσ0 : 0 < σ := by positivity
    have hσ1 : σ ≤ 1 := (div_le_one hl0).2 hle
    have hσl : σ * l = h := div_mul_cancel₀ _ hl0.ne'
    obtain ⟨f, v, hp⟩ := hpair σ hσ0 hσ1
    refine ⟨fun x ↦ -(1 / 2 : ℝ) • L.adjoint (l • v (l⁻¹ • L x)), fun x ↦ l • f (l⁻¹ • L x),
      ?_, ?_, fun q ↦ ?_, ?_⟩
    · have := hp.smooth_v
      fun_prop
    · have := hp.smooth_f
      fun_prop
    · have h1 : -(1 / 2 : ℝ) • L.adjoint (l • v (l⁻¹ • L q)) + (1 / 2 : ℝ) • M.toEuclideanLin q =
          -(1 / 2 : ℝ) • l • L.adjoint (v (l⁻¹ • L q) - l⁻¹ • L q) := by
        rw [← hLM, map_sub, map_smul, map_smul, smul_sub, smul_smul l l⁻¹, mul_inv_cancel₀ hl0.ne',
          one_smul]
        module
      have h2 : ‖L.adjoint (v (l⁻¹ • L q) - l⁻¹ • L q)‖ ≤ ‖L‖ * C := by
        refine (L.adjoint.le_opNorm _).trans ?_
        rw [LinearIsometryEquiv.norm_map]
        gcongr
        simpa using hp.bdd_v (l⁻¹ • L q)
      simp only
      rw [h1, norm_smul, norm_smul, smul_eq_mul, abs_mul, Real.norm_eq_abs, Real.norm_eq_abs,
        abs_of_pos hl0]
      have h3 : |(-(1 / 2) : ℝ)| = 1 / 2 := by norm_num
      rw [h3]
      calc _ ≤ 1 / 2 * (l * (‖L‖ * C)) + l * C := by gcongr; exact hp.bdd_f _
        _ ≤ l * (‖L‖ * C + C) := by
            have : 0 ≤ l * (‖L‖ * C) := by positivity
            linarith
        _ = ε * (a * (‖L‖ * C + C)) := by rw [hl]; ring
        _ ≤ ε := mul_le_of_le_one_right hε0.le haC
    · have hlogσ : log (1 / σ) ≤ log (ε / h) := by
        have : 1 / σ = a * ε / h := by rw [hσ, hl]; field_simp
        rw [this]
        refine log_le_log (by positivity) ?_
        gcongr
        exact mul_le_of_le_one_left hε0.le ha1
      have hσ2 : σ ^ 2 = h ^ 2 / (a ^ 2 * ε ^ 2) := by rw [hσ, hl]; field_simp
      have hlogσ0 : 0 ≤ log (1 / σ) := log_nonneg (one_le_one_div hσ0 hσ1)
      calc _ ≤ 4 * ‖L‖ ^ 4 * (c * (σ ^ 2 * (1 + log (1 / σ)))) := by
            rw [vonKarmanEnergy_eq]
            refine integral_le_of_lintegral_le (by positivity) (fun x ↦ by positivity) ?_
            calc _ ≤ ∫⁻ x in ball (0 : ℝ²) 1, ENNReal.ofReal (4 * ‖L‖ ^ 4) * ENNReal.ofReal
                  ((∑ i, ∑ j, defect f v (l⁻¹ • L x) i j ^ 2) +
                    σ ^ 2 * hessSq f v (l⁻¹ • L x)) := by
                  refine lintegral_mono fun x ↦ ?_
                  rw [← ENNReal.ofReal_mul (by positivity), ← hσl]
                  exact ENNReal.ofReal_le_ofReal (integrand_le hp L hl0 x)
              _ ≤ _ := by
                  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
                    ENNReal.ofReal_mul (p := 4 * ‖L‖ ^ 4) (by positivity)]
                  gcongr
                  exact hint σ l hσ0 hσ1 hl0 hl1 f v hp
        _ ≤ (4 * ‖L‖ ^ 4 * c + E₀) * (σ ^ 2 * (1 + log (ε / h))) := by
            have e1 : σ ^ 2 * (1 + log (1 / σ)) ≤ σ ^ 2 * (1 + log (ε / h)) := by gcongr
            have e2 : 0 ≤ E₀ * (σ ^ 2 * (1 + log (ε / h))) := by positivity
            calc _ = 4 * ‖L‖ ^ 4 * c * (σ ^ 2 * (1 + log (1 / σ))) := by ring
              _ ≤ 4 * ‖L‖ ^ 4 * c * (σ ^ 2 * (1 + log (ε / h))) := by gcongr
              _ ≤ _ := by linarith
        _ = _ := by rw [hσ2]; field_simp
  · -- the linear map
    refine ⟨fun q ↦ A q, fun _ ↦ 0, A.contDiff, contDiff_const, fun q ↦ ?_, ?_⟩
    · have : A q + (1 / 2 : ℝ) • M.toEuclideanLin q = 0 := by
        simp [A]
      rw [this]
      simpa using hε0.le
    · rw [(energy_const h A).2]
      have e1 : 1 ≤ h ^ 2 / (a ^ 2 * ε ^ 2) := by
        rw [one_le_div (by positivity), ← mul_pow]
        exact pow_le_pow_left₀ (by positivity) hgt.le 2
      have e2 : 0 ≤ 4 * ‖L‖ ^ 4 * c := by positivity
      calc E₀ ≤ (4 * ‖L‖ ^ 4 * c + E₀) * 1 := by linarith
        _ ≤ (4 * ‖L‖ ^ 4 * c + E₀) * (h ^ 2 / (a ^ 2 * ε ^ 2) * (1 + log (ε / h))) := by
            gcongr
            exact one_le_mul_of_one_le_of_one_le e1 (by linarith)
        _ = _ := by field_simp

end Confinement
