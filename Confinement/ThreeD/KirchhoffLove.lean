/-
Copyright (c) 2026 Sergio Conti, Francesco Maggi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sergio Conti, Francesco Maggi
-/
import Confinement.Reduction.Free
import Confinement.ThreeD.Rotation
import Sobolev.ThicknessAverage

/-!
# The Kirchhoff-Love ansatz

[CM], (2.16). For `u : ℝ² → ℝ³` we take `ψ(z', z₂) = u(z') + z₂ n(z')` with the normal vector
`n = ∂₁u × ∂₂u`. We do not normalize `n`. If the metric of `u` is close to the identity then `|n|`
is close to one, and `ψ` is smooth without further assumptions. We estimate `dist²(Dψ, SO(3))` by
`|Duᵀ Du - Id|²` and `z₂² |D²u|²`, and integrate over the plate.
-/

open MeasureTheory Set Metric Real
open scoped ENNReal ContDiff RealInnerProductSpace Matrix

namespace Confinement

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)
local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)

/-! ### The vector product -/

lemma norm_sq_three (a : ℝ³) : ‖a‖ ^ 2 = a 0 ^ 2 + a 1 ^ 2 + a 2 ^ 2 := by
  rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three]

/-- Lagrange's identity. -/
lemma norm_cross_sq (a b : ℝ³) :
    ‖cross a b‖ ^ 2 = ‖a‖ ^ 2 * ‖b‖ ^ 2 - (a 0 * b 0 + a 1 * b 1 + a 2 * b 2) ^ 2 := by
  rw [norm_sq_three, norm_sq_three, norm_sq_three]
  simp [cross]
  ring

lemma norm_cross_le (a b : ℝ³) : ‖cross a b‖ ≤ ‖a‖ * ‖b‖ := by
  refine (sq_le_sq₀ (norm_nonneg _) (by positivity)).1 ?_
  rw [norm_cross_sq, mul_pow]
  linarith [sq_nonneg (a 0 * b 0 + a 1 * b 1 + a 2 * b 2)]

/-- The vector product as a continuous bilinear map. -/
noncomputable def crossL : ℝ³ →L[ℝ] ℝ³ →L[ℝ] ℝ³ :=
  LinearMap.mkContinuous₂
    (LinearMap.mk₂ ℝ cross
      (fun a b c ↦ by ext i; fin_cases i <;> simp [cross] <;> ring)
      (fun t a b ↦ by ext i; fin_cases i <;> simp [cross] <;> ring)
      (fun a b c ↦ by ext i; fin_cases i <;> simp [cross] <;> ring)
      (fun t a b ↦ by ext i; fin_cases i <;> simp [cross] <;> ring)) 1
    fun a b ↦ by simpa using norm_cross_le a b

lemma crossL_apply (a b : ℝ³) : crossL a b = cross a b := rfl

/-! ### The normal vector -/

/-- The normal vector `n = ∂₁u × ∂₂u`, not normalized. -/
noncomputable def nor (u : ℝ² → ℝ³) (x : ℝ²) : ℝ³ :=
  cross (fderiv ℝ u x (e 0)) (fderiv ℝ u x (e 1))

variable {u : ℝ² → ℝ³}

lemma contDiff_dir (hu : ContDiff ℝ ∞ u) (i : Fin 2) : ContDiff ℝ ∞ fun x ↦ fderiv ℝ u x (e i) :=
  (hu.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const

lemma contDiff_nor (hu : ContDiff ℝ ∞ u) : ContDiff ℝ ∞ (nor u) :=
  (crossL.contDiff.comp (contDiff_dir hu 0)).clm_apply (contDiff_dir hu 1)

lemma fderiv_nor (hu : ContDiff ℝ ∞ u) (x a : ℝ²) :
    fderiv ℝ (nor u) x a = cross (fderiv ℝ u x (e 0)) (fderiv ℝ (fderiv ℝ u) x a (e 1)) +
      cross (fderiv ℝ (fderiv ℝ u) x a (e 0)) (fderiv ℝ u x (e 1)) := by
  have h : ∀ i, HasFDerivAt (fun x ↦ fderiv ℝ u x (e i)) (fderiv ℝ (fun x ↦ fderiv ℝ u x (e i)) x)
      x := fun i ↦ ((contDiff_dir hu i).differentiable (by simp) x).hasFDerivAt
  have h1 := (crossL.hasFDerivAt_of_bilinear (h 0) (h 1)).fderiv
  rw [fderiv_fderiv_apply hu, fderiv_fderiv_apply hu]
  exact congrArg (fun L ↦ L a) h1

/-- The entries of the metric. -/
private lemma strSq_eq (u : ℝ² → ℝ³) (x : ℝ²) :
    (‖fderiv ℝ u x (e 0)‖ ^ 2 - 1) ^ 2 +
      2 * (fderiv ℝ u x (e 0) 0 * fderiv ℝ u x (e 1) 0 +
        fderiv ℝ u x (e 0) 1 * fderiv ℝ u x (e 1) 1 +
        fderiv ℝ u x (e 0) 2 * fderiv ℝ u x (e 1) 2) ^ 2 +
      (‖fderiv ℝ u x (e 1)‖ ^ 2 - 1) ^ 2 = strSq u x := by
  rw [norm_sq_three, norm_sq_three]
  simp [strSq, Fin.sum_univ_two, Fin.sum_univ_three]
  ring

lemma norm_pd_sq_le {x : ℝ²} (h : strSq u x ≤ 1 / 4) (i : Fin 2) :
    1 / 2 ≤ ‖fderiv ℝ u x (e i)‖ ^ 2 ∧ ‖fderiv ℝ u x (e i)‖ ^ 2 ≤ 3 / 2 := by
  have h1 := strSq_eq u x
  set P := fderiv ℝ u x (e 0) 0 * fderiv ℝ u x (e 1) 0 +
    fderiv ℝ u x (e 0) 1 * fderiv ℝ u x (e 1) 1 + fderiv ℝ u x (e 0) 2 * fderiv ℝ u x (e 1) 2
  have key : ∀ t : ℝ, (t - 1) ^ 2 ≤ 1 / 4 → 1 / 2 ≤ t ∧ t ≤ 3 / 2 := fun t ht ↦ by
    constructor <;> nlinarith
  revert i
  refine Fin.forall_fin_two.2 ⟨key _ ?_, key _ ?_⟩
  · linarith [sq_nonneg P, sq_nonneg (‖fderiv ℝ u x (e 1)‖ ^ 2 - 1)]
  · linarith [sq_nonneg P, sq_nonneg (‖fderiv ℝ u x (e 0)‖ ^ 2 - 1)]

lemma norm_nor_le {x : ℝ²} (h : strSq u x ≤ 1 / 4) : ‖nor u x‖ ≤ 3 / 2 := by
  refine (norm_cross_le _ _).trans ?_
  have h0 := (norm_pd_sq_le h 0).2
  have h1 := (norm_pd_sq_le h 1).2
  nlinarith [sq_nonneg (‖fderiv ℝ u x (e 0)‖ - ‖fderiv ℝ u x (e 1)‖)]

lemma nor_ne_zero {x : ℝ²} (h : strSq u x ≤ 1 / 4) : nor u x ≠ 0 := by
  intro h0
  have h1 := strSq_eq u x
  have h2 := norm_cross_sq (fderiv ℝ u x (e 0)) (fderiv ℝ u x (e 1))
  have h3 : ‖cross (fderiv ℝ u x (e 0)) (fderiv ℝ u x (e 1))‖ = 0 := by
    change ‖nor u x‖ = 0
    rw [h0, norm_zero]
  rw [h3] at h2
  have a0 := (norm_pd_sq_le h 0).1
  have a1 := (norm_pd_sq_le h 1).1
  nlinarith [sq_nonneg (‖fderiv ℝ u x (e 0)‖ ^ 2 - 1), sq_nonneg (‖fderiv ℝ u x (e 1)‖ ^ 2 - 1)]

/-- The derivatives of the normal vector. -/
lemma norm_fderiv_nor_sq_le (hu : ContDiff ℝ ∞ u) {x : ℝ²} (h : strSq u x ≤ 1 / 4) :
    ‖fderiv ℝ (nor u) x (e 0)‖ ^ 2 + ‖fderiv ℝ (nor u) x (e 1)‖ ^ 2 ≤ 3 * benSq u x := by
  have h1 : ∀ i : Fin 2, ‖fderiv ℝ (nor u) x (e i)‖ ^ 2 ≤
      3 * (‖fderiv ℝ (fderiv ℝ u) x (e i) (e 0)‖ ^ 2 +
        ‖fderiv ℝ (fderiv ℝ u) x (e i) (e 1)‖ ^ 2) := fun i ↦ by
    have a0 := (norm_pd_sq_le h 0).2
    have a1 := (norm_pd_sq_le h 1).2
    rw [fderiv_nor hu]
    have h2 := (norm_add_le (cross (fderiv ℝ u x (e 0)) (fderiv ℝ (fderiv ℝ u) x (e i) (e 1)))
      (cross (fderiv ℝ (fderiv ℝ u) x (e i) (e 0)) (fderiv ℝ u x (e 1)))).trans
      (add_le_add (norm_cross_le _ _) (norm_cross_le _ _))
    set p := ‖fderiv ℝ u x (e 0)‖
    set q := ‖fderiv ℝ u x (e 1)‖
    set s := ‖fderiv ℝ (fderiv ℝ u) x (e i) (e 1)‖
    set t := ‖fderiv ℝ (fderiv ℝ u) x (e i) (e 0)‖
    calc _ ≤ (p * s + t * q) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h2 2
      _ ≤ 2 * (p ^ 2 * s ^ 2 + q ^ 2 * t ^ 2) := by nlinarith [sq_nonneg (p * s - t * q)]
      _ ≤ 2 * (3 / 2 * s ^ 2 + 3 / 2 * t ^ 2) := by gcongr
      _ = _ := by ring
  rw [benSq_eq]
  simp only [Fin.sum_univ_two]
  linarith [h1 0, h1 1]

/-! ### The deformation of the plate -/

/-- The projection onto the plane, as a linear map. -/
noncomputable def horizL : ℝ³ →L[ℝ] ℝ² := Sobolev.projInit (m := 2)

lemma horiz_eq (z : ℝ³) : horiz z = horizL z := by
  ext i
  fin_cases i <;> rfl

/-- The deformation `ψ(z', z₂) = u(z') + z₂ n(z')`. -/
noncomputable def klMap (u : ℝ² → ℝ³) (z : ℝ³) : ℝ³ := u (horiz z) + z 2 • nor u (horiz z)

lemma contDiff_klMap (hu : ContDiff ℝ ∞ u) : ContDiff ℝ ∞ (klMap u) := by
  have h1 := contDiff_nor hu
  unfold klMap
  simp_rw [horiz_eq]
  fun_prop

lemma fderiv_klMap (hu : ContDiff ℝ ∞ u) (z a : ℝ³) :
    fderiv ℝ (klMap u) z a = fderiv ℝ u (horiz z) (horiz a) +
      (z 2 • fderiv ℝ (nor u) (horiz z) (horiz a) + a 2 • nor u (horiz z)) := by
  have h0 : klMap u = fun z ↦ u (horizL z) + z 2 • nor u (horizL z) := funext fun z ↦ by
    rw [klMap, horiz_eq]
  have h1 := (hu.differentiable (by simp) (horizL z)).hasFDerivAt.comp z horizL.hasFDerivAt
  have h2 := ((contDiff_nor hu).differentiable (by simp) (horizL z)).hasFDerivAt.comp z
    horizL.hasFDerivAt
  have h3 : HasFDerivAt (fun z : ℝ³ ↦ z 2) (EuclideanSpace.proj (𝕜 := ℝ) 2 : ℝ³ →L[ℝ] ℝ) z :=
    (EuclideanSpace.proj (𝕜 := ℝ) 2 : ℝ³ →L[ℝ] ℝ).hasFDerivAt
  rw [h0, horiz_eq, horiz_eq]
  exact congrArg (fun L ↦ L a) (h1.add (h3.smul h2)).fderiv

lemma norm_klMap_le {z : ℝ³} (h : strSq u (horiz z) ≤ 1 / 4) :
    ‖klMap u z‖ ≤ ‖u (horiz z)‖ + 3 / 2 * |z 2| := by
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul, Real.norm_eq_abs]
  have := mul_le_mul_of_nonneg_left (norm_nor_le h) (abs_nonneg (z 2))
  linarith

/-- **[CM], (2.16)**, the pointwise estimate. -/
theorem distSqSO3_klMap_le (hu : ContDiff ℝ ∞ u) {z : ℝ³} (h : strSq u (horiz z) ≤ 1 / 4) :
    distSqSO3 (grad (klMap u) z) ≤
      12 * strSq u (horiz z) + 6 * z 2 ^ 2 * benSq u (horiz z) := by
  set x := horiz z with hx
  obtain ⟨R, h1, h2, h3⟩ := exists_rotation (fderiv ℝ u x (e 0)) (fderiv ℝ u x (e 1))
    (norm_sq_three _) (norm_sq_three _) rfl (strSq_eq u x) h
  refine (distSqSO3_le h1 h2).trans ?_
  have hn := norm_fderiv_nor_sq_le hu h
  have e0 : horiz (EuclideanSpace.single 0 1) = e 0 := by
    ext i; fin_cases i <;> simp [horiz, e]
  have e1 : horiz (EuclideanSpace.single 1 1) = e 1 := by
    ext i; fin_cases i <;> simp [horiz, e]
  have e2 : horiz (EuclideanSpace.single 2 1) = 0 := by
    ext i; fin_cases i <;> simp [horiz]
  have d0 : fderiv ℝ (klMap u) z (EuclideanSpace.single 0 1) =
      fderiv ℝ u x (e 0) + z 2 • fderiv ℝ (nor u) x (e 0) := by
    rw [fderiv_klMap hu, e0]
    simp [hx]
  have d1 : fderiv ℝ (klMap u) z (EuclideanSpace.single 1 1) =
      fderiv ℝ u x (e 1) + z 2 • fderiv ℝ (nor u) x (e 1) := by
    rw [fderiv_klMap hu, e1]
    simp [hx]
  have d2 : fderiv ℝ (klMap u) z (EuclideanSpace.single 2 1) = nor u x := by
    rw [fderiv_klMap hu, e2]
    simp [hx]
  rw [norm_sq_three, norm_sq_three] at hn
  have key : ∀ p q r : ℝ, (p + q - r) ^ 2 ≤ 2 * (p - r) ^ 2 + 2 * q ^ 2 := fun p q r ↦ by
    nlinarith [sq_nonneg (p - r - q)]
  have n0 : nor u x 0 = fderiv ℝ u x (e 0) 1 * fderiv ℝ u x (e 1) 2 -
    fderiv ℝ u x (e 0) 2 * fderiv ℝ u x (e 1) 1 := rfl
  have n1 : nor u x 1 = fderiv ℝ u x (e 0) 2 * fderiv ℝ u x (e 1) 0 -
    fderiv ℝ u x (e 0) 0 * fderiv ℝ u x (e 1) 2 := rfl
  have n2 : nor u x 2 = fderiv ℝ u x (e 0) 0 * fderiv ℝ u x (e 1) 1 -
    fderiv ℝ u x (e 0) 1 * fderiv ℝ u x (e 1) 0 := rfl
  rw [← n0, ← n1, ← n2] at h3
  simp only [Fin.sum_univ_three, grad, Matrix.of_apply] at h3 ⊢
  rw [d0, d1, d2]
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  have hz := mul_le_mul_of_nonneg_left hn (sq_nonneg (z 2))
  have k := fun (α : Fin 3) (i : Fin 2) (r : ℝ) ↦
    key (fderiv ℝ u x (e i) α) (z 2 * fderiv ℝ (nor u) x (e i) α) r
  simp only [mul_pow] at k
  linarith [k 0 0 (R 0 0), k 1 0 (R 1 0), k 2 0 (R 2 0), k 0 1 (R 0 1), k 1 1 (R 1 1),
    k 2 1 (R 2 1), sq_nonneg (nor u x 0 - R 0 2), sq_nonneg (nor u x 1 - R 1 2),
    sq_nonneg (nor u x 2 - R 2 2)]

/-- If the strain is small, and the second derivatives are small with respect to `1/h`, then `Dψ` is
close to `SO(3)` everywhere in the plate. -/
theorem distSqSO3_klMap_le_sq (hu : ContDiff ℝ ∞ u) {δ h : ℝ} (hδ : 0 < δ) (hδ1 : δ < 1)
    (hs : ∀ x, strSq u x ≤ δ ^ 2 / 24) (hb : ∀ x, 12 * h ^ 2 * benSq u x ≤ δ ^ 2) {z : ℝ³}
    (hz : z ∈ closedPlate 1 h) : distSqSO3 (grad (klMap u) z) ≤ δ ^ 2 := by
  have hδ2 : δ ^ 2 ≤ 1 := pow_le_one₀ hδ.le hδ1.le
  refine (distSqSO3_klMap_le hu ((hs _).trans (by linarith))).trans ?_
  have h1 : z 2 ^ 2 ≤ h ^ 2 := by nlinarith [hz.2.1, hz.2.2]
  have h2 := mul_le_mul_of_nonneg_right h1 (benSq_nonneg u (horiz z))
  linarith [hs (horiz z), hb (horiz z)]

lemma benSq_le_of_norm {x : ℝ²} {K : ℝ} (h : ‖fderiv ℝ (fderiv ℝ u) x‖ ≤ K) :
    benSq u x ≤ 4 * K ^ 2 := by
  have h1 : ∀ i j : Fin 2, ‖fderiv ℝ (fderiv ℝ u) x (e i) (e j)‖ ^ 2 ≤ K ^ 2 := fun i j ↦ by
    have h3 := (fderiv ℝ (fderiv ℝ u) x).le_opNorm₂ (e i) (e j)
    have h4 : ∀ i : Fin 2, ‖(e i : ℝ²)‖ = 1 := fun i ↦ by simp [e]
    rw [h4, h4, mul_one, mul_one] at h3
    exact pow_le_pow_left₀ (norm_nonneg _) (h3.trans h) 2
  rw [benSq_eq]
  simp only [Fin.sum_univ_two]
  linarith [h1 0 0, h1 0 1, h1 1 0, h1 1 1]

/-! ### Integration over the plate -/

private lemma plate_eq (h : ℝ) :
    plate 1 h = Sobolev.cylinder (m := 2) (ball 0 1) (-h) h := by
  ext z
  rw [plate, Sobolev.cylinder, mem_ofPred_eq, mem_ofPred_eq, horiz_eq]
  rfl

private lemma lintegral_plate {h : ℝ} {G : ℝ² → ℝ≥0∞} (hG : Measurable G) :
    ∫⁻ z in plate 1 h, G (horiz z) = ENNReal.ofReal (2 * h) * ∫⁻ x in ball (0 : ℝ²) 1, G x := by
  have hmp := Sobolev.measurePreserving_cylEquiv_restrict (m := 2) (ball 0 1) (-h) h
  have h1 : ∀ q : ℝ² × ℝ, G (horiz (Sobolev.cylEquiv (m := 2) q)) = G q.1 := fun q ↦ by
    rw [horiz_eq, Sobolev.cylEquiv_apply]
    exact congrArg G (Sobolev.projInit_cylPt q.1 q.2)
  rw [plate_eq, ← hmp.lintegral_comp_emb (Sobolev.cylEquiv (m := 2)).measurableEmbedding]
  simp_rw [h1]
  have hG1 : Measurable fun q : ℝ² × ℝ ↦ G q.1 := hG.comp measurable_fst
  rw [lintegral_prod _ hG1.aemeasurable]
  simp only [lintegral_const, Measure.restrict_apply_univ, Real.volume_Ioo]
  rw [lintegral_mul_const _ hG, mul_comm]
  congr 2
  ring

/-- **[CM], (2.16)**, the energy. -/
theorem energy3d_klMap_le (hu : ContDiff ℝ ∞ u) {h : ℝ} (hh : 0 < h)
    (hs : ∀ x, strSq u x ≤ 1 / 4) :
    energy3d 1 h (grad (klMap u)) ≤
      ENNReal.ofReal (12 * stretching 1 u + 6 * h ^ 2 * bending 1 u) := by
  have hcs : Continuous (strSq u) := by
    have := hu.continuous_fderiv (by simp)
    unfold strSq
    fun_prop
  have hcb : Continuous (benSq u) := by
    have := (hu.fderiv_right (m := 1) (by simp)).continuous_fderiv (by simp)
    unfold benSq
    fun_prop
  set G : ℝ² → ℝ := fun x ↦ 12 * strSq u x + 6 * h ^ 2 * benSq u x with hGdef
  have hG : Continuous G := by fun_prop
  have hi : ∀ g : ℝ² → ℝ, Continuous g → IntegrableOn g (ball 0 1) := fun g hg ↦
    (hg.continuousOn.integrableOn_compact (isCompact_closedBall 0 1)).mono_set
      ball_subset_closedBall
  have hint : ∫ x in ball 0 1, G x = 12 * stretching 1 u + 6 * h ^ 2 * bending 1 u := by
    rw [stretching_eq, bending_eq, hGdef,
      integral_add ((hi _ hcs).const_mul _) ((hi _ hcb).const_mul _), integral_const_mul,
      integral_const_mul]
  have hG0 : ∀ x, 0 ≤ G x := fun x ↦ by
    have := strSq_nonneg u x
    have := benSq_nonneg u x
    positivity
  have hle : ∫⁻ z in plate 1 h, ENNReal.ofReal (distSqSO3 (grad (klMap u) z)) ≤
      ∫⁻ z in plate 1 h, ENNReal.ofReal (G (horiz z)) := by
    refine setLIntegral_mono (hG.measurable.ennreal_ofReal.comp ?_) fun z hz ↦
      ENNReal.ofReal_le_ofReal ((distSqSO3_klMap_le hu (hs _)).trans ?_)
    · rw [show horiz = fun z ↦ horizL z from funext horiz_eq]
      exact horizL.continuous.measurable
    · have h1 : z 2 ^ 2 ≤ h ^ 2 := by nlinarith [hz.2.1, hz.2.2]
      have h2 := mul_le_mul_of_nonneg_right h1 (benSq_nonneg u (horiz z))
      simp only [hGdef]
      linarith
  have h2h : 0 < 2 * h := by linarith
  calc _ ≤ ENNReal.ofReal (2 * h)⁻¹ *
          (ENNReal.ofReal (2 * h) * ∫⁻ x in ball (0 : ℝ²) 1, ENNReal.ofReal (G x)) := by
        rw [energy3d, ← lintegral_plate hG.measurable.ennreal_ofReal]
        gcongr
    _ = ENNReal.ofReal (∫ x in ball 0 1, G x) := by
        rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity), inv_mul_cancel₀ h2h.ne',
          ENNReal.ofReal_one, one_mul,
          ofReal_integral_eq_lintegral_ofReal (hi _ hG) (.of_forall hG0)]
    _ = _ := by rw [hint]

/-! ### Injectivity -/

/-- If two tangent balls of radius `2h` do not meet the sheet then `ψ` is injective on the plate
`D × (-h, h)`. -/
theorem injOn_klMap {h c : ℝ} (hc : 0 < c) (hs : ∀ x, strSq u x ≤ 1 / 4)
    (h1 : ∀ x y, c * ‖y - x‖ ≤ ‖u y - u x‖)
    (h2 : ∀ x y, 2 * (2 * h) * |⟪nor u x, u y - u x⟫| ≤ ‖nor u x‖ * ‖u y - u x‖ ^ 2) :
    InjOn (klMap u) (closedPlate 1 h) := by
  have key : ∀ z ∈ closedPlate 1 h, ∀ w, klMap u z = klMap u w →
      (w 2 * ‖nor u (horiz w)‖) ^ 2 ≤ (z 2 * ‖nor u (horiz z)‖) ^ 2 → z = w := by
    intro z hz w hzw hle
    set x := horiz z with hx
    set y := horiz w with hy
    set a := u y - u x with ha
    have e1 : a - z 2 • nor u x = -(w 2 • nor u y) := by
      have : u x + z 2 • nor u x = u y + w 2 • nor u y := hzw
      rw [ha, eq_sub_of_add_eq this]
      abel
    have e2 : ‖a‖ ^ 2 - 2 * (z 2 * ⟪nor u x, a⟫) + (z 2 * ‖nor u x‖) ^ 2 =
        (w 2 * ‖nor u y‖) ^ 2 := by
      have := congrArg (fun v : ℝ³ ↦ ‖v‖ ^ 2) e1
      simp only [norm_neg] at this
      rw [norm_sub_sq_real, real_inner_smul_right, norm_smul, norm_smul, mul_pow, mul_pow,
        Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs, real_inner_comm] at this
      rw [mul_pow, mul_pow]
      exact this
    have e3 : |z 2| ≤ h := abs_le.2 hz.2
    have e4 : z 2 * ⟪nor u x, a⟫ ≤ h * |⟪nor u x, a⟫| := by
      refine (le_abs_self _).trans ?_
      rw [abs_mul]
      gcongr
    have e5 : ‖nor u x‖ * ‖a‖ ^ 2 ≤ 3 / 2 * ‖a‖ ^ 2 := by
      gcongr
      exact norm_nor_le (hs x)
    have e6 : ‖a‖ ^ 2 ≤ 0 := by linarith [h2 x y]
    have e7 : a = 0 := by
      have : ‖a‖ = 0 := by nlinarith [norm_nonneg a, sq_nonneg ‖a‖]
      exact norm_eq_zero.1 this
    have e8 : y = x := by
      have h3 := h1 x y
      rw [← ha, e7, norm_zero] at h3
      exact sub_eq_zero.1 (norm_le_zero_iff.1 (by nlinarith))
    have e9 : z 2 = w 2 := by
      rw [e7, e8, zero_sub, neg_inj] at e1
      exact smul_left_injective ℝ (nor_ne_zero (hs x)) e1
    have e10 : ∀ i : Fin 2, z i.castSucc = w i.castSucc := fun i ↦ by
      have := congrArg (fun v : ℝ² ↦ v i) e8
      simp only [hx, hy, horiz_eq] at this
      exact this.symm
    ext i
    fin_cases i
    · exact e10 0
    · exact e10 1
    · exact e9
  intro z hz w hw hzw
  rcases le_total ((w 2 * ‖nor u (horiz w)‖) ^ 2) ((z 2 * ‖nor u (horiz z)‖) ^ 2) with hle | hle
  · exact key z hz w hzw hle
  · exact (key w hw z hzw.symm hle).symm

end Confinement
