/-
Copyright (c) 2026 Sergio Conti, Francesco Maggi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sergio Conti, Francesco Maggi
-/
import Confinement.Statement
import Confinement.Reduction.Mollify

/-!
# Elementary properties of mollifications and of periodic functions
-/

open MeasureTheory Set Filter Topology
open scoped ENNReal ContDiff

namespace Confinement

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)

/-- A continuous periodic function is bounded. -/
lemma exists_bound_of_periodic {E : Type*} [NormedAddCommGroup E] {g : ℝ² → E} (hg : Continuous g)
    (hper : ∀ q i, g (q + e i) = g q) : ∃ C, 0 < C ∧ ∀ q, ‖g q‖ ≤ C := by
  obtain ⟨C, hC⟩ := (isCompact_closedBall (0 : ℝ²) 2).exists_bound_of_continuousOn hg.continuousOn
  refine ⟨max C 1, by positivity, fun q ↦ ?_⟩
  have h1 : ∀ i, Function.Periodic g (e i) := fun i q ↦ hper q i
  have h2 : Function.Periodic g (⌊q 0⌋ • e 0 + ⌊q 1⌋ • e 1) :=
    ((h1 0).zsmul _).add_period ((h1 1).zsmul _)
  rw [← h2.sub_eq q]
  refine (hC _ ?_).trans (le_max_left _ _)
  rw [mem_closedBall_zero_iff, EuclideanSpace.norm_eq, Fin.sum_univ_two]
  refine Real.sqrt_le_iff.2 ⟨by norm_num, ?_⟩
  have e0 : (q - (⌊q 0⌋ • e 0 + ⌊q 1⌋ • e 1) : ℝ²) 0 = Int.fract (q 0) := by simp [e]
  have e1 : (q - (⌊q 0⌋ • e 0 + ⌊q 1⌋ • e 1) : ℝ²) 1 = Int.fract (q 1) := by simp [e]
  rw [e0, e1, Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs]
  nlinarith [Int.fract_nonneg (q 0), Int.fract_nonneg (q 1), Int.fract_lt_one (q 0),
    Int.fract_lt_one (q 1)]

/-- A bound for a linear map in terms of its values on the basis. -/
lemma norm_le_of_basis {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (L : ℝ² →L[ℝ] E)
    {C : ℝ} (hC : ∀ i, ‖L (e i)‖ ≤ C) : ‖L‖ ≤ 2 * C := by
  have hC0 : 0 ≤ C := (norm_nonneg _).trans (hC 0)
  refine L.opNorm_le_bound (by positivity) fun z ↦ ?_
  have hz : z = z 0 • e 0 + z 1 • e 1 := by ext i; fin_cases i <;> simp [e]
  have h0 := PiLp.norm_apply_le z 0
  have h1 := PiLp.norm_apply_le z 1
  calc ‖L z‖ = ‖z 0 • L (e 0) + z 1 • L (e 1)‖ := by
        conv_lhs => rw [hz, map_add, map_smul, map_smul]
    _ ≤ ‖z 0‖ * ‖L (e 0)‖ + ‖z 1‖ * ‖L (e 1)‖ := by
        refine (norm_add_le _ _).trans (le_of_eq ?_)
        rw [norm_smul, norm_smul]
    _ ≤ ‖z‖ * C + ‖z‖ * C := by gcongr <;> exact hC _
    _ = 2 * C * ‖z‖ := by ring

lemma norm_le_of_apply {x : ℝ²} {C : ℝ} (h : ∀ i, |x i| ≤ C) : ‖x‖ ≤ 2 * C := by
  have hC : 0 ≤ C := (abs_nonneg _).trans (h 0)
  rw [EuclideanSpace.norm_eq, Fin.sum_univ_two, Real.norm_eq_abs, Real.norm_eq_abs]
  refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
  have h0 := pow_le_pow_left₀ (abs_nonneg _) (h 0) 2
  have h1 := pow_le_pow_left₀ (abs_nonneg _) (h 1) 2
  nlinarith

/-! ### Elementary properties of mollifications -/

section mol

variable {σ : ℝ} {g u : ℝ² → ℝ} {C : ℝ}

lemma integrable_eta_mul (hgm : Measurable g) (hg : ∀ x, |g x| ≤ C) (σ : ℝ) (x : ℝ²) :
    Integrable fun y ↦ eta y * g (x - σ • y) :=
  integrable_eta.mul_bdd (c := C) (hgm.comp (by fun_prop)).aestronglyMeasurable
    (.of_forall fun _ ↦ hg _)

/-- If `g(x - z)` is close to `a` for `|z| ≤ σ`, so is `g_σ(x)`. -/
lemma abs_mol_sub_le (hσ : 0 < σ) (hg : Continuous g) {x : ℝ²} {a : ℝ}
    (h : ∀ z, ‖z‖ ≤ σ → |g (x - z) - a| ≤ C) : |mol σ g x - a| ≤ C := by
  have hC : 0 ≤ C := (abs_nonneg _).trans (h 0 (by simpa using hσ.le))
  have hi : Integrable fun y ↦ eta y * g (x - σ • y) :=
    (contDiff_eta.continuous.mul (hg.comp (by fun_prop))).integrable_of_hasCompactSupport
      hasCompactSupport_eta.mul_right
  have h1 : mol σ g x - a = ∫ y, eta y * (g (x - σ • y) - a) := by
    simp_rw [mul_sub]
    rw [integral_sub hi (integrable_eta.mul_const _), integral_mul_const, integral_eta, one_mul,
      mol_eq hσ]
  rw [h1, ← Real.norm_eq_abs]
  refine (norm_integral_le_of_norm_le (integrable_eta.mul_const C)
    (.of_forall fun y ↦ ?_)).trans (le_of_eq ?_)
  · rw [norm_mul, Real.norm_eq_abs, abs_of_nonneg (eta_nonneg y)]
    by_cases hy : y ∈ Metric.ball (0 : ℝ²) 1
    · refine mul_le_mul_of_nonneg_left (h _ ?_) (eta_nonneg y)
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos hσ]
      exact mul_le_of_le_one_right hσ.le (mem_ball_zero_iff.1 hy).le
    · simp [eta_eq_zero hy]
  · rw [integral_mul_const, integral_eta, one_mul]

lemma abs_mol_le (hσ : 0 < σ) (hg : ∀ x, |g x| ≤ C) (x : ℝ²) : |mol σ g x| ≤ C := by
  rw [mol_eq hσ, ← Real.norm_eq_abs]
  refine (norm_integral_le_of_norm_le (integrable_eta.mul_const C)
    (.of_forall fun y ↦ ?_)).trans (le_of_eq ?_)
  · rw [norm_mul, Real.norm_eq_abs, abs_of_nonneg (eta_nonneg y)]
    exact mul_le_mul_of_nonneg_left (hg _) (eta_nonneg y)
  · rw [integral_mul_const, integral_eta, one_mul]

lemma mol_congr_ae (h : g =ᵐ[volume] u) : mol σ g = mol σ u := by
  ext x
  have h1 : ∀ᵐ t : ℝ², g (x - t) = u (x - t) :=
    (Measure.measurePreserving_sub_left volume x).quasiMeasurePreserving.ae
      (p := fun y ↦ g y = u y) h
  rw [mol, mol, convolution, convolution]
  refine integral_congr_ae ?_
  filter_upwards [h1] with t ht
  rw [ht]

lemma mol_combination (hσ : 0 < σ) {p r : ℝ² → ℝ} (hpm : Measurable p) (hp : ∀ x, |p x| ≤ C)
    (hrm : Measurable r) (hr : ∀ x, |r x| ≤ C) (a b : ℝ) (x : ℝ²) :
    mol σ (fun x ↦ a * p x + b * r x) x = a * mol σ p x + b * mol σ r x := by
  rw [mol_eq hσ, mol_eq hσ, mol_eq hσ, ← integral_const_mul, ← integral_const_mul,
    ← integral_add ((integrable_eta_mul hpm hp σ x).const_mul a)
      ((integrable_eta_mul hrm hr σ x).const_mul b)]
  refine integral_congr_ae (.of_forall fun y ↦ ?_)
  simp only
  ring

/-- Jensen's inequality for the square. -/
lemma sq_mol_le (hσ : 0 < σ) (hgm : Measurable g) (hg : ∀ x, |g x| ≤ C) (x : ℝ²) :
    mol σ g x ^ 2 ≤ mol σ (fun x ↦ g x ^ 2) x := by
  have h2 : ∀ x, |g x ^ 2| ≤ C ^ 2 := fun x ↦ by
    rw [abs_pow]
    exact pow_le_pow_left₀ (abs_nonneg _) (hg x) 2
  have I1 := integrable_eta_mul hgm hg σ x
  have I2 := integrable_eta_mul (hgm.pow_const 2) h2 σ x
  set m := mol σ g x with hm
  have h0 : 0 ≤ ∫ y, eta y * (g (x - σ • y) - m) ^ 2 :=
    integral_nonneg fun y ↦ mul_nonneg (eta_nonneg y) (sq_nonneg _)
  have h3 : ∀ y, eta y * (g (x - σ • y) - m) ^ 2 = eta y * g (x - σ • y) ^ 2 -
      2 * m * (eta y * g (x - σ • y)) + m ^ 2 * eta y := fun y ↦ by ring
  simp_rw [h3] at h0
  have h4 := (integral_add (I2.sub (I1.const_mul (2 * m))) (integrable_eta.const_mul (m ^ 2)))
  have h5 := integral_sub I2 (I1.const_mul (2 * m))
  simp only [Pi.sub_apply] at h4
  rw [h4, h5, integral_const_mul, integral_const_mul, integral_eta, ← mol_eq hσ, ← hm,
    ← mol_eq hσ (fun x ↦ g x ^ 2)] at h0
  linarith

lemma mol_add_const (hσ : 0 < σ) (hg : Continuous g) {z : ℝ²} {c : ℝ}
    (h : ∀ x, g (x + z) = g x + c) (x : ℝ²) : mol σ g (x + z) = mol σ g x + c := by
  have hi : Integrable fun y ↦ eta y * g (x - σ • y) :=
    (contDiff_eta.continuous.mul (hg.comp (by fun_prop))).integrable_of_hasCompactSupport
      hasCompactSupport_eta.mul_right
  rw [mol_eq hσ, mol_eq hσ]
  have h1 : ∀ y, eta y * g (x + z - σ • y) = eta y * g (x - σ • y) + eta y * c := fun y ↦ by
    rw [show x + z - σ • y = x - σ • y + z by abel, h]
    ring
  simp_rw [h1]
  rw [integral_add hi (integrable_eta.mul_const c), integral_mul_const, integral_eta, one_mul]

end mol

end Confinement
