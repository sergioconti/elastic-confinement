/-
Copyright (c) 2026 Sergio Conti, Francesco Maggi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sergio Conti, Francesco Maggi
-/
import Mathlib

/-!
# Positive definite matrices as sums of squares

[CM], proof of Lemma 5.3: on a compact set of positive definite matrices `N` one can write
`N = ∑ₘ bₘ(N)² vₘ ⊗ vₘ`, with finitely many vectors `vₘ` and smooth functions `bₘ`. The symmetric
matrix with entries `n₀₀, n₀₁, n₁₁` is the vector `N = (n₀₀, n₀₁, n₁₁)`, and `Qf N` is its quadratic
form.
-/

open Set Metric Filter Topology
open scoped ContDiff

namespace Confinement

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)

local notation "ℝ³" => Fin 3 → ℝ

/-- The quadratic form of a symmetric matrix. -/
def Qf (N : ℝ³) (d : ℝ²) : ℝ := N 0 * d 0 ^ 2 + 2 * N 1 * (d 0 * d 1) + N 2 * d 1 ^ 2

/-- The product `v · d`. -/
def dot (v d : ℝ²) : ℝ := v 0 * d 0 + v 1 * d 1

/-- The matrices between `c Id` and `C Id`. -/
def Kset (c C : ℝ) : Set ℝ³ :=
  {N | ∀ d : ℝ², c * (d 0 ^ 2 + d 1 ^ 2) ≤ Qf N d ∧ Qf N d ≤ C * (d 0 ^ 2 + d 1 ^ 2)}

lemma isCompact_Kset (c C : ℝ) : IsCompact (Kset c C) := by
  have h1 : IsClosed (Kset c C) := by
    simp only [Kset, Set.ofPred_forall]
    refine isClosed_iInter fun d ↦ ?_
    have : Continuous fun N : ℝ³ ↦ Qf N d := by unfold Qf; fun_prop
    exact (isClosed_le continuous_const this).inter (isClosed_le this continuous_const)
  refine (isCompact_Icc (a := fun _ : Fin 3 ↦ c - C - |C| - |c|)
    (b := fun _ ↦ C - c + |C| + |c|)).of_isClosed_subset h1 fun N hN ↦ ?_
  have a1 := hN !₂[1, 0]
  have a2 := hN !₂[0, 1]
  have a3 := hN !₂[1, 1]
  simp only [Qf, Matrix.cons_val_zero, Matrix.cons_val_one] at a1 a2 a3
  norm_num at a1 a2 a3
  have h2 := abs_nonneg C
  have h3 := abs_nonneg c
  have h4 := le_abs_self C
  have h5 := le_abs_self c
  have h6 := neg_abs_le C
  have h7 := neg_abs_le c
  constructor <;> intro i <;> fin_cases i <;> simp <;> linarith

/-- Close to one matrix three vectors are sufficient. -/
lemma exists_three {c C : ℝ} (hc : 0 < c) {P : ℝ³} (hP : P ∈ Kset c C) :
    ∃ (v : Fin 3 → ℝ²) (L : Fin 3 → ℝ³ →L[ℝ] ℝ),
      (∀ N d, Qf N d = ∑ j, L j N * dot (v j) d ^ 2) ∧ ∀ j, 0 < L j P := by
  have hp : 0 < P 0 := by
    have := (hP !₂[1, 0]).1
    simp [Qf] at this
    linarith
  set k := P 1 / P 0 with hk
  set g := P 2 - 2 * k * P 1 + k ^ 2 * P 0 with hg
  have hg0 : 0 < g := by
    have h1 := (hP !₂[-k, 1]).1
    simp [Qf] at h1
    nlinarith [mul_nonneg hc.le (sq_nonneg k)]
  set t := P 0 / (P 0 + g) with ht
  have ht0 : 0 < t := by positivity
  have htg : t ^ 2 * g < P 0 := by
    rw [ht, div_pow, div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
    nlinarith [mul_pos hp hg0, mul_pos hp hp, mul_pos hg0 hg0, mul_pos hp (mul_pos hp hg0),
      mul_pos hp (mul_pos hg0 hg0), mul_pos hp (mul_pos hp hp)]
  -- the entries of the matrix after a change of variables
  let m00 : ℝ³ →L[ℝ] ℝ := ContinuousLinearMap.proj 0
  let m01 : ℝ³ →L[ℝ] ℝ := ContinuousLinearMap.proj 1 - k • ContinuousLinearMap.proj 0
  let m11 : ℝ³ →L[ℝ] ℝ := ContinuousLinearMap.proj 2 - (2 * k) • ContinuousLinearMap.proj 1 +
    k ^ 2 • ContinuousLinearMap.proj 0
  have h01 : m01 P = 0 := by
    simp only [m01, sub_apply, FunLike.coe_smul, Pi.smul_apply, ContinuousLinearMap.proj_apply,
      smul_eq_mul, hk]
    field_simp
    ring
  have h11 : m11 P = g := by simp [m11, hg]
  refine ⟨![!₂[1, k], !₂[t, k * t + 1], !₂[t, k * t - 1]],
    ![m00 - t ^ 2 • m11, (1 / 2 : ℝ) • (m11 + t⁻¹ • m01), (1 / 2 : ℝ) • (m11 - t⁻¹ • m01)],
    fun N d ↦ ?_, fun j ↦ ?_⟩
  · simp only [Fin.sum_univ_three, dot, Qf, m00, m01, m11, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val, sub_apply, add_apply, FunLike.coe_smul,
      Pi.smul_apply, ContinuousLinearMap.proj_apply, smul_eq_mul]
    field_simp
    ring
  · fin_cases j
    · simp [h11, m00]; linarith
    · simpa [h11, h01] using hg0
    · simpa [h11, h01] using hg0

/-- **The decomposition into squares**, [CM], (5.7). -/
theorem exists_decompose {c : ℝ} (hc : 0 < c) (C : ℝ) :
    ∃ (ι : Type) (_ : Fintype ι) (v : ι → ℝ²) (b : ι → ℝ³ → ℝ) (U : Set ℝ³), IsOpen U ∧
      Kset c C ⊆ U ∧ (∀ m, ContDiffOn ℝ ∞ (b m) U) ∧
      ∀ N ∈ Kset c C, ∀ d, Qf N d = ∑ m, (b m N * dot (v m) d) ^ 2 := by
  classical
  choose! v L hL hpos using fun P (hP : P ∈ Kset c C) ↦ exists_three hc hP
  -- a ball in which the coefficients are positive
  have hball : ∀ P ∈ Kset c C, ∃ r, 0 < r ∧ ∀ N ∈ closedBall P (2 * r), ∀ j, 0 < L P j N := by
    intro P hP
    have ho : IsOpen {N | ∀ j, 0 < L P j N} := by
      simp only [Set.ofPred_forall]
      exact isOpen_iInter_of_finite fun j ↦ isOpen_lt continuous_const (L P j).continuous
    obtain ⟨r, hr, h⟩ := nhds_basis_closedBall.mem_iff.1 (ho.mem_nhds (hpos P hP))
    exact ⟨r / 2, by positivity, fun N hN ↦ h (by rwa [mul_div_cancel₀ _ two_ne_zero] at hN)⟩
  choose! r hr hrL using hball
  let φ : ℝ³ → ℝ³ → ℝ := fun P ↦
    if h : 0 < r P then (⟨r P, 2 * r P, h, by linarith⟩ : ContDiffBump P) else 0
  have hφs : ∀ P ∈ Kset c C, ContDiff ℝ ∞ (φ P) := fun P hP ↦ by
    simp only [φ, hr P hP, dite_true]
    exact ContDiffBump.contDiff _
  have hφ1 : ∀ P ∈ Kset c C, ∀ N ∈ ball P (r P), φ P N = 1 := fun P hP N hN ↦ by
    simp only [φ, hr P hP, dite_true]
    exact ContDiffBump.one_of_mem_closedBall _ (ball_subset_closedBall hN)
  have hφt : ∀ P ∈ Kset c C, tsupport (φ P) ⊆ closedBall P (2 * r P) := fun P hP ↦ by
    simp only [φ, hr P hP, dite_true]
    exact (ContDiffBump.tsupport_eq _).subset
  obtain ⟨t, htK, ht⟩ := (isCompact_Kset c C).elim_nhds_subcover (fun P ↦ ball P (r P))
    fun P hP ↦ ball_mem_nhds P (hr P hP)
  set S : ℝ³ → ℝ := fun N ↦ ∑ P ∈ t, φ P N ^ 2 with hS
  have hSs : ContDiff ℝ ∞ S := ContDiff.sum fun P hP ↦ (hφs P (htK P hP)).pow 2
  -- the square roots of the coefficients, cut off
  have hsm : ∀ P ∈ Kset c C, ∀ j, ContDiff ℝ ∞ fun N ↦ φ P N * √(L P j N) := by
    intro P hP j
    rw [contDiff_iff_contDiffAt]
    intro N
    by_cases hN : N ∈ tsupport (φ P)
    · have h1 : L P j N ≠ 0 := (hrL P hP N (hφt P hP hN) j).ne'
      exact (hφs P hP).contDiffAt.mul ((L P j).contDiff.contDiffAt.sqrt h1)
    · have h1 : (fun N ↦ φ P N * √(L P j N)) =ᶠ[𝓝 N] fun _ ↦ 0 := by
        filter_upwards [notMem_tsupport_iff_eventuallyEq.1 hN] with M hM
        rw [hM]
        simp
      exact contDiffAt_const.congr_of_eventuallyEq h1
  refine ⟨t × Fin 3, inferInstance, fun m ↦ v m.1 m.2,
    fun m N ↦ φ m.1 N * √(L m.1 m.2 N) * (√(S N))⁻¹, {N | 0 < S N},
    isOpen_lt continuous_const hSs.continuous, fun N hN ↦ ?_, fun m N hN ↦ ?_, fun N hN d ↦ ?_⟩
  · obtain ⟨P, hP, hNP⟩ := mem_iUnion₂.1 (ht hN)
    have h1 : φ P N ^ 2 ≤ S N := Finset.single_le_sum (f := fun P ↦ φ P N ^ 2)
      (fun _ _ ↦ sq_nonneg _) hP
    rw [hφ1 P (htK P hP) N hNP] at h1
    exact lt_of_lt_of_le one_pos ((one_pow 2).symm.trans_le h1)
  · have h1 : S N ≠ 0 := ne_of_gt hN
    have h2 : ContDiffAt ℝ ∞ (fun N ↦ (√(S N))⁻¹) N :=
      (hSs.contDiffAt.sqrt h1).inv (Real.sqrt_ne_zero'.2 hN)
    exact ((hsm m.1 (htK _ m.1.2) m.2).contDiffAt.mul h2).contDiffWithinAt
  · have hSN : 0 < S N := by
      obtain ⟨P, hP, hNP⟩ := mem_iUnion₂.1 (ht hN)
      have h1 : φ P N ^ 2 ≤ S N := Finset.single_le_sum (f := fun P ↦ φ P N ^ 2)
        (fun _ _ ↦ sq_nonneg _) hP
      rw [hφ1 P (htK P hP) N hNP] at h1
      linarith
    rw [Fintype.sum_prod_type]
    have h2 : ∀ P : t, ∑ j, (φ P N * √(L P j N) * (√(S N))⁻¹ * dot (v P j) d) ^ 2 =
        φ P N ^ 2 / S N * Qf N d := fun P ↦ by
      have hPK := htK _ P.2
      rw [hL P hPK N d, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      by_cases h3 : φ P N = 0
      · simp [h3]
      · have h4 := hrL P hPK N (hφt P hPK (subset_tsupport _ h3)) j
        rw [mul_pow, mul_pow, mul_pow, inv_pow, Real.sq_sqrt h4.le, Real.sq_sqrt hSN.le]
        ring
    rw [Finset.sum_congr rfl fun P _ ↦ h2 P, ← Finset.sum_mul, ← Finset.sum_div,
      Finset.sum_coe_sort t (fun P ↦ φ P N ^ 2)]
    change _ = S N / S N * _
    rw [div_self hSN.ne', one_mul]

end Confinement
