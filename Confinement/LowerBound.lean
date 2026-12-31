/-
Copyright (c) 2026 Sergio Conti, Francesco Maggi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sergio Conti, Francesco Maggi
-/
import Confinement.ThreeD.Rotation
import Confinement.Tools.Index
import LogConfinement.SupportLobe.StatementSobolevBridge
import Sobolev.Scaling

/-!
# The lower bound for confined disks

The lower bound in Theorem 1.1 of the paper is the theorem on confined sheets by S. Conti and
P. Dondl, `LogConfinementSobolev.confinedDiscSobolev` in the library `logconfinement`. There the
stretching energy is `dist²(∇u, O(2,3))`, and the disk has radius `1`. We show that
`dist²(A, O(2,3)) ≤ 41 |AᵀA - Id|²` (`exists_isometry`) and rescale.
-/

open MeasureTheory Set Metric Real
open scoped ENNReal Matrix

namespace Confinement

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)
local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)

/-- The distance of a matrix `A` from the linear isometries is controlled by `|AᵀA - Id|`. -/
private lemma exists_isometry (A : Fin 3 → Fin 2 → ℝ) :
    ∃ R : Matrix (Fin 3) (Fin 2) ℝ, Rᵀ * R = 1 ∧ ∑ α, ∑ i, (A α i - R α i) ^ 2 ≤
      41 * ∑ i, ∑ j, ((∑ α, A α i * A α j) - if i = j then 1 else 0) ^ 2 := by
  obtain ⟨a, ha⟩ : ∃ a, a = A 0 0 ^ 2 + A 1 0 ^ 2 + A 2 0 ^ 2 := ⟨_, rfl⟩
  obtain ⟨b, hb⟩ : ∃ b, b = A 0 1 ^ 2 + A 1 1 ^ 2 + A 2 1 ^ 2 := ⟨_, rfl⟩
  obtain ⟨p, hp⟩ : ∃ p, p = A 0 0 * A 0 1 + A 1 0 * A 1 1 + A 2 0 * A 2 1 := ⟨_, rfl⟩
  have hs : ∑ i, ∑ j, ((∑ α, A α i * A α j) - if i = j then 1 else 0) ^ 2 =
      (a - 1) ^ 2 + 2 * p ^ 2 + (b - 1) ^ 2 := by
    simp only [Fin.sum_univ_two, Fin.sum_univ_three, ha, hb, hp]
    simp
    ring
  rw [hs]
  rcases le_total ((a - 1) ^ 2 + 2 * p ^ 2 + (b - 1) ^ 2) (1 / 4) with h | h
  · obtain ⟨R, h1, -, h2⟩ := exists_rotation (fun α ↦ A α 0) (fun α ↦ A α 1) ha hb hp rfl h
    refine ⟨Matrix.of fun α i ↦ R α (Fin.castSucc i), ?_, ?_⟩
    · ext i j
      have h3 := congrFun (congrFun h1 (Fin.castSucc i)) (Fin.castSucc j)
      simp only [Matrix.mul_apply, Matrix.transpose_apply] at h3 ⊢
      simpa [Matrix.one_apply] using h3
    · have h3 : ∑ α, ∑ i : Fin 2, (A α i - R α (Fin.castSucc i)) ^ 2 =
          (∑ α, (A α 0 - R α 0) ^ 2) + ∑ α, (A α 1 - R α 1) ^ 2 := by
        simp only [Fin.sum_univ_two, Finset.sum_add_distrib]
        rfl
      simp only [Matrix.of_apply]
      rw [h3]
      have h4 : 0 ≤ (a - 1) ^ 2 + 2 * p ^ 2 + (b - 1) ^ 2 := by positivity
      refine le_trans ?_ (h2.trans (by linarith))
      exact le_add_of_nonneg_right (by positivity)
  · refine ⟨!![1, 0; 0, 1; 0, 0], ?_, ?_⟩
    · ext i j
      fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_three]
    · simp only [Fin.sum_univ_two, Fin.sum_univ_three, Matrix.of_apply, Matrix.cons_val',
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.cons_val_fin_one]
      nlinarith [sq_nonneg (A 0 0 + 1), sq_nonneg (A 0 1), sq_nonneg (A 1 0), sq_nonneg (A 1 1 + 1),
        sq_nonneg (A 2 0), sq_nonneg (A 2 1), sq_nonneg (a - 2), sq_nonneg (b - 2), sq_nonneg p]

/-- The energy in terms of indices. -/
private noncomputable def indexEnergy (r₀ h : ℝ) (G : Fin 3 → Fin 2 → ℝ² → ℝ)
    (H : Fin 3 → Fin 2 → Fin 2 → ℝ² → ℝ) : ℝ≥0∞ :=
  ∫⁻ x in ball 0 r₀, ENNReal.ofReal
    ((∑ i, ∑ j, ((∑ α, G α i x * G α j x) - if i = j then 1 else 0) ^ 2) +
      h ^ 2 * ∑ α, ∑ i, ∑ j, H α i j x ^ 2)

private lemma sobolevEnergy_eq (r₀ h : ℝ) (G : ℝ² → Matrix (Fin 3) (Fin 2) ℝ)
    (H : Fin 3 → ℝ² → Matrix (Fin 2) (Fin 2) ℝ) :
    sobolevEnergy r₀ h G H = indexEnergy r₀ h (fun α i x ↦ G x α i) (fun α i j x ↦ H α x i j) :=
  lintegral_congr fun x ↦ by rw [sqNorm_metric]; rfl

/-- The energy of `logconfinement` is controlled by the energy of the paper. -/
private lemma plateEnergy_le (h : ℝ) (G : Fin 3 → Fin 2 → ℝ² → ℝ)
    (H : Fin 3 → Fin 2 → Fin 2 → ℝ² → ℝ) :
    LogConfinementSobolev.plateEnergy h G H ≤ ENNReal.ofReal 41 * indexEnergy 1 h G H := by
  rw [LogConfinementSobolev.plateEnergy, indexEnergy,
    ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_mono fun x ↦ ?_
  rw [← ENNReal.ofReal_mul (by norm_num)]
  refine ENNReal.ofReal_le_ofReal ?_
  obtain ⟨R, hR, h1⟩ := exists_isometry fun α i ↦ G α i x
  have h2 : sInf {d | ∃ R : Matrix (Fin 3) (Fin 2) ℝ, Rᵀ * R = 1 ∧
      d = ∑ α, ∑ i, (G α i x - R α i) ^ 2} ≤ ∑ α, ∑ i, (G α i x - R α i) ^ 2 :=
    csInf_le ⟨0, by rintro _ ⟨R, -, rfl⟩; positivity⟩ ⟨R, hR, rfl⟩
  have h3 : 0 ≤ h ^ 2 * ∑ α, ∑ i, ∑ j, H α i j x ^ 2 := by positivity
  linarith

/-- The scaling of the energy. -/
private lemma indexEnergy_dil {r₀ : ℝ} (hr : 0 < r₀) (h : ℝ) (G : Fin 3 → Fin 2 → ℝ² → ℝ)
    (H : Fin 3 → Fin 2 → Fin 2 → ℝ² → ℝ) :
    ENNReal.ofReal (r₀ ^ 2) * indexEnergy 1 (h / r₀) (fun α i x ↦ G α i (0 + r₀ • x))
      (fun α i j x ↦ r₀ * H α i j (0 + r₀ • x)) = indexEnergy r₀ h G H := by
  let g : ℝ² → ℝ≥0∞ := fun x ↦ ENNReal.ofReal
    ((∑ i, ∑ j, ((∑ α, G α i x * G α j x) - if i = j then 1 else 0) ^ 2) +
      h ^ 2 * ∑ α, ∑ i, ∑ j, H α i j x ^ 2)
  have hT := Sobolev.affMap_measurableEmbedding (d := 2) (x₀ := 0) hr
  have h1 : indexEnergy 1 (h / r₀) (fun α i x ↦ G α i (0 + r₀ • x))
      (fun α i j x ↦ r₀ * H α i j (0 + r₀ • x)) =
        ∫⁻ x in ball 0 1, g (Sobolev.affMap 0 r₀ x) := by
    refine lintegral_congr fun x ↦ ?_
    simp only [g, Sobolev.affMap, mul_pow, ← Finset.mul_sum]
    congr 2
    rw [← mul_assoc, ← mul_pow, div_mul_cancel₀ _ hr.ne']
  rw [h1, ← Sobolev.affMap_preimage_ball (d := 2) (x₀ := 0) hr, ← hT.lintegral_map,
    ← hT.restrict_map, Sobolev.affMap_map_volume hr, Measure.restrict_smul, lintegral_smul_measure,
    smul_eq_mul, ← mul_assoc, ← ENNReal.ofReal_mul (by positivity), finrank_euclideanSpace,
    Fintype.card_fin, abs_of_pos (by positivity), mul_inv_cancel₀ (by positivity),
    ENNReal.ofReal_one, one_mul]
  rfl

/-- The scaling of Sobolev maps. -/
private lemma IsW22Disk.dil {r₀ : ℝ} (hr : 0 < r₀) {u : ℝ² → ℝ³}
    {G : ℝ² → Matrix (Fin 3) (Fin 2) ℝ} {H : Fin 3 → ℝ² → Matrix (Fin 2) (Fin 2) ℝ}
    (h : IsW22Disk r₀ u G H) :
    LogConfinementSobolev.IsW22Disk 1 (fun x ↦ r₀⁻¹ • u (0 + r₀ • x))
      (fun α i x ↦ G (0 + r₀ • x) α i) (fun α i j x ↦ r₀ * H α (0 + r₀ • x) i j) := by
  have hb := Sobolev.affMap_preimage_ball (d := 2) (x₀ := 0) hr
  refine ⟨?_, fun α i ↦ ?_, fun α i j ↦ ?_, fun α i ↦ ?_, fun α i j ↦ ?_⟩
  · refine (h.continuousOn.comp (by fun_prop) fun x hx ↦ ?_).const_smul r₀⁻¹
    rw [mem_closedBall_zero_iff] at hx ⊢
    rw [zero_add, norm_smul, Real.norm_of_nonneg hr.le]
    exact mul_le_of_le_one_right hr.le hx
  · have h1 := Sobolev.HasWeakPartialDeriv.comp_affine (d := 2) (x₀ := 0) hr (h.grad α i)
    rw [hb] at h1
    intro φ p1 p2 p3
    have h2 := congrArg (fun t ↦ r₀⁻¹ * t) (h1 φ p1 p2 p3)
    simp only [mul_neg, ← integral_const_mul, ← mul_assoc, inv_mul_cancel₀ hr.ne', one_mul] at h2
    exact h2
  · have h1 := Sobolev.HasWeakPartialDeriv.comp_affine (d := 2) (x₀ := 0) hr (h.hess α i j)
    rw [hb] at h1
    exact h1
  · have h1 := Sobolev.MemLp.comp_affMap (d := 2) (x₀ := 0) hr (h.grad_L2 α i)
    rwa [hb] at h1
  · have h1 := Sobolev.MemLp.comp_affMap (d := 2) (x₀ := 0) hr (h.hess_L2 α i j)
    rw [hb] at h1
    exact h1.const_mul r₀

/-- **Theorem 1.1, the lower bound in (1.3)**, from the theorem of S. Conti and P. Dondl. -/
theorem confinementLowerBound_of_logConfinement
    (hLC : LogConfinementSobolev.ConfinedDiscSobolev) : ConfinementLowerBound := by
  intro η h0 h1
  obtain ⟨c, hc, hLC⟩ := hLC η h0 h1
  refine ⟨c / 41, by positivity, fun r₀ h hh hr u G H hu hb ↦ ?_⟩
  have hr0 : 0 < r₀ := hh.trans_le hr
  have h2 := hLC (h / r₀) (by positivity) ((div_le_one hr0).2 hr) _ _ _ (hu.dil hr0)
    fun x hx ↦ by
      have h3 := hb (x := 0 + r₀ • x) (by
        rw [mem_closedBall_zero_iff] at hx ⊢
        rw [zero_add, norm_smul, Real.norm_of_nonneg hr0.le]
        exact mul_le_of_le_one_right hr0.le hx)
      rw [mem_closedBall_zero_iff] at h3
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hr0.le), inv_mul_le_iff₀ hr0]
      linarith
  have h3 := h2.trans (plateEnergy_le _ _ _)
  have h4 : ENNReal.ofReal (c / 41 * h ^ 2 * log (r₀ / h)) = ENNReal.ofReal (r₀ ^ 2 / 41) *
      ENNReal.ofReal (c * (h / r₀) ^ 2 * log (1 / (h / r₀))) := by
    rw [← ENNReal.ofReal_mul (by positivity), one_div_div]
    congr 1
    field_simp
  rw [h4, sobolevEnergy_eq, ← indexEnergy_dil hr0]
  refine (mul_le_mul_right h3 _).trans (le_of_eq ?_)
  rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity), div_mul_cancel₀ _ (by norm_num)]

end Confinement
