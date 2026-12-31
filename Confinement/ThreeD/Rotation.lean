/-
Copyright (c) 2026 Sergio Conti, Francesco Maggi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sergio Conti, Francesco Maggi
-/
import Confinement.Tools.Index

/-!
# The distance from `SO(3)`

[CM], proof of (2.16), the algebraic part. If the metric of two vectors `a, b ∈ ℝ³` is close to the
identity then `(a, b, a × b)` is close to a rotation. Instead of the polar decomposition we take the
rotation with columns `a/|a|`, `ν × a/|a|`, `ν`, where `ν` is the unit normal.
-/

open Matrix

namespace Confinement

local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)

/-- The rotation with first column `x` and third column `u`. -/
private lemma rotation {x₀ x₁ x₂ u₀ u₁ u₂ : ℝ} (h1 : x₀ ^ 2 + x₁ ^ 2 + x₂ ^ 2 = 1)
    (h2 : u₀ ^ 2 + u₁ ^ 2 + u₂ ^ 2 = 1) (h3 : x₀ * u₀ + x₁ * u₁ + x₂ * u₂ = 0) :
    let R : Matrix (Fin 3) (Fin 3) ℝ := !![x₀, u₁ * x₂ - u₂ * x₁, u₀;
      x₁, u₂ * x₀ - u₀ * x₂, u₁; x₂, u₀ * x₁ - u₁ * x₀, u₂]
    Rᵀ * R = 1 ∧ R.det = 1 := by
  have h4 : (u₁ * x₂ - u₂ * x₁) ^ 2 + (u₂ * x₀ - u₀ * x₂) ^ 2 + (u₀ * x₁ - u₁ * x₀) ^ 2 = 1 := by
    linear_combination (u₀ ^ 2 + u₁ ^ 2 + u₂ ^ 2) * h1 + h2 -
      (x₀ * u₀ + x₁ * u₁ + x₂ * u₂) * h3
  refine ⟨?_, ?_⟩
  · ext i j
    fin_cases i <;> fin_cases j <;>
      simp only [transpose_of, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue,
        Matrix.mul_apply, of_apply, cons_val', cons_val_zero, cons_val_one, cons_val_fin_one,
        cons_val, Fin.sum_univ_three, ne_eq, zero_ne_one, one_ne_zero, Fin.reduceEq,
        not_false_eq_true, one_apply_eq, one_apply_ne] <;>
      first
        | linear_combination h1
        | linear_combination h2
        | linear_combination h3
        | linear_combination h4
        | ring
  · rw [Matrix.det_fin_three]
    simp
    linear_combination h4

private lemma sq_sub_one_le {p A : ℝ} (hp : 0 ≤ p) (h : p ^ 2 = A) :
    (p - 1) ^ 2 ≤ (A - 1) ^ 2 := by
  have : (A - 1) ^ 2 = (p - 1) ^ 2 * (p + 1) ^ 2 := by rw [← h]; ring
  rw [this]
  exact le_mul_of_one_le_right (sq_nonneg _) (one_le_pow₀ (by linarith))

private lemma normal_aux {A B P s : ℝ} (hs : (A - 1) ^ 2 + 2 * P ^ 2 + (B - 1) ^ 2 = s)
    (hs1 : s ≤ 1 / 4) :
    (A * B - P ^ 2 - 1) ^ 2 ≤ 5 * (A - 1) ^ 2 + 4 * (B - 1) ^ 2 + P ^ 2 / 2 := by
  obtain ⟨x, hx⟩ : ∃ x, x = A - 1 := ⟨_, rfl⟩
  obtain ⟨y, hy⟩ : ∃ y, y = B - 1 := ⟨_, rfl⟩
  have h0 : A * B - P ^ 2 - 1 = x * y + x + y - P ^ 2 := by rw [hx, hy]; ring
  rw [← hx, ← hy] at hs
  rw [h0, ← hx, ← hy]
  have q1 : (x * y + x + y - P ^ 2) ^ 2 + ((x * y - x) ^ 2 + (x * y - y) ^ 2 +
      (x * y + P ^ 2) ^ 2 + (x - y) ^ 2 + (x + P ^ 2) ^ 2 + (y + P ^ 2) ^ 2) =
      4 * (x ^ 2 * y ^ 2 + x ^ 2 + y ^ 2 + P ^ 2 * P ^ 2) := by ring
  have q0 : 0 ≤ (x * y - x) ^ 2 + (x * y - y) ^ 2 +
      (x * y + P ^ 2) ^ 2 + (x - y) ^ 2 + (x + P ^ 2) ^ 2 + (y + P ^ 2) ^ 2 := by positivity
  have hx2 := sq_nonneg x
  have hy2 := sq_nonneg y
  have hP2 := sq_nonneg P
  have q2 : x ^ 2 * y ^ 2 ≤ x ^ 2 * (1 / 4) := by gcongr; linarith
  have q3 : P ^ 2 * P ^ 2 ≤ P ^ 2 * (1 / 8) := by gcongr; linarith
  linarith

private lemma final_aux {A B P s w : ℝ} (hs : (A - 1) ^ 2 + 2 * P ^ 2 + (B - 1) ^ 2 = s)
    (hs1 : s ≤ 1 / 4) (hw0 : 0 ≤ w) (hw1 : w ≤ 2 * P ^ 2) :
    (A - 1) ^ 2 + (w + (B - w - 1) ^ 2) +
      (5 * (A - 1) ^ 2 + 4 * (B - 1) ^ 2 + P ^ 2 / 2) ≤ 6 * s := by
  have hA2 := sq_nonneg (A - 1)
  have hB2 := sq_nonneg (B - 1)
  have hP2 := sq_nonneg P
  have h1 : w * w ≤ 2 * P ^ 2 * (1 / 4) := mul_le_mul hw1 (by linarith) hw0 (by positivity)
  have h2 : (B - w - 1) ^ 2 + (B - 1 + w) ^ 2 = 2 * (B - 1) ^ 2 + 2 * (w * w) := by ring
  linarith [sq_nonneg (B - 1 + w)]

/-- If the metric of `a, b` is close to the identity then `(a, b, a × b)` is close to a rotation. -/
lemma exists_rotation (a b : Fin 3 → ℝ) {A B P s : ℝ} (hA : A = a 0 ^ 2 + a 1 ^ 2 + a 2 ^ 2)
    (hB : B = b 0 ^ 2 + b 1 ^ 2 + b 2 ^ 2) (hP : P = a 0 * b 0 + a 1 * b 1 + a 2 * b 2)
    (hs : (A - 1) ^ 2 + 2 * P ^ 2 + (B - 1) ^ 2 = s) (hs1 : s ≤ 1 / 4) :
    ∃ R : Matrix (Fin 3) (Fin 3) ℝ, Rᵀ * R = 1 ∧ R.det = 1 ∧
      (∑ α, (a α - R α 0) ^ 2) + (∑ α, (b α - R α 1) ^ 2) +
        ((a 1 * b 2 - a 2 * b 1 - R 0 2) ^ 2 + (a 2 * b 0 - a 0 * b 2 - R 1 2) ^ 2 +
          (a 0 * b 1 - a 1 * b 0 - R 2 2) ^ 2) ≤ 6 * s := by
  have hA1 : 1 / 2 ≤ A := by nlinarith [sq_nonneg P, sq_nonneg (B - 1)]
  have hB1 : 1 / 2 ≤ B := by nlinarith [sq_nonneg P, sq_nonneg (A - 1)]
  have hP1 : P ^ 2 ≤ 1 / 8 := by nlinarith [sq_nonneg (A - 1), sq_nonneg (B - 1)]
  obtain ⟨N, hN⟩ : ∃ N, N = A * B - P ^ 2 := ⟨_, rfl⟩
  have hN0 : 0 < N := by nlinarith
  obtain ⟨p, hp⟩ : ∃ p, p = √A := ⟨_, rfl⟩
  obtain ⟨m, hm⟩ : ∃ m, m = √N := ⟨_, rfl⟩
  have hp0 : 0 < p := hp ▸ Real.sqrt_pos.2 (by linarith)
  have hm0 : 0 < m := hm ▸ Real.sqrt_pos.2 hN0
  have hp2 : p ^ 2 = A := hp ▸ Real.sq_sqrt (by linarith)
  have hm2 : m ^ 2 = N := hm ▸ Real.sq_sqrt hN0.le
  obtain ⟨n₀, h0⟩ : ∃ n₀, n₀ = a 1 * b 2 - a 2 * b 1 := ⟨_, rfl⟩
  obtain ⟨n₁, h1⟩ : ∃ n₁, n₁ = a 2 * b 0 - a 0 * b 2 := ⟨_, rfl⟩
  obtain ⟨n₂, h2⟩ : ∃ n₂, n₂ = a 0 * b 1 - a 1 * b 0 := ⟨_, rfl⟩
  have hNn : n₀ ^ 2 + n₁ ^ 2 + n₂ ^ 2 = N := by rw [hN, hA, hB, hP, h0, h1, h2]; ring
  have e1 : (a 0 / p) ^ 2 + (a 1 / p) ^ 2 + (a 2 / p) ^ 2 = 1 := by
    field_simp
    rw [hp2, hA]
  have e2 : (n₀ / m) ^ 2 + (n₁ / m) ^ 2 + (n₂ / m) ^ 2 = 1 := by
    field_simp
    rw [hm2, hNn]
  have e3 : a 0 / p * (n₀ / m) + a 1 / p * (n₁ / m) + a 2 / p * (n₂ / m) = 0 := by
    field_simp
    rw [h0, h1, h2]
    ring
  obtain ⟨hR1, hR2⟩ := rotation e1 e2 e3
  refine ⟨_, hR1, hR2, ?_⟩
  simp only [Fin.sum_univ_three, ← h0, ← h1, ← h2]
  simp only [of_apply, cons_val', cons_val_zero, cons_val_one, cons_val_two, Nat.succ_eq_add_one,
    Nat.reduceAdd, tail_cons, head_cons, cons_val_fin_one, head_fin_const, empty_val']
  -- the three columns
  have f1 : (a 0 - a 0 / p) ^ 2 + (a 1 - a 1 / p) ^ 2 + (a 2 - a 2 / p) ^ 2 = (p - 1) ^ 2 := by
    have : (a 0 - a 0 / p) ^ 2 + (a 1 - a 1 / p) ^ 2 + (a 2 - a 2 / p) ^ 2 =
        (a 0 ^ 2 + a 1 ^ 2 + a 2 ^ 2) * ((p - 1) / p) ^ 2 := by field_simp
    rw [this, ← hA, ← hp2]
    field_simp
  have f3 : (n₀ - n₀ / m) ^ 2 + (n₁ - n₁ / m) ^ 2 + (n₂ - n₂ / m) ^ 2 = (m - 1) ^ 2 := by
    have : (n₀ - n₀ / m) ^ 2 + (n₁ - n₁ / m) ^ 2 + (n₂ - n₂ / m) ^ 2 =
        (n₀ ^ 2 + n₁ ^ 2 + n₂ ^ 2) * ((m - 1) / m) ^ 2 := by field_simp
    rw [this, hNn, ← hm2]
    field_simp
  obtain ⟨c₀, hc0⟩ : ∃ c, c = n₁ / m * (a 2 / p) - n₂ / m * (a 1 / p) := ⟨_, rfl⟩
  obtain ⟨c₁, hc1⟩ : ∃ c, c = n₂ / m * (a 0 / p) - n₀ / m * (a 2 / p) := ⟨_, rfl⟩
  obtain ⟨c₂, hc2⟩ : ∃ c, c = n₀ / m * (a 1 / p) - n₁ / m * (a 0 / p) := ⟨_, rfl⟩
  have g1 : c₀ ^ 2 + c₁ ^ 2 + c₂ ^ 2 = 1 := by
    rw [hc0, hc1, hc2]
    linear_combination ((n₀ / m) ^ 2 + (n₁ / m) ^ 2 + (n₂ / m) ^ 2) * e1 + e2 -
      (a 0 / p * (n₀ / m) + a 1 / p * (n₁ / m) + a 2 / p * (n₂ / m)) * e3
  have g2 : b 0 * c₀ + b 1 * c₁ + b 2 * c₂ = m / p := by
    have : b 0 * c₀ + b 1 * c₁ + b 2 * c₂ = (n₀ ^ 2 + n₁ ^ 2 + n₂ ^ 2) / (m * p) := by
      rw [hc0, hc1, hc2]
      field_simp
      rw [h0, h1, h2]
      ring
    rw [this, hNn, ← hm2]
    field_simp
  have g3 : B - (m / p) ^ 2 = P ^ 2 / A := by
    rw [div_pow, hm2, hp2, hN]
    field_simp
    ring
  have f2 : (b 0 - c₀) ^ 2 + (b 1 - c₁) ^ 2 + (b 2 - c₂) ^ 2 = P ^ 2 / A + (m / p - 1) ^ 2 := by
    rw [← g3, hB]
    linear_combination g1 - 2 * g2
  rw [← hc0, ← hc1, ← hc2, f1, f2, f3]
  have k1 := sq_sub_one_le hp0.le hp2
  have k3 := sq_sub_one_le hm0.le hm2
  have k2 := sq_sub_one_le (div_pos hm0 hp0).le (show (m / p) ^ 2 = B - P ^ 2 / A by linarith)
  have k5 := normal_aux hs hs1
  rw [← hN] at k5
  have k6 := final_aux hs hs1 (w := P ^ 2 / A) (by positivity) (by
    rw [div_le_iff₀ (by linarith)]
    nlinarith only [sq_nonneg P, hA1])
  clear * - k1 k2 k3 k5 k6
  linarith

private lemma mem_nonneg {A : Matrix (Fin 3) (Fin 3) ℝ} {d : ℝ}
    (hd : d ∈ {d | ∃ R : Matrix (Fin 3) (Fin 3) ℝ, Rᵀ * R = 1 ∧ R.det = 1 ∧
      d = ∑ α, ∑ k, (A α k - R α k) ^ 2}) : 0 ≤ d := by
  obtain ⟨R, -, -, rfl⟩ := hd
  positivity

lemma distSqSO3_le {A R : Matrix (Fin 3) (Fin 3) ℝ} (h1 : Rᵀ * R = 1) (h2 : R.det = 1) :
    distSqSO3 A ≤ ∑ α, ∑ k, (A α k - R α k) ^ 2 := by
  rw [distSqSO3_eq]
  exact csInf_le ⟨0, fun _ hd ↦ mem_nonneg hd⟩ ⟨R, h1, h2, rfl⟩

/-- A linear map with distance less than one from `SO(3)` is injective. -/
lemma injective_of_distSqSO3_lt {ψ : ℝ³ → ℝ³} {z : ℝ³} (h : distSqSO3 (grad ψ z) < 1) :
    Function.Injective (fderiv ℝ ψ z) := by
  rw [distSqSO3_eq] at h
  set L := fderiv ℝ ψ z
  obtain ⟨d, ⟨R, h1, -, rfl⟩, hd⟩ := exists_lt_of_csInf_lt
    (⟨_, 1, by simp, by simp, rfl⟩ : Set.Nonempty {d | ∃ R : Matrix (Fin 3) (Fin 3) ℝ,
      Rᵀ * R = 1 ∧ R.det = 1 ∧ d = ∑ α, ∑ k, (L (EuclideanSpace.single k 1) α - R α k) ^ 2}) h
  refine (injective_iff_map_eq_zero L).2 fun v hv ↦ ?_
  have hL : ∀ α, ∑ k, v k * L (EuclideanSpace.single k 1) α = 0 := fun α ↦ by
    have h3 : v = ∑ k, v k • (EuclideanSpace.single k 1 : ℝ³) := by
      ext i
      fin_cases i <;> simp [Fin.sum_univ_three]
    have h4 := congrArg (fun w : ℝ³ ↦ w α) hv
    rw [h3, map_sum] at h4
    simpa [Fin.sum_univ_three] using h4
  have hR : ∑ α, (∑ k, v k * R α k) ^ 2 = ∑ k, v k ^ 2 := by
    have r : ∀ i j, ∑ α, R α i * R α j = if i = j then 1 else 0 := fun i j ↦ by
      have := congrFun (congrFun h1 i) j
      simpa [Matrix.mul_apply, Matrix.one_apply] using this
    have r00 := r 0 0
    have r01 := r 0 1
    have r02 := r 0 2
    have r11 := r 1 1
    have r12 := r 1 2
    have r22 := r 2 2
    simp [Fin.sum_univ_three] at r00 r01 r02 r11 r12 r22
    simp only [Fin.sum_univ_three]
    linear_combination v 0 ^ 2 * r00 + v 1 ^ 2 * r11 + v 2 ^ 2 * r22 + 2 * v 0 * v 1 * r01 +
      2 * v 0 * v 2 * r02 + 2 * v 1 * v 2 * r12
  have hle : ∑ k, v k ^ 2 ≤
      (∑ α, ∑ k, (L (EuclideanSpace.single k 1) α - R α k) ^ 2) * ∑ k, v k ^ 2 := by
    conv_lhs => rw [← hR]
    rw [mul_comm, Finset.mul_sum]
    refine Finset.sum_le_sum fun α _ ↦ ?_
    have h5 : ∑ k, v k * R α k = -∑ k, v k * (L (EuclideanSpace.single k 1) α - R α k) := by
      simp only [mul_sub, Finset.sum_sub_distrib, hL]
      ring
    rw [h5, neg_sq]
    exact Finset.sum_mul_sq_le_sq_mul_sq _ _ _
  have h0 : ∑ k, v k ^ 2 = 0 := by
    have : 0 ≤ ∑ k, v k ^ 2 := by positivity
    nlinarith
  ext i
  have := (Finset.sum_eq_zero_iff_of_nonneg fun k _ ↦ sq_nonneg (v k)).1 h0 i (Finset.mem_univ i)
  simpa using this

end Confinement
