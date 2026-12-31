/-
Copyright (c) 2026 Sergio Conti, Francesco Maggi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sergio Conti, Francesco Maggi
-/
import Confinement.Filling.Vertex

/-!
# The pair at the end of a side which meets the free part of the boundary

[CM], proof of Lemma 5.1. Here the pair along the side is joined with the given pair.
-/

open Set Metric Filter Topology
open scoped NNReal

namespace Confinement

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)

/-- The given pair is close to the exact pair next to a side, [CM], (H3). -/
structure NearSide (M : ℝ) (g : ℝ² → ℝ) (V : ℝ² → ℝ²) (GF : ℝ² → ℝ) (VF : ℝ² → ℝ²) (q : ℝ²) :
    Prop where
  val : |GF q - g q| ≤ M * q 1 ^ 2
  grad : ‖fderiv ℝ GF q - fderiv ℝ g q‖ ≤ M * q 1
  vec : ∀ k, |VF q k - V q k - 2 * (GF q - g q) * fderiv ℝ g q (e k)| ≤ M * q 1 ^ 3

lemma free_alg {M N y : ℝ} (hM : 1 ≤ M) (hN : 0 ≤ N) (hy : 0 < y)
    (hσ : N * (6 * M ^ 4 + 12 * M ^ 2 + 4 * N * M ^ 2) * (4 * M ^ 2) * y ≤ 1) (hy1 : y ≤ 1) :
    N * (2 * (3 * M ^ 4 * y ^ 3) + 2 * (3 * M * y) * (2 * M * y ^ 2) + N * (2 * M * y ^ 2) ^ 2) ≤
      1 / (2 * M ^ 2) * y ^ 2 / 2 := by
  have h1 : N * (2 * M * y ^ 2) ^ 2 ≤ 4 * N * M ^ 2 * y ^ 3 := by
    have : y ^ 4 ≤ y ^ 3 := pow_le_pow_of_le_one hy.le hy1 (by norm_num)
    calc _ = 4 * N * M ^ 2 * y ^ 4 := by ring
      _ ≤ _ := by gcongr
  have h2 : 1 / (2 * M ^ 2) * y ^ 2 / 2 = y ^ 2 / (4 * M ^ 2) := by field_simp; norm_num
  rw [h2, le_div_iff₀ (by positivity)]
  calc _ ≤ N * (2 * (3 * M ^ 4 * y ^ 3) + 2 * (3 * M * y) * (2 * M * y ^ 2) +
        4 * N * M ^ 2 * y ^ 3) * (4 * M ^ 2) := by gcongr
    _ = N * (6 * M ^ 4 + 12 * M ^ 2 + 4 * N * M ^ 2) * (4 * M ^ 2) * y * y ^ 2 := by ring
    _ ≤ 1 * y ^ 2 := by gcongr
    _ = _ := one_mul _

variable {M : ℝ}

/-- The pair at a free end. -/
theorem exists_free (hM : 1 ≤ M) {ρ : ℝ} (hρ : 0 < ρ) :
    ∃ ξ : ℝ → ℝ, (∀ t, 0 ≤ ξ t ∧ ξ t ≤ 1) ∧ (∀ t ≤ ρ / 2, ξ t = 1) ∧ (∀ t, ρ ≤ t → ξ t = 0) ∧
    ∃ σ c C K : ℝ, 0 < σ ∧ σ ≤ 1 ∧ 0 < c ∧ 0 < C ∧ 0 < K ∧
      ∀ (ℓ : ℝ) (g : ℝ² → ℝ) (V : ℝ² → ℝ²) (κ m : ℝ → ℝ), Side M ℓ g V κ m →
      ∀ (GF : ℝ² → ℝ) (VF : ℝ² → ℝ²) (q : ℝ²), q ∈ sideN M ℓ → 0 < q 0 → 0 < q 1 → q 1 ≤ σ →
        (q 0 < 2 * ρ → Germ (1 / M) M M M (q 1) GF VF q ∧ NearSide M g V GF VF q) →
        Germ c C K K (q 1) (bl (fun q ↦ ξ (q 0)) (ordG g κ) GF)
          (blV (fun q ↦ ξ (q 0)) (ordV g V κ m) VF) q := by
  obtain ⟨χ, Cχ, hCχ, hχ, hχ01, hχ0, hχ1, hχd⟩ := exists_chi
  obtain ⟨σ₁, K₁, hσ₁, hσ₁1, hK₁, hord⟩ := exists_ord_germ hM
  have hM0 : 0 < M := by linarith
  have hC0 : 0 < Cχ := by linarith
  refine ⟨fun t ↦ 1 - χ (2 / ρ * t), fun t ↦ ⟨by linarith [(hχ01 (2 / ρ * t)).2],
    by linarith [(hχ01 (2 / ρ * t)).1]⟩, fun t ht ↦ ?_, fun t ht ↦ ?_, ?_⟩
  · change 1 - χ (2 / ρ * t) = 1
    rw [hχ0 _ (by rw [div_mul_eq_mul_div, div_le_one hρ]; linarith), sub_zero]
  · change 1 - χ (2 / ρ * t) = 0
    rw [hχ1 _ (by rw [div_mul_eq_mul_div, le_div_iff₀ hρ]; linarith), sub_self]
  set N := 2 * Cχ / ρ + 1 with hN
  set N₂ := 4 * Cχ / ρ ^ 2 + 1 with hN₂
  have hN0 : 0 < N := by positivity
  have hN20 : 0 < N₂ := by positivity
  set Z := N * (6 * M ^ 4 + 12 * M ^ 2 + 4 * N * M ^ 2) * (4 * M ^ 2) with hZ
  have hZ0 : 0 < Z := by positivity
  set Q := 36 * M ^ 2 + 2 * M * N₂ + 12 * N * M + 28 * N * M ^ 4 + 2 * M * N with hQ
  have hQ0 : 0 < Q := by positivity
  set c := 1 / (2 * M ^ 2) with hc
  set Km := max K₁ M with hKm
  have hKm0 : 0 < Km := lt_max_of_lt_right hM0
  have hcM : c ≤ 1 / M := by
    rw [hc]
    exact one_div_le_one_div_of_le hM0 (by nlinarith)
  refine ⟨min σ₁ (1 / Z), c / 2, 2 * M ^ 2 + Q + c, 3 * Km + Q + 1, by positivity,
    (min_le_left _ _).trans hσ₁1, by positivity, by positivity, by positivity,
    fun ℓ g V κ m S GF VF q hqN hq0 hq1 hqσ hF ↦ ?_⟩
  have r1 := hqσ.trans (min_le_left _ _)
  have r2 : Z * q 1 ≤ 1 := by
    have := hqσ.trans (min_le_right _ _)
    rwa [le_div_iff₀ hZ0, mul_comm] at this
  obtain ⟨gP, dP⟩ := hord ℓ g V κ m S q hqN hq1 r1
  have gP' : Germ c (2 * M ^ 2) Km Km (q 1) (ordG g κ) (ordV g V κ m) q :=
    gP.mono (le_max_left _ _) (le_max_left _ _) le_rfl le_rfl
  rcases lt_or_ge ρ (q 0) with ht | ht
  · have hev : ∀ᶠ z : ℝ² in 𝓝 q, 1 - χ (2 / ρ * z 0) = 0 := by
      filter_upwards [continuousAt_const.eventually_lt (co 0).continuous.continuousAt ht]
        with z hz
      have hz' : ρ < z 0 := hz
      rw [hχ1 _ (by rw [div_mul_eq_mul_div, le_div_iff₀ hρ]; linarith), sub_self]
    have hc0 : 0 < c := by positivity
    refine (gP'.mono (by linarith) (by linarith) (by gcongr; linarith)
      (by gcongr; linarith)).congr (hev.mono fun z hz ↦ ?_) (hev.mono fun z hz ↦ ?_)
    · simp only [bl, hz]
      ring
    · simp [blV, hz]
  obtain ⟨gF, nF⟩ := hF (by linarith)
  have gF' : Germ c (2 * M ^ 2) Km Km (q 1) GF VF q :=
    gF.mono (le_max_right _ _) (le_max_right _ _) (by gcongr)
      (mul_le_mul_of_nonneg_right (by nlinarith) (sq_nonneg _))
  have jξ : Jet N N₂ (fun q : ℝ² ↦ 1 - χ (2 / ρ * q 0)) q := by
    have j1 := (jet_const (2 / ρ) q).mul (jet_co 0 q) le_rfl le_rfl
      (b := 2 / ρ) (b' := q 0) (by rw [abs_of_pos (by positivity)]) (by rw [abs_of_pos hq0])
      (δ := 1 / (2 * Cχ)) (by positivity)
    have hI : 2 / ρ * q 0 ∈ Icc (0 : ℝ) 3 := by
      refine ⟨by positivity, ?_⟩
      rw [div_mul_eq_mul_div, div_le_iff₀ hρ]
      linarith
    have j2 := (jet_const 1 q).sub (j1.comp (by
        simp only [mul_zero, Fin.isValue, add_zero, mul_one, one_div, mul_inv_rev, zero_add,
          inv_pos, Nat.ofNat_pos, mul_nonneg_iff_of_pos_right, inv_nonneg]
        positivity) hχ.contDiffAt (hχd _ hI).1
      (hχd _ hI).2 (δ := 1 / 2) (by norm_num))
    refine j2.mono ?_ (le_of_eq ?_)
    · rw [hN]
      have : Cχ * (2 / ρ) = 2 * Cχ / ρ := by ring
      linarith
    · rw [hN₂]
      field_simp
      ring
  obtain ⟨jL, vL⟩ := S.jet_L hM hqN hq1
  set y := q 1 with hy
  have hy1 : y ≤ 1 := r1.trans hσ₁1
  have dG : ‖fderiv ℝ (ordG g κ) q - fderiv ℝ g q‖ ≤ 3 * M * y := by
    have e1 : fderiv ℝ (ordG g κ) q = fderiv ℝ g q + fderiv ℝ (ordL κ) q :=
      ((S.jet_g hM hqN).diff.hasFDerivAt.add jL.diff.hasFDerivAt).fderiv
    rw [e1, add_sub_cancel_left]
    exact jL.d1
  have uB : |GF q - ordG g κ q| ≤ 2 * M * y ^ 2 := by
    rw [show GF q - ordG g κ q = (GF q - g q) - ordL κ q by rw [ordG]; ring]
    exact (abs_sub _ _).trans (by linarith [nF.val])
  have wB : ∀ k, |VF q k - ordV g V κ m q k - 2 * (GF q - ordG g κ q) * fderiv ℝ g q (e k)| ≤
      3 * M ^ 4 * y ^ 3 := fun k ↦ by
    have e1 : VF q k - ordV g V κ m q k - 2 * (GF q - ordG g κ q) * fderiv ℝ g q (e k) =
        (VF q k - V q k - 2 * (GF q - g q) * fderiv ℝ g q (e k)) - ordW κ m k q := by
      simp only [ordV, ordG]
      ring
    rw [e1]
    refine (abs_sub _ _).trans ((add_le_add (nF.vec k) (S.abs_W_le hM hqN hq1 k)).trans ?_)
    have h1 : M ≤ M ^ 4 := le_self_pow₀ hM (by norm_num)
    have : M * y ^ 3 ≤ M ^ 4 * y ^ 3 := by gcongr
    linarith
  have vB : ‖VF q - ordV g V κ m q‖ ≤ 14 * M ^ 4 * y ^ 2 := by
    have hk : ∀ k, |(VF q - ordV g V κ m q) k| ≤ 7 * M ^ 4 * y ^ 2 := fun k ↦ by
      have h1 := wB k
      have h2 : |fderiv ℝ g q (e k)| ≤ M := by
        simpa [e] using (fderiv ℝ g q).le_of_opNorm_le (S.grad_g q hqN) (e k)
      have h3 : |2 * (GF q - ordG g κ q) * fderiv ℝ g q (e k)| ≤ 2 * (2 * M * y ^ 2) * M := by
        rw [abs_mul, abs_mul, abs_two]
        gcongr
      have h4 : 3 * M ^ 4 * y ^ 3 ≤ 3 * M ^ 4 * y ^ 2 := by
        gcongr ?_ * ?_
        exact pow_le_pow_of_le_one hq1.le hy1 (by norm_num)
      have h5 : M ^ 2 * y ^ 2 ≤ M ^ 4 * y ^ 2 := by
        exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hM (by norm_num)) (sq_nonneg _)
      rw [PiLp.sub_apply]
      rw [abs_le] at h1 h3 ⊢
      constructor <;> linarith
    exact (vec_norm_le _).trans ((add_le_add (hk 0) (hk 1)).trans (le_of_eq (by ring)))
  have hyy : y ^ 2 ≤ 1 := pow_le_one₀ hq1.le hy1
  refine gP'.bl gF' hKm0.le (by positivity) jξ hN0 hN20.le
    (fun z ↦ ⟨by linarith [(hχ01 (2 / ρ * z 0)).2], by linarith [(hχ01 (2 / ρ * z 0)).1]⟩) dP
    (fderiv ℝ g q) (P := 3 * M * y) (u := 2 * M * y ^ 2) (w := 3 * M ^ 4 * y ^ 3)
    (v := 14 * M ^ 4 * y ^ 2) (Q := Q) (by positivity) dG ?_ uB wB vB
    (free_alg hM hN0.le hq1 r2 hy1) ?_ ?_ ?_
  · refine nF.grad.trans ?_
    have : 0 ≤ M * y := by positivity
    linarith
  · have h1 : 36 * M ^ 2 ≤ Q := by
      have : 0 ≤ 2 * M * N₂ + 12 * N * M + 28 * N * M ^ 4 + 2 * M * N := by positivity
      linarith
    calc _ = 36 * M ^ 2 * y ^ 2 := by ring
      _ ≤ _ := by gcongr
  · calc _ ≤ 2 * M * 1 * N₂ + 4 * N * (3 * M * 1) := by gcongr
      _ ≤ _ := by
        have : 0 ≤ 36 * M ^ 2 + 28 * N * M ^ 4 + 2 * M * N := by positivity
        linarith
  · calc _ ≤ 2 * N * (14 * M ^ 4 * 1) + 2 * M * 1 * N := by gcongr
      _ ≤ _ := by
        have : 0 ≤ 36 * M ^ 2 + 2 * M * N₂ + 12 * N * M := by positivity
        linarith

end Confinement
