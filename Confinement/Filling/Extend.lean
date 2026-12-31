/-
Copyright (c) 2026 Sergio Conti, Francesco Maggi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sergio Conti, Francesco Maggi
-/
import Confinement.Tools.Kirszbraun
import Confinement.Filling.Chord

/-!
# Extension of strictly short pairs

[CM], proof of Lemma 5.1, "Extension". A pair on a set `s` with `Γ(q,q') ≥ c |q - q'|²` extends to a
pair on the plane with the same property. In the coordinates `X = (q + v) / 2`,
`Y = ((q - v) / 2, g)` this is Kirszbraun's theorem for maps from `ℝ²` to `ℝ³`.
-/

open Set Metric Filter Topology
open scoped NNReal

namespace Confinement

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)

local notation "𝔼³" => EuclideanSpace ℝ (Fin 3)

lemma normSq3 (y : 𝔼³) : ‖y‖ ^ 2 = y 0 ^ 2 + y 1 ^ 2 + y 2 ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
  simp

/-- The first two components. -/
noncomputable def pr2 : 𝔼³ →L[ℝ] ℝ² :=
  ((EuclideanSpace.equiv (Fin 2) ℝ).symm : (Fin 2 → ℝ) →L[ℝ] ℝ²).comp
    (ContinuousLinearMap.pi ![EuclideanSpace.proj 0, EuclideanSpace.proj 1])

@[simp] lemma pr2_zero (y : 𝔼³) : pr2 y 0 = y 0 := rfl

@[simp] lemma pr2_one (y : 𝔼³) : pr2 y 1 = y 1 := rfl

lemma norm_pr2_le (y : 𝔼³) : ‖pr2 y‖ ≤ ‖y‖ := by
  refine abs_le_of_sq_le_sq' ?_ (norm_nonneg _) |>.2
  rw [normSq, normSq3, pr2_zero, pr2_one]
  nlinarith [sq_nonneg (y 2)]

/-- **Extension of strictly short pairs.** The constants depend only on `c` and on the Lipschitz
constant `L`. -/
theorem exists_extend {c L : ℝ} (hc : 0 < c) (hL : 0 ≤ L) :
    ∃ (c' : ℝ) (K : ℝ≥0), 0 < c' ∧ ∀ (s : Set ℝ²) (g : ℝ² → ℝ) (V : ℝ² → ℝ²),
      (∀ q ∈ s, ∀ q' ∈ s, ‖V q - V q'‖ ≤ L * ‖q - q'‖) →
      (∀ q ∈ s, ∀ q' ∈ s, c * ‖q - q'‖ ^ 2 ≤ Gam g (comps V) q q') →
      ∃ (g' : ℝ² → ℝ) (V' : ℝ² → ℝ²), LipschitzWith K g' ∧ LipschitzWith K V' ∧
        (∀ q ∈ s, g' q = g q ∧ V' q = V q) ∧
        ∀ q q', c' * ‖q - q'‖ ^ 2 ≤ Gam g' (comps V') q q' := by
  -- the contraction factor
  set B := (1 + L) ^ 2 + 4 * c with hB
  have hB0 : 0 < B := by positivity
  set κ := √(1 - 4 * c / B) with hκ
  have h41 : 4 * c / B ≤ 1 := by rw [div_le_one hB0]; nlinarith [sq_nonneg (1 + L)]
  have hκ2 : κ ^ 2 = 1 - 4 * c / B := Real.sq_sqrt (by linarith)
  have hκ0 : 0 ≤ κ := Real.sqrt_nonneg _
  have hcB : 0 < 4 * c / B := by positivity
  have hκ1 : κ < 1 := by nlinarith
  refine ⟨(1 - κ ^ 2) / 4, ⟨2 / (1 - κ), by have : 0 < 1 - κ := by linarith
                                            positivity⟩, by nlinarith, fun s g V hV hG ↦ ?_⟩
  set X : ℝ² → ℝ² := fun q ↦ (1 / 2 : ℝ) • (q + V q) with hX
  set Y : ℝ² → 𝔼³ := fun q ↦ !₂[(q 0 - V q 0) / 2, (q 1 - V q 1) / 2, g q] with hY
  have hXY : ∀ q q', ‖X q - X q'‖ ^ 2 - ‖Y q - Y q'‖ ^ 2 = Gam g (comps V) q q' := fun q q' ↦ by
    rw [normSq, normSq3]
    simp [hX, hY, Gam, comps]
    ring
  have hXle : ∀ q ∈ s, ∀ q' ∈ s, ‖X q - X q'‖ ≤ (1 + L) / 2 * ‖q - q'‖ := fun q hq q' hq' ↦ by
    have h1 : X q - X q' = (1 / 2 : ℝ) • ((q - q') + (V q - V q')) := by
      simp only [hX]
      module
    rw [h1, norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num)]
    have := norm_add_le (q - q') (V q - V q')
    have := hV q hq q' hq'
    linarith
  have hYle : ∀ q ∈ s, ∀ q' ∈ s, ‖Y q - Y q'‖ ≤ κ * ‖X q - X q'‖ := fun q hq q' hq' ↦ by
    refine abs_le_of_sq_le_sq' ?_ (by positivity) |>.2
    have h1 := hXY q q'
    have h2 := hG q hq q' hq'
    have h3 := pow_le_pow_left₀ (norm_nonneg _) (hXle q hq q' hq') 2
    have h4 : 4 * c / B * ‖X q - X q'‖ ^ 2 ≤ c * ‖q - q'‖ ^ 2 := by
      rw [div_mul_eq_mul_div, div_le_iff₀ hB0]
      have h5 : 0 ≤ c * (4 * c * ‖q - q'‖ ^ 2) := by positivity
      have h6 : c * ‖X q - X q'‖ ^ 2 ≤ c * ((1 + L) / 2 * ‖q - q'‖) ^ 2 := by gcongr
      rw [hB]
      nlinarith
    rw [mul_pow, hκ2]
    linarith
  have hinj : InjOn X s := fun q hq q' hq' h ↦ by
    have h1 := hXY q q'
    have h2 := hG q hq q' hq'
    rw [h, sub_self, norm_zero] at h1
    have h3 : ‖q - q'‖ ^ 2 ≤ 0 := by nlinarith [sq_nonneg ‖Y q - Y q'‖]
    have h4 : ‖q - q'‖ = 0 := by nlinarith [norm_nonneg (q - q')]
    exact sub_eq_zero.1 (norm_eq_zero.1 h4)
  -- the extension
  set κ' : ℝ≥0 := ⟨κ, hκ0⟩ with hκ'
  obtain ⟨E, hE, hEs⟩ := kirszbraun 2 3 κ' (X '' s) (Y ∘ Function.invFunOn X s) (by
    refine LipschitzOnWith.of_dist_le_mul ?_
    rintro _ ⟨q, hq, rfl⟩ _ ⟨q', hq', rfl⟩
    simp only [Function.comp_apply]
    rw [hinj.leftInvOn_invFunOn hq, hinj.leftInvOn_invFunOn hq', dist_eq_norm, dist_eq_norm]
    exact hYle q hq q' hq')
  have hE' : ∀ q ∈ s, E (X q) = Y q := fun q hq ↦ by
    rw [← hEs (mem_image_of_mem X hq), Function.comp_apply, hinj.leftInvOn_invFunOn hq]
  have hEd : ∀ x x', ‖E x - E x'‖ ≤ κ * ‖x - x'‖ := fun x x' ↦ by
    have h1 := hE.dist_le_mul x x'
    rw [dist_eq_norm, dist_eq_norm] at h1
    exact h1
  have hpd : ∀ x x', ‖pr2 (E x) - pr2 (E x')‖ ≤ κ * ‖x - x'‖ := fun x x' ↦ by
    rw [← map_sub]
    exact (norm_pr2_le _).trans (hEd x x')
  -- the change of variables
  have hA : ApproximatesLinearOn (fun x ↦ x + pr2 (E x))
      ((ContinuousLinearEquiv.refl ℝ ℝ² : ℝ² ≃L[ℝ] ℝ²) : ℝ² →L[ℝ] ℝ²) univ κ' := by
    intro x _ x' _
    have h1 : x + pr2 (E x) - (x' + pr2 (E x')) - (x - x') = pr2 (E x) - pr2 (E x') := by abel
    change ‖x + pr2 (E x) - (x' + pr2 (E x')) - (x - x')‖ ≤ κ * ‖x - x'‖
    rw [h1]
    exact hpd x x'
  have hcond : Subsingleton ℝ² ∨ κ' <
      ‖((ContinuousLinearEquiv.refl ℝ ℝ² : ℝ² ≃L[ℝ] ℝ²).symm : ℝ² →L[ℝ] ℝ²)‖₊⁻¹ := by
    right
    have h1 : ‖((ContinuousLinearEquiv.refl ℝ ℝ² : ℝ² ≃L[ℝ] ℝ²).symm : ℝ² →L[ℝ] ℝ²)‖₊ = 1 := by
      ext
      exact ContinuousLinearMap.norm_id
    rw [h1, inv_one]
    exact_mod_cast hκ1
  set T := hA.toHomeomorph _ hcond with hT
  have hTx : ∀ x, T x = x + pr2 (E x) := fun _ ↦ rfl
  have hTs : ∀ q, T.symm q + pr2 (E (T.symm q)) = q := fun q ↦ by
    rw [← hTx, T.apply_symm_apply]
  have hinv : ∀ q ∈ s, T.symm q = X q := fun q hq ↦ by
    rw [T.symm_apply_eq, hTx, hE' q hq]
    ext j
    fin_cases j <;> simp [hX, hY] <;> ring
  have hlow : ∀ q q', (1 - κ) * ‖T.symm q - T.symm q'‖ ≤ ‖q - q'‖ := fun q q' ↦ by
    have h1 := hpd (T.symm q) (T.symm q')
    have h2 : T.symm q - T.symm q' =
        (q - q') - (pr2 (E (T.symm q)) - pr2 (E (T.symm q'))) := by
      calc _ = (T.symm q + pr2 (E (T.symm q))) - (T.symm q' + pr2 (E (T.symm q'))) -
            (pr2 (E (T.symm q)) - pr2 (E (T.symm q'))) := by abel
        _ = _ := by rw [hTs, hTs]
    have h3 : ‖T.symm q - T.symm q'‖ ≤
        ‖q - q'‖ + ‖pr2 (E (T.symm q)) - pr2 (E (T.symm q'))‖ := by
      conv_lhs => rw [h2]
      exact norm_sub_le _ _
    linarith
  have hup : ∀ q q', ‖q - q'‖ ≤ 2 * ‖T.symm q - T.symm q'‖ := fun q q' ↦ by
    have h1 := hpd (T.symm q) (T.symm q')
    have h2 : q - q' = (T.symm q - T.symm q') +
        (pr2 (E (T.symm q)) - pr2 (E (T.symm q'))) := by
      calc _ = (T.symm q + pr2 (E (T.symm q))) - (T.symm q' + pr2 (E (T.symm q'))) := by
            rw [hTs, hTs]
        _ = _ := by abel
    calc _ = ‖(T.symm q - T.symm q') + (pr2 (E (T.symm q)) - pr2 (E (T.symm q')))‖ := by rw [← h2]
      _ ≤ _ := norm_add_le _ _
      _ ≤ _ := by nlinarith [norm_nonneg (T.symm q - T.symm q')]
  have h1κ : 0 < 1 - κ := by linarith
  refine ⟨fun q ↦ E (T.symm q) 2, fun q ↦ T.symm q - pr2 (E (T.symm q)), ?_, ?_,
    fun q hq ↦ ?_, fun q q' ↦ ?_⟩
  · refine LipschitzWith.of_dist_le_mul fun q q' ↦ ?_
    have h1 : |E (T.symm q) 2 - E (T.symm q') 2| ≤ ‖E (T.symm q) - E (T.symm q')‖ := by
      simpa using PiLp.norm_apply_le (E (T.symm q) - E (T.symm q')) 2
    rw [Real.dist_eq, dist_eq_norm]
    change _ ≤ 2 / (1 - κ) * ‖q - q'‖
    rw [div_mul_eq_mul_div, le_div_iff₀ h1κ]
    have h2 := hEd (T.symm q) (T.symm q')
    nlinarith [hlow q q', norm_nonneg (T.symm q - T.symm q'), norm_nonneg (q - q')]
  · refine LipschitzWith.of_dist_le_mul fun q q' ↦ ?_
    rw [dist_eq_norm, dist_eq_norm]
    change _ ≤ 2 / (1 - κ) * ‖q - q'‖
    rw [div_mul_eq_mul_div, le_div_iff₀ h1κ, sub_sub_sub_comm]
    have h2 := hpd (T.symm q) (T.symm q')
    have h3 := norm_sub_le (T.symm q - T.symm q') (pr2 (E (T.symm q)) - pr2 (E (T.symm q')))
    have h4 : κ * ‖T.symm q - T.symm q'‖ ≤ 1 * ‖T.symm q - T.symm q'‖ := by gcongr
    have h5 := mul_le_mul_of_nonneg_right (h3.trans (add_le_add le_rfl (h2.trans h4))) h1κ.le
    have h6 := hlow q q'
    linarith
  · change E (T.symm q) 2 = g q ∧ T.symm q - pr2 (E (T.symm q)) = V q
    rw [hinv q hq, hE' q hq]
    refine ⟨by simp [hY], ?_⟩
    ext j
    fin_cases j <;> simp [hX, hY] <;> ring
  · have h1 := pow_le_pow_left₀ (norm_nonneg _) (hEd (T.symm q) (T.symm q')) 2
    have h2 := pow_le_pow_left₀ (norm_nonneg _) (hup q q') 2
    have h0 : ∀ q, q 0 = T.symm q 0 + E (T.symm q) 0 := fun q ↦
      (congrArg (fun z : ℝ² ↦ z 0) (hTs q)).symm
    have h0' : ∀ q, q 1 = T.symm q 1 + E (T.symm q) 1 := fun q ↦
      (congrArg (fun z : ℝ² ↦ z 1) (hTs q)).symm
    have h3 : Gam (fun q ↦ E (T.symm q) 2) (comps fun q ↦ T.symm q - pr2 (E (T.symm q))) q q' =
        ‖T.symm q - T.symm q'‖ ^ 2 - ‖E (T.symm q) - E (T.symm q')‖ ^ 2 := by
      rw [normSq, normSq3]
      simp only [Gam, comps, PiLp.sub_apply, pr2_zero, pr2_one]
      rw [h0 q, h0 q', h0' q, h0' q']
      ring
    rw [h3]
    have h4 : 0 ≤ 1 - κ ^ 2 := by nlinarith
    nlinarith

end Confinement
