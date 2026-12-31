/-
Copyright (c) 2026 Sergio Conti, Francesco Maggi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sergio Conti, Francesco Maggi
-/
import Confinement.Physical.Wave
import Confinement.Reduction.SmoothPair

/-!
# An exact pair with small displacement

[CM], Section 2.3. We correct two crossed corrugations. They are written directly in the variables
of the von Kármán equation. With the wave `w` and `P' = w'²`,
`F₀(q) = w(q₀) + w(N q₁) / N`,
`V₀(q) = (P(q₀) + 2 w'(q₀) w(N q₁) / N, P(N q₁) / N) + b² q`.
The only nonzero entry of `S(F₀, V₀) - b² Id` is `2 w''(q₀) w(N q₁) / N`, and `Id - DV₀` is upper
triangular with diagonal entries bounded from below. So `Id - DV₀` satisfies a linear inequality,
which is stable under small perturbations and under averages.
-/

open MeasureTheory Set Real
open scoped ContDiff

namespace Confinement

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)

private lemma fderiv_comp_apply {V : ℝ² → ℝ²} {q : ℝ²} (hd : DifferentiableAt ℝ V q) (z : ℝ²)
    (j : Fin 2) : fderiv ℝ V q z j = fderiv ℝ (fun x ↦ V x j) q z :=
  (congrArg (fun L ↦ L z)
    ((EuclideanSpace.proj (𝕜 := ℝ) j).hasFDerivAt.comp q hd.hasFDerivAt).fderiv).symm

/-- The two corrugations. -/
private noncomputable def F₀ (w : ℝ → ℝ) (N : ℕ) (q : ℝ²) : ℝ := w (q 0) + w (N * q 1) / N

private noncomputable def V₀ (w P : ℝ → ℝ) (N : ℕ) (b : ℝ) (q : ℝ²) : ℝ² :=
  !₂[P (q 0) + 2 * deriv w (q 0) * (w (N * q 1) / N) + b ^ 2 * q 0,
    P (N * q 1) / N + b ^ 2 * q 1]

section

variable {w P : ℝ → ℝ} {k α D : ℝ}

private lemma proj_hasFDerivAt (i : Fin 2) (q : ℝ²) :
    HasFDerivAt (fun x : ℝ² ↦ x i) (EuclideanSpace.proj (𝕜 := ℝ) i : ℝ² →L[ℝ] ℝ) q :=
  (EuclideanSpace.proj (𝕜 := ℝ) i : ℝ² →L[ℝ] ℝ).hasFDerivAt

/-- A function of one coordinate, and the same at a smaller scale. -/
private lemma comp_proj {g : ℝ → ℝ} (hg : Differentiable ℝ g) (i : Fin 2) (q : ℝ²) :
    HasFDerivAt (fun x : ℝ² ↦ g (x i)) (deriv g (q i) • EuclideanSpace.proj (𝕜 := ℝ) i) q :=
  (hg (q i)).hasDerivAt.comp_hasFDerivAt q (proj_hasFDerivAt i q)

private lemma comp_proj_scale {g : ℝ → ℝ} (hg : Differentiable ℝ g) {N : ℕ} (hN : N ≠ 0)
    (i : Fin 2) (q : ℝ²) : HasFDerivAt (fun x : ℝ² ↦ g (N * x i) / N)
      (deriv g (N * q i) • EuclideanSpace.proj (𝕜 := ℝ) i) q := by
  have h1 : HasFDerivAt (fun x : ℝ² ↦ (N : ℝ) * x i)
      ((N : ℝ) • EuclideanSpace.proj (𝕜 := ℝ) i) q := (proj_hasFDerivAt i q).const_mul (N : ℝ)
  have h2 := ((hg (N * q i)).hasDerivAt.comp_hasFDerivAt q h1).const_mul (N : ℝ)⁻¹
  have h3 : (N : ℝ) ≠ 0 := by exact_mod_cast hN
  convert h2 using 1
  · ext x; simp [div_eq_inv_mul]
  · ext x; simp; field_simp

private lemma pd_F₀ (h : IsWave w P k α D) {N : ℕ} (hN : N ≠ 0) (q : ℝ²) :
    fderiv ℝ (F₀ w N) q (e 0) = deriv w (q 0) ∧ fderiv ℝ (F₀ w N) q (e 1) = deriv w (N * q 1) := by
  have hw := h.smooth_w.differentiable (by simp)
  have h1 := ((comp_proj hw 0 q).add (comp_proj_scale hw hN 1 q)).fderiv
  have h2 : ∀ z, fderiv ℝ (F₀ w N) q z = deriv w (q 0) * z 0 + deriv w (N * q 1) * z 1 :=
    fun z ↦ congrArg (fun L ↦ L z) h1
  constructor <;> rw [h2] <;> simp [e]

private lemma smooth_F₀ (h : IsWave w P k α D) (N : ℕ) : ContDiff ℝ ∞ (F₀ w N) := by
  have := h.smooth_w
  unfold F₀
  fun_prop

private lemma smooth_V₀ (h : IsWave w P k α D) (N : ℕ) (b : ℝ) : ContDiff ℝ ∞ (V₀ w P N b) := by
  have := h.smooth_w
  have := h.smooth_P
  have : ContDiff ℝ ∞ (deriv w) := (contDiff_infty_iff_deriv.1 h.smooth_w).2
  rw [contDiff_euclidean]
  refine Fin.forall_fin_two.2 ⟨?_, ?_⟩
  · change ContDiff ℝ ∞ fun q : ℝ² ↦
      P (q 0) + 2 * deriv w (q 0) * (w (N * q 1) / N) + b ^ 2 * q 0
    fun_prop
  · change ContDiff ℝ ∞ fun q : ℝ² ↦ P (N * q 1) / N + b ^ 2 * q 1
    fun_prop

private lemma pd_V₀ (h : IsWave w P k α D) {N : ℕ} (hN : N ≠ 0) (b : ℝ) (q z : ℝ²) :
    fderiv ℝ (V₀ w P N b) q z 0 = (deriv w (q 0) ^ 2 +
        2 * deriv (deriv w) (q 0) * (w (N * q 1) / N) + b ^ 2) * z 0 +
        2 * deriv w (q 0) * deriv w (N * q 1) * z 1 ∧
      fderiv ℝ (V₀ w P N b) q z 1 = (deriv w (N * q 1) ^ 2 + b ^ 2) * z 1 := by
  have hw := h.smooth_w.differentiable (by simp)
  have hP := h.smooth_P.differentiable (by simp)
  have hw' : Differentiable ℝ (deriv w) :=
    (contDiff_infty_iff_deriv.1 h.smooth_w).2.differentiable (by simp)
  have hd := (smooth_V₀ h N b).differentiable (by simp) q
  rw [fderiv_comp_apply hd, fderiv_comp_apply hd]
  constructor
  · have h1 := (((comp_proj hP 0 q).add (((comp_proj hw' 0 q).const_mul 2).mul
      (comp_proj_scale hw hN 1 q))).add ((proj_hasFDerivAt 0 q).const_mul (b ^ 2))).fderiv
    refine (congrArg (fun L ↦ L z) h1).trans ?_
    simp [h.deriv_P]
    ring
  · have h1 := ((comp_proj_scale hP hN 1 q).add
      ((proj_hasFDerivAt 1 q).const_mul (b ^ 2))).fderiv
    refine (congrArg (fun L ↦ L z) h1).trans ?_
    simp [h.deriv_P]
    ring

private lemma per_nat {g : ℝ → ℝ} {c : ℝ} (h : ∀ s, g (s + 1) = g s + c) (N : ℕ) (s : ℝ) :
    g (s + N) = g s + N * c := by
  induction N with
  | zero => simp
  | succ n ih =>
    push_cast
    rw [← add_assoc, h, ih]
    ring

private lemma per_pair (h : IsWave w P k α D) {N : ℕ} (hN : N ≠ 0) (b : ℝ) (q : ℝ²) (i : Fin 2) :
    F₀ w N (q + e i) = F₀ w N q ∧ V₀ w P N b (q + e i) = V₀ w P N b q + (α + b ^ 2) • e i := by
  have h3 : (N : ℝ) ≠ 0 := by exact_mod_cast hN
  have hw' : ∀ s, deriv w (s + 1) = deriv w s := fun s ↦ by
    rw [← deriv_comp_add_const, funext h.per_w]
  have h1 : ∀ s, w (N * (s + 1)) = w (N * s) := fun s ↦ by
    rw [mul_add, mul_one, per_nat (g := w) (c := 0) (fun s ↦ by rw [h.per_w, add_zero])]
    simp
  have h2 : ∀ s, P (N * (s + 1)) = P (N * s) + N * α := fun s ↦ by
    rw [mul_add, mul_one, per_nat h.per_P]
  revert i
  refine Fin.forall_fin_two.2 ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · simp [F₀, e, h.per_w]
  · ext i
    revert i
    refine Fin.forall_fin_two.2 ⟨?_, ?_⟩
    · simp [V₀, e, h.per_P, hw']
      ring
    · simp [V₀, e]
  · simp [F₀, e, h1]
  · ext i
    revert i
    refine Fin.forall_fin_two.2 ⟨?_, ?_⟩
    · simp [V₀, e, h1]
    · simp [V₀, e, h2]
      field_simp
      ring

private lemma corr_le (h : IsWave w P k α D) {N : ℕ} (hN : N ≠ 0) {t : ℝ} (ht : 2 * D ≤ t * N)
    (q : ℝ²) : |2 * deriv (deriv w) (q 0) * (w (N * q 1) / N)| ≤ t := by
  have h3 : (0 : ℝ) < N := by exact_mod_cast Nat.pos_of_ne_zero hN
  rw [abs_mul, abs_mul, abs_div, abs_two, Nat.abs_cast, ← mul_div_assoc, div_le_iff₀ h3]
  refine le_trans ?_ ht
  have h1 := h.curv (q 0)
  have h2 := h.bdd (N * q 1)
  nlinarith [abs_nonneg (deriv (deriv w) (q 0)), abs_nonneg (w (N * q 1))]

/-- The defect of the two corrugations. -/
private lemma defect_le (h : IsWave w P k α D) {N : ℕ} (hN : N ≠ 0) (b : ℝ) {t : ℝ}
    (ht : 2 * D ≤ t * N) (q : ℝ²) :
    ∑ i, ∑ j, (defect (F₀ w N) (V₀ w P N b) q i j - if i = j then b ^ 2 else 0) ^ 2 ≤ t ^ 2 := by
  have h1 := pow_le_pow_left₀ (abs_nonneg _) (corr_le h hN ht q) 2
  rw [sq_abs] at h1
  refine le_trans (le_of_eq ?_) h1
  simp only [Fin.sum_univ_two, defect, (pd_V₀ h hN b q _).1, (pd_V₀ h hN b q _).2,
    (pd_F₀ h hN q).1, (pd_F₀ h hN q).2]
  simp [e]
  ring

end

/-- The gradient of `q ↦ q - V₀(q)` satisfies a linear inequality. -/
private lemma quad_ge {κ p r t β x y : ℝ} (hκ : 0 < κ) (hp : p ^ 2 ≤ 1 - κ) (hr : r ^ 2 ≤ 1 - κ)
    (ht : |t| ≤ κ / 4) (hβ : β ≤ κ / 4) :
    κ / 4 * (x ^ 2 + y ^ 2) ≤ x * (x - ((p ^ 2 + t + β) * x + 2 * p * r * y)) +
      (1 + 8 / κ ^ 2) * (y * (y - (r ^ 2 + β) * y)) := by
  have ht' := abs_le.1 ht
  have h1 : κ / 2 * x ^ 2 ≤ (1 - p ^ 2 - t - β) * x ^ 2 := by
    gcongr
    linarith [ht'.2]
  have h2 : (1 + 8 / κ ^ 2) * (κ / 2 * y ^ 2) ≤ (1 + 8 / κ ^ 2) * ((1 - r ^ 2 - β) * y ^ 2) := by
    gcongr
    linarith
  have h3 : (1 + 8 / κ ^ 2) * (κ / 2 * y ^ 2) = κ / 2 * y ^ 2 + 4 / κ * y ^ 2 := by
    field_simp
    ring
  have h4 : 2 * p * r * x * y ≤ κ / 4 * x ^ 2 + 4 / κ * y ^ 2 := by
    have h5 : (p * r) ^ 2 ≤ 1 := by
      rw [mul_pow]
      nlinarith [sq_nonneg p, sq_nonneg r]
    have h6 : 0 ≤ (κ / 2 * x - 2 * (p * r) * y) ^ 2 / κ := by positivity
    have h7 : (κ / 2 * x - 2 * (p * r) * y) ^ 2 / κ =
        κ / 4 * x ^ 2 - 2 * p * r * x * y + 4 / κ * ((p * r) ^ 2 * y ^ 2) := by
      field_simp
      ring
    have h8 : 4 / κ * ((p * r) ^ 2 * y ^ 2) ≤ 4 / κ * y ^ 2 := by
      gcongr
      exact mul_le_of_le_one_left (sq_nonneg _) h5
    linarith
  have h9 : 0 ≤ κ / 4 * y ^ 2 := by positivity
  linarith

/-- The gradient of `F` oscillates little at small scales, if it is close to the one of `F₀`. -/
private lemma small_osc {w P : ℝ → ℝ} {k α D : ℝ} (h : IsWave w P k α D) {N : ℕ} (hN : N ≠ 0)
    {F : ℝ² → ℝ} {C b σ : ℝ} (hF : ∀ᵐ q, ‖fderiv ℝ F q - fderiv ℝ (F₀ w N) q‖ ≤ C * b)
    (hσ : N * D * σ ≤ b) : SmallOsc F ((C + 1) * b) σ := by
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast Nat.one_le_iff_ne_zero.2 hN
  have hD : 0 ≤ D := (abs_nonneg _).trans (h.curv 0)
  have hw' : Differentiable ℝ (deriv w) :=
    (contDiff_infty_iff_deriv.1 h.smooth_w).2.differentiable (by simp)
  have hlip : ∀ s t, |deriv w s - deriv w t| ≤ D * |s - t| := fun s t ↦
    convex_univ.norm_image_sub_le_of_norm_deriv_le (fun x _ ↦ hw' x) (fun x _ ↦ h.curv x)
      (mem_univ t) (mem_univ s)
  refine fun q ↦ ⟨fun i ↦ fderiv ℝ (F₀ w N) q (e i), hF.mono fun x hx hxq i ↦ ?_⟩
  have h1 : |fderiv ℝ F x (e i) - fderiv ℝ (F₀ w N) x (e i)| ≤ C * b := by
    have := (fderiv ℝ F x - fderiv ℝ (F₀ w N) x).le_of_opNorm_le hx (e i)
    have h2 : ‖(e i : ℝ²)‖ = 1 := by simp [e]
    rwa [h2, mul_one] at this
  have hd : ∀ j, |x j - q j| ≤ σ := fun j ↦
    (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le (x - q) j).trans (mem_ball_iff_norm.1 hxq).le
  have hσ0 : 0 ≤ σ := (abs_nonneg _).trans (hd 0)
  have h3 : |fderiv ℝ (F₀ w N) x (e i) - fderiv ℝ (F₀ w N) q (e i)| ≤ b := by
    revert i
    refine Fin.forall_fin_two.2 ⟨fun _ ↦ ?_, fun _ ↦ ?_⟩
    · rw [(pd_F₀ h hN x).1, (pd_F₀ h hN q).1]
      calc _ ≤ D * |x 0 - q 0| := hlip _ _
        _ ≤ 1 * D * σ := by rw [one_mul]; gcongr; exact hd 0
        _ ≤ N * D * σ := by gcongr
        _ ≤ b := hσ
    · rw [(pd_F₀ h hN x).2, (pd_F₀ h hN q).2]
      calc _ ≤ D * |N * x 1 - N * q 1| := hlip _ _
        _ = N * D * |x 1 - q 1| := by rw [← mul_sub, abs_mul, Nat.abs_cast]; ring
        _ ≤ N * D * σ := by gcongr; exact hd 1
        _ ≤ b := hσ
  calc _ ≤ _ := abs_sub_le _ (fderiv ℝ (F₀ w N) x (e i)) _
    _ ≤ C * b + b := add_le_add h1 h3
    _ = _ := by ring

/-- The correction of the two corrugations, for any small `b`. -/
private lemma exists_corrected (hcorr : Correction) : ∃ C, 1 ≤ C ∧
    ∀ {w P : ℝ → ℝ} {k α D : ℝ}, IsWave w P k α D → k ≤ 2 → ∀ {b τ : ℝ}, 0 < b → 0 < τ →
      ∃ (N : ℕ) (F : ℝ² → ℝ) (V : ℝ² → ℝ²) (σ₀ : ℝ), N ≠ 0 ∧ 2 * D ≤ τ * N ∧
        IsExactPair (α + b ^ 2) F V ∧
        (∀ᵐ q, ‖fderiv ℝ V q - fderiv ℝ (V₀ w P N b) q‖ ≤ C * b * (4 + b)) ∧
        0 < σ₀ ∧ ∀ σ ≤ σ₀, SmallOsc F (2 * C * b) σ := by
  obtain ⟨δ₀, C, hδ₀, hcorr⟩ := hcorr
  obtain ⟨C', hC'⟩ : ∃ C', C' = max C 0 + 1 := ⟨_, rfl⟩
  have hC1 : 1 ≤ C' := by linarith [le_max_right C 0]
  have hCC : C ≤ C' := by linarith [le_max_left C 0]
  refine ⟨C', hC1, fun {w P k α D} h hk {b τ} hb0 hτ ↦ ?_⟩
  have hD : 0 ≤ D := (abs_nonneg _).trans (h.curv 0)
  -- the frequency of the second corrugation
  obtain ⟨t, ht⟩ : ∃ t, t = min (δ₀ * b ^ 2) τ := ⟨_, rfl⟩
  have ht0 : 0 < t := by rw [ht]; positivity
  obtain ⟨n, hn⟩ := exists_nat_ge (2 * D / t)
  obtain ⟨N, hN⟩ : ∃ N, N = n + 1 := ⟨_, rfl⟩
  have hN0 : N ≠ 0 := by omega
  have hNt : 2 * D ≤ t * N := by
    rw [div_le_iff₀ ht0] at hn
    rw [hN]
    push_cast
    linarith
  have hper := per_pair h hN0 b
  obtain ⟨F, V, hF, hV, hS, hpF, hDF, hDV, hH⟩ := hcorr 1 b 4 (F₀ w N) (V₀ w P N b)
    ((α + b ^ 2) • LinearMap.id) one_pos hb0 (smooth_F₀ h N) (smooth_V₀ h N b)
    (fun q i ↦ by simpa using hper q i)
    (fun q ↦ by
      refine (norm_le_of_basis _ (C := 2) (Fin.forall_fin_two.2 ⟨?_, ?_⟩)).trans (by norm_num)
      · rw [(pd_F₀ h hN0 q).1]; exact (h.slope _).trans hk
      · rw [(pd_F₀ h hN0 q).2]; exact (h.slope _).trans hk)
    (fun q ↦ (defect_le h hN0 b hNt q).trans
      (pow_le_pow_left₀ ht0.le (ht ▸ min_le_left _ _) 2))
  have hNR : (0 : ℝ) < N := by exact_mod_cast Nat.pos_of_ne_zero hN0
  refine ⟨N, F, V, b / (N * (D + 1)), hN0, hNt.trans (by gcongr; exact ht ▸ min_le_right _ _),
    ⟨hF, hV, hS, fun q i ↦ by simpa using (hpF q i).1, fun q i ↦ by simpa using (hpF q i).2, hH⟩,
    hDV.mono fun q hq ↦ hq.trans (by gcongr), by positivity, fun σ hσ ↦ ?_⟩
  have h1 : N * D * σ ≤ b := by
    calc N * D * σ ≤ N * D * (b / (N * (D + 1))) := by gcongr
      _ = b * (D / (D + 1)) := by field_simp
      _ ≤ b := mul_le_of_le_one_right hb0.le ((div_le_one (by positivity)).2 (by linarith))
  intro q
  obtain ⟨c, hc⟩ := small_osc h hN0 hDF h1 q
  refine ⟨c, hc.mono fun x hx hxq i ↦ (hx hxq i).trans ?_⟩
  gcongr
  linarith

/-- **An exact periodic pair** with `α = 1`, and small oscillation of the gradient of `F` at small
scales. The map `U` obtained from it is periodic. -/
theorem exists_periodic_pair (hcorr : Correction) {η : ℝ} (hη : 0 < η) :
    ∃ (F : ℝ² → ℝ) (V : ℝ² → ℝ²) (σ₀ : ℝ), IsExactPair 1 F V ∧ 0 < σ₀ ∧
      ∀ σ ≤ σ₀, SmallOsc F η σ := by
  obtain ⟨C, hC, hcor⟩ := exists_corrected hcorr
  obtain ⟨b, hb⟩ : ∃ b, b = min (η / (2 * C)) 1 := ⟨_, rfl⟩
  have hb0 : 0 < b := by rw [hb]; positivity
  have hb1 : b ≤ 1 := hb ▸ min_le_right _ _
  have hb2 : 2 * C * b ≤ η := by
    have : b ≤ η / (2 * C) := hb ▸ min_le_left _ _
    rwa [le_div_iff₀' (by positivity)] at this
  have hbb : b ^ 2 ≤ 1 := pow_le_one₀ hb0.le hb1
  obtain ⟨w, P, D, h⟩ := exists_sin_wave (a := 1 - b ^ 2) (by linarith) (by linarith [sq_nonneg b])
  obtain ⟨N, F, V, σ₀, -, -, hex, -, hσ₀, hosc⟩ := hcor h le_rfl hb0 one_pos
  rw [sub_add_cancel] at hex
  refine ⟨F, V, σ₀, hex, hσ₀, fun σ hσ q ↦ ?_⟩
  obtain ⟨c, hc⟩ := hosc σ hσ q
  exact ⟨c, hc.mono fun x hx hxq i ↦ (hx hxq i).trans hb2⟩

/-- **An exact pair with small displacement.** The number `α` is close to one, and the map
`q ↦ q - V(q)` is strictly monotone up to the weight `Λ`. The gradient of `F` oscillates little at
small scales. -/
theorem exists_exact_pair (hcorr : Correction) {m η : ℝ} (hm : 0 < m) (hη : 0 < η) :
    ∃ (α c Λ : ℝ) (F : ℝ² → ℝ) (V : ℝ² → ℝ²), 0 < c ∧ 1 ≤ Λ ∧ |1 - α| ≤ m ∧ IsExactPair α F V ∧
      (∀ᵐ q, ∀ z : ℝ², c * ‖z‖ ^ 2 ≤
        z 0 * (z 0 - fderiv ℝ V q z 0) + Λ * (z 1 * (z 1 - fderiv ℝ V q z 1))) ∧
      ∃ σ₀, 0 < σ₀ ∧ ∀ σ ≤ σ₀, SmallOsc F η σ := by
  obtain ⟨C', hC1, hcor⟩ := exists_corrected hcorr
  obtain ⟨w, P, k, α, D, h, hk1, hα⟩ := exists_wave (half_pos hm)
  obtain ⟨κ, hκ⟩ : ∃ κ, κ = 1 - k ^ 2 := ⟨_, rfl⟩
  have hκ0 : 0 < κ := by
    have := pow_lt_one₀ h.k_nonneg hk1 two_ne_zero
    linarith
  have hκ1 : κ ≤ 1 := by linarith [sq_nonneg k]
  obtain ⟨Λ, hΛ⟩ : ∃ Λ, Λ = 1 + 8 / κ ^ 2 := ⟨_, rfl⟩
  have hΛ1 : 1 ≤ Λ := by rw [hΛ]; linarith [show 0 ≤ 8 / κ ^ 2 by positivity]
  obtain ⟨m', hm'⟩ : ∃ m', m' = min (m / 2) 1 := ⟨_, rfl⟩
  have hm0 : 0 < m' := by rw [hm']; positivity
  have hm1 : m' ≤ 1 := hm' ▸ min_le_right _ _
  have hm2 : m' ≤ m / 2 := hm' ▸ min_le_left _ _
  -- the size of the correction
  obtain ⟨b, hb⟩ : ∃ b, b = min (κ * m' / (40 * (1 + Λ) * C')) (η / (2 * C')) := ⟨_, rfl⟩
  have hb0 : 0 < b := by rw [hb]; positivity
  have hbe : b * (40 * (1 + Λ) * C') ≤ κ * m' := by
    have : b ≤ κ * m' / (40 * (1 + Λ) * C') := hb ▸ min_le_left _ _
    rwa [le_div_iff₀ (by positivity)] at this
  have hbη : 2 * C' * b ≤ η := by
    have : b ≤ η / (2 * C') := hb ▸ min_le_right _ _
    rwa [le_div_iff₀' (by positivity)] at this
  have hden : 24 ≤ 40 * (1 + Λ) * C' := by nlinarith
  have hb1 : b * 24 ≤ κ * m' := le_trans (by gcongr) hbe
  have hκm : κ * m' ≤ κ := mul_le_of_le_one_right hκ0.le hm1
  have hκm' : κ * m' ≤ m' := mul_le_of_le_one_left hm0.le hκ1
  have hb2 : b ≤ 1 := by linarith
  have hbb : b ^ 2 ≤ b := by nlinarith
  obtain ⟨N, F, V, σ₀, hN0, hNt, hex, hDV, hσ₀, hosc⟩ :=
    hcor h (by linarith) hb0 (show 0 < κ / 4 by positivity)
  have hsl : ∀ s, deriv w s ^ 2 ≤ 1 - κ := fun s ↦ by
    have := pow_le_pow_left₀ (abs_nonneg _) (h.slope s) 2
    rw [sq_abs] at this
    linarith
  refine ⟨α + b ^ 2, κ / 8, Λ, F, V, by positivity, hΛ1, ?_, hex, ?_, σ₀, hσ₀, fun σ hσ q ↦ ?_⟩
  rotate_left 2
  · obtain ⟨c, hc⟩ := hosc σ hσ q
    exact ⟨c, hc.mono fun x hx hxq i ↦ (hx hxq i).trans hbη⟩
  · rw [← sub_sub]
    refine (abs_sub _ _).trans ?_
    rw [abs_of_nonneg (sq_nonneg b)]
    linarith
  filter_upwards [hDV] with q hq z
  have h1 := quad_ge (x := z 0) (y := z 1) hκ0 (hsl (q 0)) (hsl (N * q 1))
    (corr_le h hN0 hNt q) (show b ^ 2 ≤ κ / 4 by linarith)
  rw [← hΛ, ← (pd_V₀ h hN0 b q z).1, ← (pd_V₀ h hN0 b q z).2] at h1
  -- the perturbation
  set E := fderiv ℝ V q - fderiv ℝ (V₀ w P N b) q with hE
  have hE1 : ‖E‖ ≤ κ / (8 * (1 + Λ)) := by
    refine hq.trans ?_
    calc C' * b * (4 + b) ≤ C' * b * (4 + 1) := by gcongr
      _ = b * (40 * (1 + Λ) * C') / (8 * (1 + Λ)) := by field_simp; ring
      _ ≤ _ := by gcongr; exact hbe.trans hκm
  have hE2 : ∀ j : Fin 2, |z j * E z j| ≤ κ / (8 * (1 + Λ)) * ‖z‖ ^ 2 := fun j ↦ by
    have a1 : |z j| ≤ ‖z‖ := Real.norm_eq_abs _ ▸ PiLp.norm_apply_le z j
    have a2 : |E z j| ≤ κ / (8 * (1 + Λ)) * ‖z‖ :=
      (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le (E z) j).trans (E.le_of_opNorm_le hE1 z)
    rw [abs_mul]
    calc _ ≤ ‖z‖ * (κ / (8 * (1 + Λ)) * ‖z‖) := by gcongr
      _ = _ := by ring
  have e1 := (abs_le.1 (hE2 0)).2
  have e2 := (abs_le.1 (hE2 1)).2
  have e3 : Λ * (z 1 * E z 1) ≤ Λ * (κ / (8 * (1 + Λ)) * ‖z‖ ^ 2) := by gcongr
  have e4 : κ / (8 * (1 + Λ)) * ‖z‖ ^ 2 + Λ * (κ / (8 * (1 + Λ)) * ‖z‖ ^ 2) =
      κ / 8 * ‖z‖ ^ 2 := by field_simp
  have e5 : ∀ j : Fin 2, fderiv ℝ V q z j = fderiv ℝ (V₀ w P N b) q z j + E z j := fun j ↦ by
    simp [hE]
  have e6 : ‖z‖ ^ 2 = z 0 ^ 2 + z 1 ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
  rw [e5, e5]
  rw [← e6] at h1
  linarith

end Confinement
