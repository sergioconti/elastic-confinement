/-
Copyright (c) 2026 Sergio Conti, Francesco Maggi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sergio Conti, Francesco Maggi
-/
import Confinement.Strips.CapSize

/-!
# The constant mode between the boxes

[CM], (6.5): away from the changes of sign and from the ends the defect of the pair with the
constant mode is comparable to `λ² (1 - |X|)²`, if `ε / λ³` is small.
-/

open Set Filter Topology

namespace Confinement

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)

lemma qs_congr {F F' : ℝ² → ℝ} {V V' : Fin 2 → ℝ² → ℝ} {q : ℝ²} (h : F' =ᶠ[𝓝 q] F)
    (hV : ∀ j, V' j =ᶠ[𝓝 q] V j) (d : ℝ²) : qs F' V' q d = qs F V q d := by
  rw [qs, qs, h.fderiv_eq, (hV 0).fderiv_eq, (hV 1).fderiv_eq]

namespace Th

open Bx

variable {k : Cst} {T : Th k}

lemma X_eq (q : ℝ²) : Mode.ξ 0 T.w₀ q = T.X q := by rw [Mode.ξ, X, sub_zero]

lemma mG_eq (s : ℝ) : mG s T = fun y ↦ T.H y + Mode.L 0 T.w₀ T.l (s * T.σ) y := by
  funext y
  rw [mG, L, Mode.L, X_eq]

lemma fderiv_H {q : ℝ²} (h : T.ξ (q 0) ≠ 0) (j : Fin 2) : fderiv ℝ T.H q (e j) = T.gH j q := by
  rw [(hasFDerivAt_H h).fderiv]
  revert j
  refine Fin.forall_fin_two.2 ⟨?_, ?_⟩ <;> simp [e]

lemma mV_eq (hT : T.Sm) (s : ℝ) {q : ℝ²} (hX : |T.X q| < 2)
    (j : Fin 2) : mV s Box.Rm T j =ᶠ[𝓝 q] fun y ↦
    T.Z j y + 2 * Mode.L 0 T.w₀ T.l (s * T.σ) y * fderiv ℝ T.H y (e j) + Mode.W 0 T.w₀ T.l j y := by
  filter_upwards [ev_ξ hT hX] with y hy
  rw [mV, fderiv_H hy, L, Mode.L, Mode.W, X_eq]
  rfl

/-- The defect of the mode, in the form needed for `Mode.long`. -/
lemma mode_qs (hT : T.Sm) (s : ℝ) (hs : s = 1 ∨ s = -1) {q : ℝ²} (hX : |T.X q| < 2)
    (hτ : T.τ q ∉ Ex k) (d : ℝ²) : qs (mG s T) (mV s Box.Rm T) q d = T.l ^ 2 *
    ((bf (T.X q) / 2 + T.d ^ 2 * T.ω (T.X q) * T.ω₂ (T.X q) * Fold.Dp T.A T.Ψ (T.τ q) / T.l ^ 4 +
    s * T.σ * T.d * (T.ω₂ (T.X q) / T.l ^ 2 * (T.A (T.τ q) - T.τ q * T.A₁ (T.τ q)) +
    T.ξ₁ (q 0) ^ 2 * T.τ q ^ 2 * T.A₂ (T.τ q) / T.ω (T.X q)) * bf (T.X q)) * d 0 ^ 2 + 2 *
    (-(s * T.σ * T.d * T.ξ₁ (q 0) * T.τ q * T.A₂ (T.τ q) / T.ω (T.X q))) * bf (T.X q) * d 0 * d 1 +
    s * T.σ * T.d * T.A₂ (T.τ q) / T.ω (T.X q) * bf (T.X q) * d 1 ^ 2) := by
  have h0 := (ξ_pos hT hX).ne'
  have hev := ev_ξ hT hX
  have hσ : (s * T.σ) ^ 2 = 1 := by
    rcases hs with h | h <;> rcases T.hσ with h' | h' <;> rw [h, h'] <;> norm_num
  obtain ⟨g0, g1⟩ :=
    Fold.hasFDerivAt_grad (d := T.d) h0 (dξ (q 0)) (dξ₁ (q 0)) (T.P.deriv _) (T.P.deriv₁ _ hτ)
  have k0 : HasFDerivAt (fun y ↦ fderiv ℝ T.H y (e 0)) _ q :=
    g0.congr_of_eventuallyEq (hev.mono fun z hz ↦ fderiv_H hz 0)
  have k1 : HasFDerivAt (fun y ↦ fderiv ℝ T.H y (e 1)) _ q :=
    g1.congr_of_eventuallyEq (hev.mono fun z hz ↦ fderiv_H hz 1)
  have hTT : ∀ j, HasFDerivAt (fun y ↦ fderiv ℝ T.H y (e j)) ((![_, _] : Fin 2 → ℝ² →L[ℝ] ℝ) j) q :=
    Fin.forall_fin_two.2 ⟨k0, k1⟩
  have hD := Fold.defect (d := T.d) h0 (dξ (q 0)) (dξ₁ (q 0)) (T.P.deriv _) (T.P.derivΨ _) d
  have hZ : ∀ j, DifferentiableAt ℝ (T.Z j) q := by
    have u1 := (dξ (T := T) (q 0)).comp_hasFDerivAt q (hasFDerivAt_co 0 q)
    have u2 := (dξ₁ (T := T) (q 0)).comp_hasFDerivAt q (hasFDerivAt_co 0 q)
    have u3 := Fold.hasFDerivAt_τ h0 (dξ (T := T) (q 0))
    have u4 := (T.P.derivΨ _).comp_hasFDerivAt q u3
    have u5 := (T.P.deriv _).comp_hasFDerivAt q u3
    refine Fin.forall_fin_two.2 ⟨?_, ?_⟩
    · exact (((u1.mul u2).mul (((u5.pow 2).sub (u3.pow 2)).sub (u3.mul u4))).const_mul
        (T.d ^ 2)).differentiableAt
    · exact (((hasFDerivAt_co 1 q).add (u1.mul u4)).const_mul (T.d ^ 2)).differentiableAt
  have key :=
    Mode.defect (x₀ := 0) (l := T.l) T.w₀_pos.ne' hσ (hasFDerivAt_H h0).differentiableAt hTT hZ d
  rw [mG_eq, qs_congr (.refl _ _) (mV_eq hT s hX), key]
  change qs (Fold.H T.d T.ξ T.A) (Fold.Z T.d T.ξ T.ξ₁ T.A T.Ψ) q d + _ + _ = _
  rw [hD, X_eq]
  change T.d ^ 2 * (T.ε * T.ω (T.X q)) * (T.ω₂ (T.X q) / (T.w₀ * T.l)) * Fold.Dp T.A T.Ψ (T.τ q) *
    d 0 ^ 2 + _ + _ = _
  have hl := T.hl.ne'
  have hε := T.hε.ne'
  have hω : T.ω (T.X q) ≠ 0 := by linarith [(ω_pos hT hX).1]
  simp only [Fin.isValue, neg_smul, Matrix.cons_val_zero, add_apply, smul_apply, PiLp.proj_apply,
    smul_eq_mul, neg_apply, Matrix.cons_val_one, Matrix.cons_val_fin_one, mul_neg, neg_mul]
  change _ + _ + s * T.σ * (T.w₀ * T.l) * bf (T.X q) *
    ((T.d * (T.ω₂ (T.X q) / (T.w₀ * T.l) * (T.A (T.τ q) - T.τ q * T.A₁ (T.τ q)) +
    T.ξ₁ (q 0) ^ 2 * T.τ q ^ 2 * T.A₂ (T.τ q) / (T.ε * T.ω (T.X q))) * d 0 +
    -(T.d * T.ξ₁ (q 0) * T.τ q * T.A₂ (T.τ q) / (T.ε * T.ω (T.X q)) * d 1)) * d 0 +
    (-(T.d * T.ξ₁ (q 0) * T.τ q * T.A₂ (T.τ q) / (T.ε * T.ω (T.X q)) * d 0) +
    T.d * T.A₂ (T.τ q) / (T.ε * T.ω (T.X q)) * d 1) * d 1) = _
  rw [w₀]
  field_simp
  ring

lemma ω₂_zero {X : ℝ} (h : 1 / 4 ≤ |X|) : T.ω₂ X = 0 := by
  have hw := T.w₀_pos
  have := (rd₂_mem (by linarith : 0 < T.w₀ / 4) (T.w₀ * X)).2.2 (by
    rw [abs_mul, abs_of_pos hw]
    nlinarith)
  rw [ω₂, Tent.ξ₂, this]
  ring

set_option maxHeartbeats 1000000 in
-- long rational expressions
/-- The coefficients in `mode_qs`; here `r = ε / λ³`. -/
lemma coef (hT : T.Sm) {s : ℝ} (hs1 : s = 1 ∨ s = -1) {q : ℝ²}
    (hX : |T.X q| ≤ 1) (hτ1 : |T.τ q| ≤ 1) {r M : ℝ} (hr0 : 0 < r)
    (e1 : T.ε = r * T.l ^ 3) (hM : M = 400 * k.D ^ 2 * k.K ^ 2 * k.Λ) :
    |T.d ^ 2 * T.ω (T.X q) * T.ω₂ (T.X q) * Fold.Dp T.A T.Ψ (T.τ q) / T.l ^ 4| ≤ M * r *
    bf (T.X q) ∧ |s * T.σ * T.d * (T.ω₂ (T.X q) / T.l ^ 2 * (T.A (T.τ q) - T.τ q * T.A₁ (T.τ q)) +
    T.ξ₁ (q 0) ^ 2 * T.τ q ^ 2 * T.A₂ (T.τ q) / T.ω (T.X q))| ≤ M * r ∧
    |-(s * T.σ * T.d * T.ξ₁ (q 0) * T.τ q * T.A₂ (T.τ q) / T.ω (T.X q))| ≤ M * r := by
  have hD := k.hD
  have hK := k.hK
  have hΛ := k.hΛ
  have hX2 : |T.X q| < 2 := by linarith
  have hl := T.hl
  have hε := T.hε
  have hl1 := T.hl1
  have hd := T.d_pos
  have hd1 := T.hd1
  have hM0 : 0 < M := by
    rw [hM]
    positivity
  obtain ⟨o1, o2⟩ := ω_pos hT hX2
  obtain ⟨-, w1, w2⟩ := bω hT hX2
  obtain ⟨p0, p1, p2, p3⟩ := T.P.bound _ hτ1
  obtain ⟨f1, f2⟩ := bf_dist hX
  have hσ : |s * T.σ| = 1 := by
    rcases hs1 with h | h <;> rcases T.hσ with h' | h' <;> rw [h, h'] <;> norm_num
  have l3 : T.l ^ 3 ≤ 1 := pow_le_one₀ hl.le hl1
  have l2 : T.l ^ 2 ≤ 1 := pow_le_one₀ hl.le hl1
  have εr : T.ε ≤ r := by rw [e1]; exact mul_le_of_le_one_right hr0.le l3
  have oi : (T.ω (T.X q))⁻¹ ≤ 2 := by
    rw [inv_le_comm₀ (by linarith) (by norm_num)]
    linarith
  have oi0 : 0 < (T.ω (T.X q))⁻¹ := inv_pos.2 (by linarith)
  have D2 : k.D ≤ k.D ^ 2 := by nlinarith
  have K2 : k.K ≤ k.K ^ 2 := by nlinarith
  have DK : k.D * k.K * k.Λ ≤ k.D ^ 2 * k.K ^ 2 * k.Λ := by gcongr
  have DK0 : 0 < k.D * k.K * k.Λ := by positivity
  have x1 : |T.ξ₁ (q 0)| ≤ k.Λ * T.ε := by
    change |T.ω₁ (T.X q) / T.l| ≤ _
    rw [abs_div, abs_of_pos hl, div_le_iff₀ hl]
    exact w1.trans (le_of_eq (by rw [w₀]; ring))
  have x2 : |T.ω₂ (T.X q)| ≤ 8 * k.Λ * (r * T.l ^ 4) := w2.trans (le_of_eq (by rw [w₀, e1]; ring))
  have E : |T.A (T.τ q) - T.τ q * T.A₁ (T.τ q)| ≤ 2 * k.K := by
    refine (abs_sub _ _).trans ?_
    rw [abs_mul]
    linarith [mul_le_mul hτ1 p1 (abs_nonneg _) zero_le_one]
  have Dp : |Fold.Dp T.A T.Ψ (T.τ q)| ≤ 3 * k.K ^ 2 := by
    have g1 : |T.A (T.τ q) ^ 2| ≤ k.K ^ 2 := by rw [abs_pow]; gcongr
    have g2 : |T.τ q ^ 2| ≤ 1 := by rw [abs_pow]; exact pow_le_one₀ (abs_nonneg _) hτ1
    have g3 : |T.τ q * T.Ψ (T.τ q)| ≤ 1 * k.K := by rw [abs_mul]; gcongr
    rw [Fold.Dp]
    linarith [abs_sub (T.A (T.τ q) ^ 2 - T.τ q ^ 2) (T.τ q * T.Ψ (T.τ q)),
      abs_sub (T.A (T.τ q) ^ 2) (T.τ q ^ 2)]
  have Λε : k.Λ * T.ε ≤ 1 := by linarith [hT.ε.2.1]
  have Λε0 : 0 ≤ k.Λ * T.ε := by positivity
  have Bh : |T.d ^ 2 * T.ω (T.X q) * T.ω₂ (T.X q) * Fold.Dp T.A T.Ψ (T.τ q) / T.l ^ 4| ≤
      M * r * bf (T.X q) := by
    rcases le_or_gt (1 / 4) |T.X q| with h4 | h4
    · rw [ω₂_zero h4]
      simp only [mul_zero, zero_mul, zero_div, abs_zero]
      have := bf_nonneg (T.X q)
      positivity
    · have h5 : 9 / 64 ≤ bf (T.X q) := by nlinarith
      rw [abs_div, abs_mul, abs_mul, abs_mul, abs_of_pos (by positivity : 0 < T.d ^ 2),
        abs_of_pos (by linarith : 0 < T.ω (T.X q)),
        abs_of_pos (by positivity : 0 < T.l ^ 4), div_le_iff₀ (by positivity)]
      calc _ ≤ k.D ^ 2 * 2 * (8 * k.Λ * (r * T.l ^ 4)) * (3 * k.K ^ 2) := by
            gcongr
            linarith
        _ = 400 * k.D ^ 2 * k.K ^ 2 * k.Λ * r * (48 / 400) * T.l ^ 4 := by ring
        _ ≤ 400 * k.D ^ 2 * k.K ^ 2 * k.Λ * r * bf (T.X q) * T.l ^ 4 := by gcongr; linarith
        _ = _ := by rw [hM]
  have Ba : |s * T.σ * T.d * (T.ω₂ (T.X q) / T.l ^ 2 * (T.A (T.τ q) - T.τ q * T.A₁ (T.τ q)) +
      T.ξ₁ (q 0) ^ 2 * T.τ q ^ 2 * T.A₂ (T.τ q) / T.ω (T.X q))| ≤ M * r := by
    rw [abs_mul, abs_mul, hσ, one_mul, abs_of_pos hd]
    have g1 : |T.ω₂ (T.X q) / T.l ^ 2 * (T.A (T.τ q) - T.τ q * T.A₁ (T.τ q))| ≤
        8 * k.Λ * r * (2 * k.K) := by
      rw [abs_mul, abs_div, abs_of_pos (by positivity : 0 < T.l ^ 2)]
      refine mul_le_mul ?_ E (abs_nonneg _) (by positivity)
      rw [div_le_iff₀ (by positivity)]
      refine x2.trans ?_
      calc _ = 8 * k.Λ * r * (T.l ^ 2 * T.l ^ 2) := by ring
        _ ≤ 8 * k.Λ * r * (1 * T.l ^ 2) := by gcongr
        _ = _ := by ring
    have g2 : |T.ξ₁ (q 0) ^ 2 * T.τ q ^ 2 * T.A₂ (T.τ q) / T.ω (T.X q)| ≤ k.Λ * r * k.K * 2 := by
      rw [div_eq_mul_inv, abs_mul, abs_mul, abs_mul, abs_of_pos oi0, abs_pow, abs_pow]
      have h2 : |T.ξ₁ (q 0)| ^ 2 ≤ k.Λ * r := by
        have := mul_le_mul x1 (x1.trans Λε) (abs_nonneg _) Λε0
        have := mul_le_mul_of_nonneg_left εr (by linarith : 0 ≤ k.Λ)
        nlinarith
      have h3 : |T.τ q| ^ 2 ≤ 1 := pow_le_one₀ (abs_nonneg _) hτ1
      calc _ ≤ k.Λ * r * 1 * k.K * 2 := by gcongr
        _ = _ := by ring
    calc _ ≤ k.D * (8 * k.Λ * r * (2 * k.K) + k.Λ * r * k.K * 2) := by
          gcongr
          exact (abs_add_le _ _).trans (add_le_add g1 g2)
      _ = 18 * (k.D * k.K * k.Λ) * r := by ring
      _ ≤ 400 * (k.D ^ 2 * k.K ^ 2 * k.Λ) * r := by gcongr; norm_num
      _ = _ := by rw [hM]; ring
  have Bb : |-(s * T.σ * T.d * T.ξ₁ (q 0) * T.τ q * T.A₂ (T.τ q) / T.ω (T.X q))| ≤ M * r := by
    rw [abs_neg, div_eq_mul_inv, abs_mul, abs_mul, abs_mul, abs_mul, abs_mul, hσ, one_mul,
      abs_of_pos hd, abs_of_pos oi0]
    calc _ ≤ k.D * (k.Λ * r) * 1 * k.K * 2 := by
          gcongr
          exact x1.trans (by gcongr)
      _ = 2 * (k.D * k.K * k.Λ) * r := by ring
      _ ≤ 400 * (k.D ^ 2 * k.K ^ 2 * k.Λ) * r := by gcongr; norm_num
      _ = _ := by rw [hM]; ring
  exact ⟨Bh, Ba, Bb⟩

/-- **[CM], (6.5).** -/
theorem mode_defect (k : Cst) : ∃ δ c C : ℝ,
    0 < δ ∧ 0 < c ∧ 0 < C ∧ ∀ T : Th k, T.Sm → T.ε / T.l ^ 3 ≤ δ → ∀ s : ℝ, ∀ q : ℝ², |T.X q| ≤ 1 →
    T.τ q ∉ Ex k → ((s = 1 ∧ 1 / 2 < |T.τ q| ∧ |T.τ q| < 1) ∨ (s = -1 ∧ |T.τ q| < 1 / 2)) →
    ∀ d : ℝ², c * T.l ^ 2 * (1 - |T.X q|) ^ 2 * ‖d‖ ^ 2 ≤ qs (mG s T) (mV s Box.Rm T) q d ∧
    qs (mG s T) (mV s Box.Rm T) q d ≤ C * T.l ^ 2 * (1 - |T.X q|) ^ 2 * ‖d‖ ^ 2 := by
  have hD := k.hD
  have hK := k.hK
  have hΛ := k.hΛ
  have hc := k.hc
  obtain ⟨c₀, hc₀⟩ : ∃ c₀, c₀ = min (k.c / (2 * k.D)) (1 / 2) := ⟨_, rfl⟩
  have hc0 : 0 < c₀ := by
    rw [hc₀]
    positivity
  obtain ⟨M, hM⟩ : ∃ M, M = 400 * k.D ^ 2 * k.K ^ 2 * k.Λ := ⟨_, rfl⟩
  have hM0 : 0 < M := by
    rw [hM]
    positivity
  refine ⟨c₀ / (4 * M), c₀ / 16, 1 + 2 * k.D * k.K, by positivity, by positivity, by positivity,
    fun T hT hδ s q hX hτ hs d ↦ ?_⟩
  have hs1 : s = 1 ∨ s = -1 := hs.imp And.left And.left
  have hτ1 : |T.τ q| ≤ 1 := by rcases hs with h | h <;> linarith [h.2]
  have hX2 : |T.X q| < 2 := by linarith
  have hl := T.hl
  have hε := T.hε
  have hl1 := T.hl1
  have hd := T.d_pos
  have hd1 := T.hd1
  obtain ⟨o1, o2⟩ := ω_pos hT hX2
  obtain ⟨p0, p1, p2, p3⟩ := T.P.bound _ hτ1
  obtain ⟨f1, f2⟩ := bf_dist hX
  have hσ : |s * T.σ| = 1 := by
    rcases hs1 with h | h <;> rcases T.hσ with h' | h' <;> rw [h, h'] <;> norm_num
  obtain ⟨r, hr⟩ : ∃ r, r = T.ε / T.l ^ 3 := ⟨_, rfl⟩
  have hr0 : 0 < r := by
    rw [hr]
    positivity
  have e1 : T.ε = r * T.l ^ 3 := by
    rw [hr]
    field_simp
  have hη : 4 * (M * r) ≤ c₀ := by
    rw [← hr, le_div_iff₀ (by positivity)] at hδ
    linarith
  have oi : (T.ω (T.X q))⁻¹ ≤ 2 := by
    rw [inv_le_comm₀ (by linarith) (by norm_num)]
    linarith
  obtain ⟨Bh, Ba, Bb⟩ := coef hT hs1 hX hτ1 hr0 e1 hM
  have sg : k.c ≤ s * T.σ * T.A₂ (T.τ q) := by
    rw [T.P.even₂]
    rcases hs with ⟨rfl, h1, h2⟩ | ⟨rfl, h1⟩
    · rw [one_mul]
      exact T.P.sign₂ _ h1 h2
    · rw [neg_one_mul]
      exact T.P.sign₁ _ (abs_nonneg _) h1
  have ek : s * T.σ * T.d * T.A₂ (T.τ q) / T.ω (T.X q) =
      T.d * (s * T.σ * T.A₂ (T.τ q)) / T.ω (T.X q) := by ring
  have Bk : c₀ ≤ s * T.σ * T.d * T.A₂ (T.τ q) / T.ω (T.X q) := by
    rw [ek, hc₀]
    refine (min_le_left _ _).trans ?_
    rw [div_le_div_iff₀ (by positivity) (by linarith)]
    have h1 : 1 ≤ T.d * k.D := by
      have := T.hd
      rwa [div_le_iff₀ (by linarith)] at this
    calc _ ≤ k.c * 2 := by gcongr; linarith
      _ ≤ k.c * (T.d * k.D) * 2 := by nlinarith
      _ ≤ s * T.σ * T.A₂ (T.τ q) * (T.d * k.D) * 2 := by gcongr
      _ = _ := by ring
  have Bk' : s * T.σ * T.d * T.A₂ (T.τ q) / T.ω (T.X q) ≤ 2 * k.D * k.K := by
    have h1 : s * T.σ * T.A₂ (T.τ q) ≤ k.K := by
      refine (le_abs_self _).trans ?_
      rw [abs_mul, hσ, one_mul]
      exact p2
    rw [ek, div_eq_mul_inv]
    calc _ ≤ k.D * k.K * 2 := by
          refine mul_le_mul (mul_le_mul hd1 h1 (by linarith) (by linarith)) oi ?_ (by positivity)
          exact inv_nonneg.2 (by linarith)
      _ = _ := by ring
  have key := Mode.long (bf_nonneg (T.X q)) hc0 (hc₀ ▸ min_le_right _ _) hη Bh Ba Bb Bk (d 0) (d 1)
  rw [← normSq] at key
  rw [mode_qs hT s hs1 hX2 hτ]
  obtain ⟨k1, k2⟩ := key
  have n0 : 0 ≤ ‖d‖ ^ 2 := by positivity
  have l0 : 0 ≤ T.l ^ 2 := by positivity
  constructor
  · calc _ = T.l ^ 2 * (c₀ / 4 * ((1 - |T.X q|) ^ 2 / 4) * ‖d‖ ^ 2) := by ring
      _ ≤ T.l ^ 2 * (c₀ / 4 * bf (T.X q) * ‖d‖ ^ 2) := by gcongr
      _ ≤ _ := mul_le_mul_of_nonneg_left k1 l0
  · refine (mul_le_mul_of_nonneg_left k2 l0).trans ?_
    calc _ ≤ T.l ^ 2 * ((1 + 2 * k.D * k.K) * ((1 - |T.X q|) ^ 2) * ‖d‖ ^ 2) := by
          have := bf_nonneg (T.X q)
          gcongr
          linarith [sq_nonneg (1 - |T.X q|)]
      _ = _ := by ring

end Th

end Confinement
