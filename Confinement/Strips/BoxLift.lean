/-
Copyright (c) 2026 Sergio Conti, Francesco Maggi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sergio Conti, Francesco Maggi
-/
import Confinement.Strips.BoxFold

/-!
# Estimates for the pair in the tooth

[CM], Section 6.1. The transformation of `BoxFold.lean` maps Lipschitz pairs to Lipschitz pairs. The
second derivatives of the scalar are multiplied by `1 / ε`, and the defect by `λ²`, up to constant
factors. All constants are uniform if the coefficients of the frame are bounded (`Fr.Bd`).
-/

open MeasureTheory Set Metric Filter Topology
open scoped NNReal

namespace Confinement

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)

namespace Bx

namespace Fr

variable {F : Fr}

/-- Bounds for the coefficients. -/
structure Bd (F : Fr) (M : ℝ) : Prop where
  M1 : 1 ≤ M
  l1 : F.l ≤ 1
  k : |F.k| ≤ 1 / 2
  p₀ : |F.p₀| ≤ M
  p₁ : |F.p₁| ≤ M
  ϖ : |F.l ^ 2 * F.ϖ| ≤ M

variable {M : ℝ}

lemma norm_lin (h : |F.k| ≤ 1 / 2)
    (d : ℝ²) : ‖F.lin d‖ ^ 2 ≤ 2 * ‖d‖ ^ 2 ∧ ‖d‖ ^ 2 ≤ 2 * ‖F.lin d‖ ^ 2 := by
  have e : ‖F.lin d‖ ^ 2 = d 0 ^ 2 + (d 1 - F.k * d 0) ^ 2 := by
    rw [normSq, lin_apply]
    change d 0 ^ 2 + (F.θ * (d 1 - F.k * d 0)) ^ 2 = _
    linear_combination ((d 1 - F.k * d 0) ^ 2) * θθ (F := F)
  have hk : F.k ^ 2 ≤ 1 / 4 := by
    have := abs_le.1 h
    nlinarith
  have h1 := mul_le_mul_of_nonneg_right hk (sq_nonneg (d 0))
  rw [e, normSq]
  constructor <;> nlinarith [sq_nonneg (d 1 + F.k * d 0), sq_nonneg (d 1 - 2 * (F.k * d 0))]

lemma norm_lin_le (h : |F.k| ≤ 1 / 2) (d : ℝ²) : ‖F.lin d‖ ≤ 2 * ‖d‖ := by
  have := (norm_lin h d).1
  nlinarith [norm_nonneg d, norm_nonneg (F.lin d)]

lemma loc_sub (q q' : ℝ²) : F.loc q - F.loc q' = (1 / F.w₀) • F.lin (q - q') := by
  have hw : F.w₀ ≠ 0 := w₀_pos.ne'
  have hl : F.l ≠ 0 := F.hl.ne'
  have hε : F.ε ≠ 0 := F.hε.ne'
  rw [lin_apply]
  ext j
  revert j
  refine Fin.forall_fin_two.2 ⟨?_, ?_⟩
  · change F.X q - F.X q' = 1 / F.w₀ * (q 0 - q' 0)
    rw [X, X]
    ring
  · change F.η q - F.η q' = 1 / F.w₀ * (F.θ * (q 1 - q' 1 - F.k * (q 0 - q' 0)))
    rw [η, η, X, X, k, w₀]
    field_simp
    ring

lemma norm_loc_sub (h : |F.k| ≤ 1 / 2)
    (q q' : ℝ²) : ‖F.loc q - F.loc q'‖ ≤ 2 / F.w₀ * ‖q - q'‖ := by
  have hw : 0 < F.w₀ := w₀_pos
  rw [loc_sub, norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity)]
  calc _ ≤ 1 / F.w₀ * (2 * ‖q - q'‖) := by gcongr; exact norm_lin_le h _
    _ = _ := by ring

lemma continuous_loc : Continuous F.loc :=
  continuous_iff_continuousAt.2 fun q ↦ (hasFDerivAt_loc q).continuousAt

/-! ### Lipschitz bounds -/

lemma lip_lG (hF : F.Bd M) {g : ℝ² → ℝ} {L : ℝ} (hL : 0 ≤ L)
    (hg : ∀ z z', |g z - g z'| ≤ L * ‖z - z'‖) (q q' : ℝ²) :
    |F.lG g q - F.lG g q'| ≤ (2 * M + 2 * L) * ‖q - q'‖ := by
  have hw : 0 < F.w₀ := w₀_pos
  have hl := F.hl
  have h0 : |q 0 - q' 0| ≤ ‖q - q'‖ := abs_coord_le (q - q') 0
  have h1 : |q 1 - q' 1| ≤ ‖q - q'‖ := abs_coord_le (q - q') 1
  have hM := hF.M1
  have e : F.lG g q - F.lG g q' = F.p₀ * (q 0 - q' 0) + F.p₁ * (q 1 - q' 1) +
      F.σ * (F.w₀ * F.l * (g (F.loc q) - g (F.loc q'))) := by
    have hε := F.hε
    rw [lG, lG, p₀, X, X, w₀]
    field_simp
    ring
  have hσ : |F.σ| = 1 := by rcases F.hσ with h | h <;> simp [h]
  rw [e]
  refine (abs_add_le _ _).trans ((add_le_add (abs_add_le _ _) le_rfl).trans ?_)
  rw [abs_mul, abs_mul, abs_mul, hσ, one_mul, abs_mul, abs_of_pos (by positivity : 0 < F.w₀ * F.l)]
  have a1 : |F.p₀| * |q 0 - q' 0| ≤ M * ‖q - q'‖ := mul_le_mul hF.p₀ h0 (abs_nonneg _) (by linarith)
  have a2 : |F.p₁| * |q 1 - q' 1| ≤ M * ‖q - q'‖ := mul_le_mul hF.p₁ h1 (abs_nonneg _) (by linarith)
  have a3 : F.w₀ * F.l * |g (F.loc q) - g (F.loc q')| ≤ 2 * L * ‖q - q'‖ := by
    calc _ ≤ F.w₀ * F.l * (L * (2 / F.w₀ * ‖q - q'‖)) := by
          gcongr
          exact (hg _ _).trans (by gcongr; exact norm_loc_sub hF.k q q')
      _ = F.l * (2 * L * ‖q - q'‖) := by field_simp
      _ ≤ 1 * (2 * L * ‖q - q'‖) := by gcongr; exact hF.l1
      _ = _ := one_mul _
  linarith

lemma lip_u₁ (hF : F.Bd M) {v : Fin 2 → ℝ² → ℝ} {L : ℝ}
    (hL : 0 ≤ L) (hv : ∀ j z z', |v j z - v j z'| ≤ L * ‖z - z'‖)
    (q q' : ℝ²) : |F.u₁ v q - F.u₁ v q'| ≤ (M + 2 * L) * ‖q - q'‖ := by
  have hw : 0 < F.w₀ := w₀_pos
  have hl := F.hl
  have h0 : |q 0 - q' 0| ≤ ‖q - q'‖ := abs_coord_le (q - q') 0
  have hθ : |F.θ| = 1 := by rcases F.hθ with h | h <;> simp [h]
  have e : F.u₁ v q - F.u₁ v q' =
      F.θ * (F.w₀ * F.l ^ 2 * (v 1 (F.loc q) - v 1 (F.loc q')) - F.l ^ 2 * F.ϖ * (q 0 - q' 0)) := by
    rw [u₁, u₁, X, X]
    field_simp
    ring
  have h2 : F.l ^ 2 ≤ 1 := pow_le_one₀ hl.le hF.l1
  rw [e, abs_mul, hθ, one_mul]
  refine (abs_sub _ _).trans ?_
  rw [abs_mul, abs_mul _ (q 0 - q' 0), abs_of_pos (by positivity : 0 < F.w₀ * F.l ^ 2)]
  have a1 : |F.l ^ 2 * F.ϖ| * |q 0 - q' 0| ≤ M * ‖q - q'‖ :=
    mul_le_mul hF.ϖ h0 (abs_nonneg _) (by linarith [hF.M1])
  have a3 : F.w₀ * F.l ^ 2 * |v 1 (F.loc q) - v 1 (F.loc q')| ≤ 2 * L * ‖q - q'‖ := by
    calc _ ≤ F.w₀ * F.l ^ 2 * (L * (2 / F.w₀ * ‖q - q'‖)) := by
          gcongr
          exact (hv _ _ _).trans (by gcongr; exact norm_loc_sub hF.k q q')
      _ = F.l ^ 2 * (2 * L * ‖q - q'‖) := by field_simp
      _ ≤ 1 * (2 * L * ‖q - q'‖) := by gcongr
      _ = _ := one_mul _
  linarith

lemma lip_lV (hF : F.Bd M) {g : ℝ² → ℝ} {v : Fin 2 → ℝ² → ℝ} {L : ℝ} (hL : 0 ≤ L)
    (hg : ∀ z z', |g z - g z'| ≤ L * ‖z - z'‖) (hv : ∀ j z z', |v j z - v j z'| ≤ L * ‖z - z'‖)
    (j : Fin 2) (q q' : ℝ²) : |F.lV g v j q - F.lV g v j q'| ≤ 12 * (M * (M + L)) * ‖q - q'‖ := by
  have hw : 0 < F.w₀ := w₀_pos
  have hl := F.hl
  have h0 : |q 0 - q' 0| ≤ ‖q - q'‖ := abs_coord_le (q - q') 0
  have h1 : |q 1 - q' 1| ≤ ‖q - q'‖ := abs_coord_le (q - q') 1
  have hM := hF.M1
  have n := norm_nonneg (q - q')
  have hG := lip_lG hF hL hg q q'
  have hu := lip_u₁ hF hL hv q q'
  -- the affine part
  have hp : ∀ a : ℝ, |a| ≤ M →
      |a * (F.p₀ * (q 0 - q' 0) + F.p₁ * (q 1 - q' 1))| ≤ M * (2 * M * ‖q - q'‖) := fun a ha ↦ by
    rw [abs_mul]
    refine mul_le_mul ha ?_ (abs_nonneg _) (by linarith)
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul]
    linarith [mul_le_mul hF.p₀ h0 (abs_nonneg _) (by linarith : 0 ≤ M),
      mul_le_mul hF.p₁ h1 (abs_nonneg _) (by linarith : 0 ≤ M)]
  have hg' : ∀ a : ℝ, |a| ≤ M →
      |2 * (F.lG g q - F.lG g q') * a| ≤ 2 * ((2 * M + 2 * L) * ‖q - q'‖) * M := fun a ha ↦ by
    rw [abs_mul, abs_mul, abs_two]
    gcongr
  have b1 : M * L ≥ L := by nlinarith
  have b2 : M * M ≥ M := by nlinarith
  revert j
  refine Fin.forall_fin_two.2 ⟨?_, ?_⟩
  · have e : F.lV g v 0 q - F.lV g v 0 q' = F.w₀ * F.l ^ 2 * (v 0 (F.loc q) - v 0 (F.loc q')) +
        F.l ^ 2 * F.ϖ * (F.w₀ * (F.η q - F.η q')) - F.k * (F.u₁ v q - F.u₁ v q') +
        2 * (F.lG g q - F.lG g q') * F.p₀ - F.p₀ * (F.p₀ * (q 0 - q' 0) + F.p₁ * (q 1 - q' 1)) := by
      simp only [lV, ite_true]
      ring
    have hη : |F.w₀ * (F.η q - F.η q')| ≤ 2 * ‖q - q'‖ := by
      have := abs_coord_le (F.loc q - F.loc q') 1
      have h2 : |F.η q - F.η q'| ≤ 2 / F.w₀ * ‖q - q'‖ := this.trans (norm_loc_sub hF.k q q')
      rw [abs_mul, abs_of_pos hw]
      calc _ ≤ F.w₀ * (2 / F.w₀ * ‖q - q'‖) := by gcongr
        _ = _ := by field_simp
    have h2 : F.l ^ 2 ≤ 1 := pow_le_one₀ hl.le hF.l1
    have a1 : |F.w₀ * F.l ^ 2 * (v 0 (F.loc q) - v 0 (F.loc q'))| ≤ 2 * L * ‖q - q'‖ := by
      rw [abs_mul, abs_of_pos (by positivity : 0 < F.w₀ * F.l ^ 2)]
      calc _ ≤ F.w₀ * F.l ^ 2 * (L * (2 / F.w₀ * ‖q - q'‖)) := by
            gcongr
            exact (hv _ _ _).trans (by gcongr; exact norm_loc_sub hF.k q q')
        _ = F.l ^ 2 * (2 * L * ‖q - q'‖) := by field_simp
        _ ≤ 1 * (2 * L * ‖q - q'‖) := by gcongr
        _ = _ := one_mul _
    have a2 : |F.l ^ 2 * F.ϖ * (F.w₀ * (F.η q - F.η q'))| ≤ M * (2 * ‖q - q'‖) := by
      rw [abs_mul]
      exact mul_le_mul hF.ϖ hη (abs_nonneg _) (by linarith)
    have a3 : |F.k * (F.u₁ v q - F.u₁ v q')| ≤ 1 / 2 * ((M + 2 * L) * ‖q - q'‖) := by
      rw [abs_mul]
      exact mul_le_mul hF.k hu (abs_nonneg _) (by norm_num)
    have a4 := hg' _ hF.p₀
    have a5 := hp _ hF.p₀
    rw [e]
    have t : ∀ a b c d e : ℝ, |a + b - c + d - e| ≤ |a| + |b| + |c| + |d| + |e| :=
      fun a b c d e ↦ by
      rw [abs_le]
      constructor <;> linarith [neg_abs_le a, neg_abs_le b, neg_abs_le c, neg_abs_le d,
        neg_abs_le e, le_abs_self a, le_abs_self b, le_abs_self c, le_abs_self d, le_abs_self e]
    refine (t _ _ _ _ _).trans ?_
    have c1 := mul_le_mul_of_nonneg_right b1 n
    have c2 := mul_le_mul_of_nonneg_right b2 n
    have c3 : 0 ≤ M * L * ‖q - q'‖ := by positivity
    have c4 : 0 ≤ M * M * ‖q - q'‖ := by positivity
    linarith
  · have e : F.lV g v 1 q - F.lV g v 1 q' = (F.u₁ v q - F.u₁ v q') +
        2 * (F.lG g q - F.lG g q') * F.p₁ - F.p₁ * (F.p₀ * (q 0 - q' 0) + F.p₁ * (q 1 - q' 1)) := by
      simp only [lV, show (1 : Fin 2) ≠ 0 from by decide, ite_false]
      ring
    have a4 := hg' _ hF.p₁
    have a5 := hp _ hF.p₁
    rw [e]
    refine (abs_sub _ _).trans ((add_le_add (abs_add_le _ _) le_rfl).trans ?_)
    have c1 := mul_le_mul_of_nonneg_right b1 n
    have c2 := mul_le_mul_of_nonneg_right b2 n
    have c3 : 0 ≤ M * L * ‖q - q'‖ := by positivity
    have c4 : 0 ≤ M * M * ‖q - q'‖ := by positivity
    linarith

/-! ### The gradient -/

/-- The gradient of the new scalar is Lipschitz with constant of order `1 / ε`. -/
lemma jet_lG (hF : F.Bd M) {g : ℝ² → ℝ} {B : ℝ} (hB : 0 ≤ B) {q : ℝ²}
    (hd : ∀ᶠ z in 𝓝 (F.loc q), DifferentiableAt ℝ g z)
    (h : ∀ᶠ z in 𝓝 (F.loc q), ‖fderiv ℝ g z - fderiv ℝ g (F.loc q)‖ ≤ B * ‖z - F.loc q‖) :
    (∀ᶠ y in 𝓝 q, DifferentiableAt ℝ (F.lG g) y) ∧ Lp (4 * B / F.ε) (fderiv ℝ (F.lG g)) q := by
  have hw : 0 < F.w₀ := w₀_pos
  have hl := F.hl
  have hε := F.hε
  have hc := (continuous_loc (F := F)).tendsto q
  refine ⟨(hc.eventually hd).mono fun y hy ↦ (hasFDerivAt_lG hy).differentiableAt, ?_⟩
  filter_upwards [hc.eventually hd, hc.eventually h] with y h1 h2
  rw [(hasFDerivAt_lG h1).fderiv, (hasFDerivAt_lG hd.self_of_nhds).fderiv]
  have hσ : |F.σ| = 1 := by rcases F.hσ with h | h <;> simp [h]
  have e : F.p₀ • co 0 + F.p₁ • co 1 + (F.σ * F.l) • (fderiv ℝ g (F.loc y)).comp F.lin -
      (F.p₀ • co 0 + F.p₁ • co 1 + (F.σ * F.l) • (fderiv ℝ g (F.loc q)).comp F.lin) =
      ((F.σ * F.l) • (fderiv ℝ g (F.loc y) - fderiv ℝ g (F.loc q)).comp F.lin : ℝ² →L[ℝ] ℝ) := by
    ext v
    simp
    ring
  rw [e, norm_smul, Real.norm_eq_abs, abs_mul, hσ, one_mul, abs_of_pos hl]
  have n1 : ‖(fderiv ℝ g (F.loc y) - fderiv ℝ g (F.loc q)).comp F.lin‖ ≤
      B * (2 / F.w₀ * ‖y - q‖) * 2 := by
    refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
    refine mul_le_mul (h2.trans (by gcongr; exact norm_loc_sub hF.k y q)) ?_ (norm_nonneg _)
      (by positivity)
    exact ContinuousLinearMap.opNorm_le_bound _ (by norm_num) (norm_lin_le hF.k)
  calc _ ≤ F.l * (B * (2 / F.w₀ * ‖y - q‖) * 2) := by gcongr
    _ = _ := by
      rw [w₀]
      field_simp
      ring

/-! ### Sets of measure zero -/

/-- The inverse of the change of coordinates. -/
noncomputable def inv (F : Fr) (z : ℝ²) : ℝ² :=
  !₂[F.w₀ * z 0, F.t₀ * (F.ε * (F.o₀ + F.o₁ * z 0)) + F.θ * F.w₀ * z 1]

lemma inv_loc (q : ℝ²) : F.inv (F.loc q) = q := by
  have hw : F.w₀ ≠ 0 := w₀_pos.ne'
  have e0 : F.w₀ * F.X q = q 0 := by rw [X]; field_simp
  ext j
  revert j
  refine Fin.forall_fin_two.2 ⟨e0, ?_⟩
  change F.t₀ * (F.ε * (F.o₀ + F.o₁ * F.X q)) + F.θ * F.w₀ * F.η q = q 1
  rw [η]
  field_simp
  linear_combination (q 1 - F.t₀ * F.ε * (F.o₀ + F.o₁ * F.X q)) * θθ (F := F)

lemma loc_inv (z : ℝ²) : F.loc (F.inv z) = z := by
  have hw : F.w₀ ≠ 0 := w₀_pos.ne'
  have e0 : F.X (F.inv z) = z 0 := by
    change F.w₀ * z 0 / F.w₀ = z 0
    field_simp
  ext j
  revert j
  refine Fin.forall_fin_two.2 ⟨e0, ?_⟩
  change F.η (F.inv z) = z 1
  rw [η, e0]
  change F.θ * (F.t₀ * (F.ε * (F.o₀ + F.o₁ * z 0)) + F.θ * F.w₀ * z 1 - _) / F.w₀ = z 1
  field_simp
  linear_combination (F.w₀ * z 1) * θθ (F := F)

lemma ae_loc {P : ℝ² → Prop} (h : ∀ᵐ z, P z) : ∀ᵐ q, P (F.loc q) := by
  have hd : Differentiable ℝ F.inv := by
    rw [differentiable_euclidean]
    refine Fin.forall_fin_two.2 ⟨?_, ?_⟩
    · change Differentiable ℝ fun z : ℝ² ↦ F.w₀ * z 0
      fun_prop
    · change Differentiable ℝ fun z : ℝ² ↦ F.t₀ * (F.ε * (F.o₀ + F.o₁ * z 0)) + F.θ * F.w₀ * z 1
      fun_prop
  rw [ae_iff] at h ⊢
  refine measure_mono_null (fun q hq ↦ ?_)
    (addHaar_image_eq_zero_of_differentiableOn_of_addHaar_eq_zero volume hd.differentiableOn h)
  exact ⟨F.loc q, hq, inv_loc q⟩

/-- The estimates for the defect. -/
lemma defect_lift (hF : F.Bd M) {g : ℝ² → ℝ} {v : Fin 2 → ℝ² → ℝ}
    {q : ℝ²} (hg : DifferentiableAt ℝ g (F.loc q))
    (hv : ∀ j, DifferentiableAt ℝ (v j) (F.loc q)) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (h : ∀ d : ℝ², a * ‖d‖ ^ 2 ≤ qs g v (F.loc q) d ∧ qs g v (F.loc q) d ≤ b * ‖d‖ ^ 2) (d : ℝ²) :
    a / 2 * F.l ^ 2 * ‖d‖ ^ 2 ≤ qs (F.lG g) (F.lV g v) q d ∧
    qs (F.lG g) (F.lV g v) q d ≤ 2 * b * F.l ^ 2 * ‖d‖ ^ 2 := by
  obtain ⟨n1, n2⟩ := norm_lin hF.k d
  obtain ⟨h1, h2⟩ := h (F.lin d)
  have hl : 0 ≤ F.l ^ 2 := sq_nonneg _
  rw [qs_lift hg hv]
  constructor
  · calc _ = F.l ^ 2 * (a * (‖d‖ ^ 2 / 2)) := by ring
      _ ≤ F.l ^ 2 * (a * ‖F.lin d‖ ^ 2) := by gcongr; linarith
      _ ≤ _ := by gcongr
  · calc _ ≤ F.l ^ 2 * (b * ‖F.lin d‖ ^ 2) := by gcongr
      _ ≤ F.l ^ 2 * (b * (2 * ‖d‖ ^ 2)) := by gcongr
      _ = _ := by ring

end Fr

end Bx

end Confinement
