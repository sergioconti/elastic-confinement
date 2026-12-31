/-
Copyright (c) 2026 Sergio Conti, Francesco Maggi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sergio Conti, Francesco Maggi
-/
import Confinement.Filling.Local
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# The model at a corner: the functions of the angle

[CM], proof of Lemma 5.1, "At a vertex". The functions of one variable in `qs_corner` are
constructed explicitly. The bump is centered at half of the angle `γ`; its width depends only on a
lower bound for `γ` and `π - γ`.
-/

open Set Metric Filter Topology MeasureTheory
open scoped ContDiff

namespace Confinement

/-- The bump. -/
noncomputable def cb0 : ContDiffBump (0 : ℝ) := ⟨1 / 2, 1, by norm_num, by norm_num⟩

noncomputable def cb (t : ℝ) : ℝ := cb0 t

lemma cb_smooth : ContDiff ℝ ∞ cb := cb0.contDiff

lemma cb_zero {t : ℝ} (ht : 1 ≤ |t|) : cb t = 0 := cb0.zero_of_le_dist (by simpa [cb0] using ht)

lemma cb_neg (t : ℝ) : cb (-t) = cb t := cb0.neg t

lemma cd_cont : Continuous (deriv cb) := cb_smooth.continuous_deriv (by simp)

lemma cb_diff (t : ℝ) : HasDerivAt cb (deriv cb t) t :=
  ((cb_smooth.differentiable (by simp)) t).hasDerivAt

lemma cdd_diff (t : ℝ) : HasDerivAt (deriv cb) (deriv (deriv cb) t) t := by
  have : ContDiff ℝ 1 (deriv cb) :=
    (contDiff_succ_iff_deriv.1 (cb_smooth.of_le (m := 1 + 1) (by norm_cast))).2.2
  exact ((this.differentiable (by simp)) t).hasDerivAt

lemma cd_zero {t : ℝ} (ht : 1 ≤ |t|) : deriv cb t = 0 := by
  -- `t` is a minimum of `cb`
  refine IsLocalMin.deriv_eq_zero (.of_forall fun s ↦ ?_)
  rw [cb_zero ht]
  exact cb0.nonneg

lemma cd_neg (t : ℝ) : deriv cb (-t) = -deriv cb t := by
  have h1 : HasDerivAt (fun s ↦ cb (-s)) (-deriv cb (-t)) t := by
    have := HasDerivAt.comp t (cb_diff (-t)) (hasDerivAt_neg t)
    rwa [mul_neg_one] at this
  have h2 : (fun s ↦ cb (-s)) = cb := funext cb_neg
  rw [h2] at h1
  linarith [h1.unique (cb_diff t)]

lemma exists_cb_bound : ∃ S : ℝ, 1 ≤ S ∧ ∀ t, |cb t| ≤ S ∧ |deriv cb t| ≤ S ∧
    |deriv (deriv cb) t| ≤ S := by
  have hc : HasCompactSupport cb := cb0.hasCompactSupport
  have h2 : Continuous (deriv (deriv cb)) := by
    have : ContDiff ℝ 1 (deriv cb) :=
      (contDiff_succ_iff_deriv.1 (cb_smooth.of_le (m := 1 + 1) (by norm_cast))).2.2
    exact this.continuous_deriv (by simp)
  obtain ⟨a, ha⟩ := hc.exists_bound_of_continuous cb_smooth.continuous
  obtain ⟨b, hb⟩ := hc.deriv.exists_bound_of_continuous cd_cont
  obtain ⟨c, hc⟩ := hc.deriv.deriv.exists_bound_of_continuous h2
  exact ⟨max 1 (max a (max b c)), le_max_left _ _, fun t ↦
    ⟨(ha t).trans (le_max_of_le_right (le_max_left _ _)),
      (hb t).trans (le_max_of_le_right (le_max_of_le_right (le_max_left _ _))),
      (hc t).trans (le_max_of_le_right (le_max_of_le_right (le_max_right _ _)))⟩⟩

/-- The square of the norm of the derivative of the bump. -/
noncomputable def cn : ℝ := ∫ t in (-1 : ℝ)..1, deriv cb t ^ 2

lemma cn_pos : 0 < cn := by
  -- otherwise the derivative vanishes and the bump is constant
  have hc : ContinuousOn (fun t ↦ deriv cb t ^ 2) (Icc (-1) 1) := (cd_cont.pow 2).continuousOn
  by_contra h
  have h0 : cn = 0 := le_antisymm (not_lt.1 h)
    (intervalIntegral.integral_nonneg (by norm_num) fun _ _ ↦ sq_nonneg _)
  have h1 : ∀ t, deriv cb t = 0 := fun t ↦ by
    rcases le_or_gt 1 |t| with ht | ht
    · exact cd_zero ht
    · by_contra h2
      have := intervalIntegral.integral_pos (a := (-1 : ℝ)) (b := 1) (by norm_num) hc (fun _ _ ↦
          sq_nonneg _) ⟨t, ⟨by linarith [(abs_lt.1 ht).1], (abs_lt.1 ht).2.le⟩, by positivity⟩
      exact this.ne' h0
  have h2 := is_const_of_deriv_eq_zero (cb_smooth.differentiable (by simp)) h1 0 1
  have h3 : cb 0 = 1 := cb0.one_of_mem_closedBall (mem_closedBall_self cb0.rIn_pos.le)
  rw [h3, cb_zero (by simp)] at h2
  exact one_ne_zero h2

section

variable {b : ℝ}

/-- The integrals which determine `h`. -/
noncomputable def cC (b t : ℝ) : ℝ := ∫ τ in (-1 : ℝ)..t, Real.cos (2 * b * τ) * deriv cb τ ^ 2

noncomputable def cZ' (b t : ℝ) : ℝ := ∫ τ in (-1 : ℝ)..t, Real.sin (2 * b * τ) * deriv cb τ ^ 2

lemma cC_cont (b : ℝ) : Continuous fun τ ↦ Real.cos (2 * b * τ) * deriv cb τ ^ 2 := by
  have := cd_cont
  fun_prop

lemma cZ_cont (b : ℝ) : Continuous fun τ ↦ Real.sin (2 * b * τ) * deriv cb τ ^ 2 := by
  have := cd_cont
  fun_prop

lemma cC_deriv (b t : ℝ) : HasDerivAt (cC b) (Real.cos (2 * b * t) * deriv cb t ^ 2) t :=
  intervalIntegral.integral_hasDerivAt_right ((cC_cont b).intervalIntegrable _ _)
    ((cC_cont b).stronglyMeasurableAtFilter _ _) (cC_cont b).continuousAt

lemma cZ_deriv (b t : ℝ) : HasDerivAt (cZ' b) (Real.sin (2 * b * t) * deriv cb t ^ 2) t :=
  intervalIntegral.integral_hasDerivAt_right ((cZ_cont b).intervalIntegrable _ _)
    ((cZ_cont b).stronglyMeasurableAtFilter _ _) (cZ_cont b).continuousAt

/-- An integral of a function which vanishes outside `[-1,1]`. -/
lemma int_left {f : ℝ → ℝ} (hf : ∀ τ, 1 ≤ |τ| → f τ = 0) {t : ℝ} (ht : t ≤ -1) :
    ∫ τ in (-1 : ℝ)..t, f τ = 0 := by
  rw [intervalIntegral.integral_congr (g := fun _ ↦ 0), intervalIntegral.integral_zero]
  intro τ hτ
  rw [uIcc_of_ge ht] at hτ
  exact hf τ (by rw [abs_of_nonpos (by linarith [hτ.2])]; linarith [hτ.2])

lemma int_right {f : ℝ → ℝ} (hc : Continuous f) (hf : ∀ τ, 1 ≤ |τ| → f τ = 0) {t : ℝ}
    (ht : 1 ≤ t) : ∫ τ in (-1 : ℝ)..t, f τ = ∫ τ in (-1 : ℝ)..1, f τ := by
  rw [← intervalIntegral.integral_add_adjacent_intervals (hc.intervalIntegrable _ 1)
    (hc.intervalIntegrable _ t), intervalIntegral.integral_congr (a := 1) (g := fun _ ↦ 0),
    intervalIntegral.integral_zero, add_zero]
  intro τ hτ
  rw [uIcc_of_le ht] at hτ
  exact hf τ (by rw [abs_of_nonneg (by linarith [hτ.1])]; exact hτ.1)

lemma cC_left (b : ℝ) {t : ℝ} (ht : t ≤ -1) : cC b t = 0 :=
  int_left (fun τ hτ ↦ by rw [cd_zero hτ]; ring) ht

lemma cZ_left (b : ℝ) {t : ℝ} (ht : t ≤ -1) : cZ' b t = 0 :=
  int_left (fun τ hτ ↦ by rw [cd_zero hτ]; ring) ht

lemma cC_right (b : ℝ) {t : ℝ} (ht : 1 ≤ t) : cC b t = cC b 1 :=
  int_right (cC_cont b) (fun τ hτ ↦ by rw [cd_zero hτ]; ring) ht

lemma cZ_right (b : ℝ) {t : ℝ} (ht : 1 ≤ t) : cZ' b t = 0 := by
  have h1 : cZ' b t = cZ' b 1 := int_right (cZ_cont b) (fun τ hτ ↦ by rw [cd_zero hτ]; ring) ht
  have h3 := intervalIntegral.integral_comp_neg (a := (-1 : ℝ)) (b := 1)
    (fun τ ↦ Real.sin (2 * b * τ) * deriv cb τ ^ 2)
  have h4 : ∫ τ in (-1 : ℝ)..1, Real.sin (2 * b * -τ) * deriv cb (-τ) ^ 2 =
      -∫ τ in (-1 : ℝ)..1, Real.sin (2 * b * τ) * deriv cb τ ^ 2 := by
    rw [← intervalIntegral.integral_neg]
    refine intervalIntegral.integral_congr fun τ _ ↦ ?_
    simp only [cd_neg, mul_neg, Real.sin_neg]
    ring
  rw [neg_neg, h4] at h3
  have h2 : cZ' b 1 = ∫ τ in (-1 : ℝ)..1, Real.sin (2 * b * τ) * deriv cb τ ^ 2 := rfl
  rw [h1]
  linarith

lemma int_bound {f : ℝ → ℝ} (hc : Continuous f) (hf : ∀ τ, 1 ≤ |τ| → f τ = 0) {a : ℝ} (ha : 0 ≤ a)
    (hfa : ∀ τ ∈ Icc (-1 : ℝ) 1, |f τ| ≤ a * deriv cb τ ^ 2) (t : ℝ) :
    |∫ τ in (-1 : ℝ)..t, f τ| ≤ a * cn := by
  have hcn := cn_pos
  have key : ∀ t ∈ Icc (-1 : ℝ) 1, |∫ τ in (-1 : ℝ)..t, f τ| ≤ a * cn := fun t ht ↦ by
    have hi : ∀ u v : ℝ, IntervalIntegrable (fun τ ↦ a * deriv cb τ ^ 2) volume u v := fun u v ↦
      (continuous_const.mul (cd_cont.pow 2)).intervalIntegrable _ _
    calc |∫ τ in (-1 : ℝ)..t, f τ| ≤ ∫ τ in (-1 : ℝ)..t, a * deriv cb τ ^ 2 := by
          rw [← Real.norm_eq_abs]
          refine intervalIntegral.norm_integral_le_of_norm_le ht.1 (.of_forall fun τ hτ ↦ ?_)
            (hi _ _)
          exact hfa τ ⟨hτ.1.le, hτ.2.trans ht.2⟩
      _ ≤ ∫ τ in (-1 : ℝ)..1, a * deriv cb τ ^ 2 := by
          rw [← intervalIntegral.integral_add_adjacent_intervals (hi (-1) t) (hi t 1)]
          have : 0 ≤ ∫ τ in t..1, a * deriv cb τ ^ 2 :=
            intervalIntegral.integral_nonneg ht.2 fun _ _ ↦ by positivity
          linarith
      _ = _ := intervalIntegral.integral_const_mul _ _
  rcases le_or_gt t (-1) with h | h
  · rw [int_left hf h, abs_zero]
    positivity
  rcases le_or_gt t 1 with h' | h'
  · exact key t ⟨h.le, h'⟩
  · rw [int_right hc hf h'.le]
    exact key 1 ⟨by norm_num, le_rfl⟩

lemma cC_bound (b t : ℝ) : |cC b t| ≤ cn := by
  have := int_bound (cC_cont b) (fun τ hτ ↦ by rw [cd_zero hτ]; ring) zero_le_one (fun τ _ ↦ by
    rw [abs_mul, abs_of_nonneg (sq_nonneg (deriv cb τ))]
    gcongr
    exact Real.abs_cos_le_one _) t
  rwa [one_mul] at this

lemma cZ_bound (hb : 0 ≤ b) (t : ℝ) : |cZ' b t| ≤ 2 * b * cn :=
  int_bound (cZ_cont b) (fun τ hτ ↦ by rw [cd_zero hτ]; ring) (by positivity) (fun τ hτ ↦ by
    rw [abs_mul, abs_of_nonneg (sq_nonneg (deriv cb τ))]
    gcongr
    refine Real.abs_sin_le_abs.trans ?_
    rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ 2 * b)]
    have : |τ| ≤ 1 := abs_le.2 hτ
    nlinarith) t

lemma cC_one_ge (hb : 0 ≤ b) (hb1 : b ≤ 1 / 2) : cn / 2 ≤ cC b 1 := by
  have h1 : cn / 2 = ∫ τ in (-1 : ℝ)..1, 1 / 2 * deriv cb τ ^ 2 := by
    rw [intervalIntegral.integral_const_mul, cn]
    ring
  rw [h1, cC]
  refine intervalIntegral.integral_mono_on (by norm_num)
    ((continuous_const.mul (cd_cont.pow 2)).intervalIntegrable _ _)
    ((cC_cont b).intervalIntegrable _ _) fun τ hτ ↦ ?_
  gcongr
  have h2 := Real.one_sub_sq_div_two_le_cos (x := 2 * b * τ)
  have h3 : (2 * b * τ) ^ 2 ≤ 1 := by
    rw [← sq_abs, abs_mul, abs_of_nonneg (by positivity : 0 ≤ 2 * b)]
    have : |τ| ≤ 1 := abs_le.2 hτ
    refine pow_le_one₀ (by positivity) ?_
    nlinarith [abs_nonneg τ]
  linarith

end

lemma sin_ge {δ x : ℝ} (hδ : 0 ≤ δ) (h1 : δ ≤ x) (h2 : x ≤ Real.pi - δ) : δ / 2 ≤ Real.sin x := by
  have key : ∀ x, δ ≤ x → x ≤ Real.pi / 2 → δ / 2 ≤ Real.sin x := fun x h1 h2 ↦ by
    have h3 := Real.mul_le_sin (hδ.trans h1) h2
    have h4 : 1 / 2 ≤ 2 / Real.pi := by
      rw [div_le_div_iff₀ (by norm_num) Real.pi_pos]
      linarith [Real.pi_le_four]
    have h5 : 1 / 2 * δ ≤ 2 / Real.pi * x := by gcongr
    linarith
  rcases le_total x (Real.pi / 2) with h | h
  · exact key x h1 h
  · rw [← Real.sin_pi_sub]
    exact key _ (by linarith) (by linarith)

section

variable (b α γ : ℝ)

/-- The rescaled variable. -/
noncomputable def ct (φ : ℝ) : ℝ := (φ - γ / 2) / b

/-- The function `g`. -/
noncomputable def cg (φ : ℝ) : ℝ := 1 + α * b * cb (ct b γ φ)

/-- The integral `∫₀^φ sin (2 φ - 2 s) g'(s)² ds`. -/
noncomputable def cI (φ : ℝ) : ℝ := b * α ^ 2 *
  (Real.sin (2 * φ - γ) * cC b (ct b γ φ) - Real.cos (2 * φ - γ) * cZ' b (ct b γ φ))

/-- Its derivative. -/
noncomputable def cI' (φ : ℝ) : ℝ := b * α ^ 2 *
  (2 * Real.cos (2 * φ - γ) * cC b (ct b γ φ) + 2 * Real.sin (2 * φ - γ) * cZ' b (ct b γ φ))

variable {b α γ}

lemma ct_deriv (φ : ℝ) : HasDerivAt (ct b γ) (1 / b) φ :=
  ((hasDerivAt_id φ).sub_const (γ / 2)).div_const b

lemma cg_deriv (hb : b ≠ 0) (φ : ℝ) :
    HasDerivAt (cg b α γ) (α * deriv cb (ct b γ φ)) φ := by
  have h := ((HasDerivAt.comp φ (cb_diff (ct b γ φ)) (ct_deriv φ)).const_mul (α * b)).const_add 1
  refine h.congr_deriv ?_
  field_simp

lemma cg_deriv2 (φ : ℝ) :
    HasDerivAt (fun φ ↦ α * deriv cb (ct b γ φ)) (α / b * deriv (deriv cb) (ct b γ φ)) φ := by
  have h := (HasDerivAt.comp φ (cdd_diff (ct b γ φ)) (ct_deriv φ)).const_mul α
  refine h.congr_deriv ?_
  ring

lemma ct_mul (hb : b ≠ 0) (φ : ℝ) : 2 * b * ct b γ φ = 2 * φ - γ := by
  rw [ct]
  field_simp

lemma arg_deriv (φ : ℝ) : HasDerivAt (fun φ : ℝ ↦ 2 * φ - γ) 2 φ := by
  simpa using ((hasDerivAt_id φ).const_mul 2).sub_const γ

lemma cI_deriv (hb : b ≠ 0) (φ : ℝ) : HasDerivAt (cI b α γ) (cI' b α γ φ) φ := by
  have h1 := HasDerivAt.comp φ (cC_deriv b (ct b γ φ)) (ct_deriv φ)
  have h2 := HasDerivAt.comp φ (cZ_deriv b (ct b γ φ)) (ct_deriv φ)
  have h := (((arg_deriv (γ := γ) φ).sin.mul h1).sub ((arg_deriv (γ := γ) φ).cos.mul h2)).const_mul
    (b * α ^ 2)
  refine h.congr_deriv ?_
  simp only [ct_mul hb, Function.comp_apply, cI']
  ring

lemma cI'_deriv (hb : b ≠ 0) (φ : ℝ) :
    HasDerivAt (cI' b α γ) (-4 * cI b α γ φ + 2 * (α * deriv cb (ct b γ φ)) ^ 2) φ := by
  have h1 := HasDerivAt.comp φ (cC_deriv b (ct b γ φ)) (ct_deriv φ)
  have h2 := HasDerivAt.comp φ (cZ_deriv b (ct b γ φ)) (ct_deriv φ)
  have h := ((((arg_deriv (γ := γ) φ).cos.const_mul 2).mul h1).add
    (((arg_deriv (γ := γ) φ).sin.const_mul 2).mul h2)).const_mul (b * α ^ 2)
  refine h.congr_deriv ?_
  simp only [ct_mul hb, Function.comp_apply, cI]
  have := Real.sin_sq_add_cos_sq (2 * φ - γ)
  field_simp
  linear_combination (2 * α ^ 2 * deriv cb (ct b γ φ) ^ 2) * this

lemma cI_bound (hb : 0 < b) {E : ℝ} (hE : b * α ^ 2 ≤ E) (φ : ℝ) :
    |cI b α γ φ| ≤ E * ((|Real.sin (2 * φ - γ)| + 2 * b) * cn) ∧
    |cI' b α γ φ| ≤ E * ((2 + 4 * b) * cn) := by
  have hcn := cn_pos
  have c1 := cC_bound b (ct b γ φ)
  have c2 := cZ_bound hb.le (ct b γ φ)
  have s1 := Real.abs_sin_le_one (2 * φ - γ)
  have s2 := Real.abs_cos_le_one (2 * φ - γ)
  have h0 : 0 ≤ b * α ^ 2 := by positivity
  rw [cI, cI', abs_mul (b * α ^ 2), abs_mul (b * α ^ 2), abs_of_nonneg h0]
  constructor
  · refine mul_le_mul hE ?_ (abs_nonneg _) (h0.trans hE)
    refine (abs_sub _ _).trans ?_
    rw [abs_mul, abs_mul, add_mul]
    refine add_le_add (by gcongr) ?_
    calc _ ≤ 1 * (2 * b * cn) := by gcongr
      _ = _ := one_mul _
  · refine mul_le_mul hE ?_ (abs_nonneg _) (h0.trans hE)
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul, abs_mul, abs_mul, abs_two]
    calc _ ≤ 2 * 1 * cn + 2 * 1 * (2 * b * cn) := by gcongr
      _ = _ := by ring

lemma ct_le (hb : 0 < b) {φ : ℝ} (h : φ ≤ γ / 2 - b) : ct b γ φ ≤ -1 := by
  rw [ct, div_le_iff₀ hb]
  linarith

lemma ct_ge (hb : 0 < b) {φ : ℝ} (h : γ / 2 + b ≤ φ) : 1 ≤ ct b γ φ := by
  rw [ct, le_div_iff₀ hb]
  linarith

end

lemma corner_bounds {T i i' u v d c : ℝ} (i1 : |i| ≤ 6) (i2 : |i'| ≤ 12) (s1 : |u| ≤ 1)
    (s2 : |v| ≤ 1) (g3 : c ^ 2 ≤ T ^ 2) (g4 : d ^ 2 ≤ T ^ 2) (g5 : |c * d| ≤ T * T) :
    |2 * c ^ 2 - 2 / 3 * v - i| ≤ 4 * T ^ 2 + 20 ∧ |-(2 / 3) * u + 1 / 2 * i'| ≤ 4 * T ^ 2 + 20 ∧
    |4 * c * d + 4 / 3 * u - i'| ≤ 4 * T ^ 2 + 20 ∧
    |-(4 / 3) * v - 2 * i + d ^ 2| ≤ 4 * T ^ 2 + 20 ∧
    |2 * c ^ 2 - 2 * v - 3 * i| ≤ 4 * T ^ 2 + 20 := by
  rw [abs_le] at i1 i2 s1 s2 g5
  simp only [abs_le]
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;> nlinarith

/-- **The functions of the angle in the model at a corner.** -/
theorem exists_corner {γ₀ : ℝ} (hγ₀ : 0 < γ₀) : ∃ S c₀ : ℝ, 1 ≤ S ∧ 0 < c₀ ∧
    ∀ γ, γ₀ ≤ γ → γ ≤ Real.pi - γ₀ → ∃ g m₁ m₂ m₁' m₂' h : ℝ → ℝ, ContDiff ℝ 2 g ∧
      (∀ φ, HasDerivAt m₁ (m₁' φ) φ) ∧ (∀ φ, HasDerivAt m₂ (m₂' φ) φ) ∧
      (∀ φ, 3 * m₁ φ = 4 * g φ ^ 2 + h φ ∧ 2 * m₂ φ = 4 * g φ * deriv g φ - m₁' φ ∧
        m₂' φ + m₁ φ - deriv g φ ^ 2 = h φ) ∧
      (∀ φ, |g φ| ≤ S ∧ |deriv g φ| ≤ S ∧ |deriv (deriv g) φ| ≤ S ∧ |m₁ φ| ≤ S ∧ |m₂ φ| ≤ S ∧
        |m₁' φ| ≤ S ∧ |m₂' φ| ≤ S ∧ |h φ| ≤ S) ∧
      (∀ φ ≤ γ₀ / 4, g φ = 1 ∧ h φ = 4 * Real.sin φ ^ 2 ∧
        m₂ φ = -(4 / 3 * (Real.sin φ * Real.cos φ))) ∧
      (∀ φ, γ - γ₀ / 4 ≤ φ → g φ = 1 ∧ h φ = 4 * Real.sin (γ - φ) ^ 2 ∧
        m₂ φ = 4 / 3 * (Real.sin (γ - φ) * Real.cos (γ - φ))) ∧
      ∀ φ, γ₀ / 4 ≤ φ → φ ≤ γ - γ₀ / 4 → c₀ ≤ h φ := by
  obtain ⟨S₁, hS₁, hbd⟩ := exists_cb_bound
  have hcn := cn_pos
  by_cases hne : γ₀ ≤ Real.pi / 2
  swap
  · exact ⟨1, 1, le_rfl, one_pos, fun γ h1 h2 ↦ absurd (h1.trans h2) (by linarith)⟩
  have hγ2 : γ₀ ≤ 2 := by linarith [Real.pi_le_four]
  set b := γ₀ ^ 2 / 1024 with hb
  have hb0 : 0 < b := by positivity
  have hb8 : b ≤ γ₀ / 8 := by rw [hb]; nlinarith
  have hb2 : b ≤ 1 / 2 := by linarith
  set J := cC b 1 with hJ
  have hJ1 : cn / 2 ≤ J := cC_one_ge hb0.le hb2
  have hJ0 : 0 < J := by linarith
  -- bounds which do not depend on `γ`
  set L := 1 + 4 / (3 * b * J) with hL
  have hL1 : 1 ≤ L := by
    have : 0 < 4 / (3 * b * J) := by positivity
    linarith
  set T := 1 + L * S₁ * (1 + 1 / b) with hT
  have hT0 : 0 ≤ L * S₁ := by positivity
  have hT1 : 1 ≤ T := by
    have : 0 ≤ L * S₁ * (1 + 1 / b) := by positivity
    linarith
  have hTT : T ≤ T ^ 2 := by nlinarith
  refine ⟨4 * T ^ 2 + 20, γ₀ ^ 2 / 32, by nlinarith, by positivity, fun γ h1 h2 ↦ ?_⟩
  have hs0 : 0 < Real.sin γ := Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
  have hs1 := Real.sin_le_one γ
  -- the amplitude
  set α := √(4 * Real.sin γ / (3 * b * J)) with hα
  have hα0 : 0 ≤ α := Real.sqrt_nonneg _
  have hα2 : α ^ 2 = 4 * Real.sin γ / (3 * b * J) := Real.sq_sqrt (by positivity)
  have hαL : α ≤ L := by
    have h3 : α ^ 2 ≤ 4 / (3 * b * J) := by
      rw [hα2]
      gcongr
      linarith
    nlinarith [sq_nonneg (α - 1)]
  have hEJ : b * α ^ 2 * J = 4 / 3 * Real.sin γ := by
    rw [hα2]
    field_simp
  have hE : b * α ^ 2 ≤ 8 / (3 * cn) := by
    rw [le_div_iff₀ (by positivity)]
    have h3 : b * α ^ 2 * (cn / 2) ≤ b * α ^ 2 * J := by gcongr
    linarith
  have hE2 : ∀ r : ℝ, 8 / (3 * cn) * (r * cn) = 8 / 3 * r := fun r ↦ by field_simp
  have dg : ∀ φ, HasDerivAt (cg b α γ) (α * deriv cb (ct b γ φ)) φ := cg_deriv hb0.ne'
  have dg' : deriv (cg b α γ) = fun φ ↦ α * deriv cb (ct b γ φ) := funext fun φ ↦ (dg φ).deriv
  have dI : ∀ φ, HasDerivAt (cI b α γ) (cI' b α γ φ) φ := cI_deriv hb0.ne'
  have dI' := fun φ ↦ cI'_deriv (b := b) (α := α) (γ := γ) hb0.ne' φ
  have d2 : ∀ φ : ℝ, HasDerivAt (fun φ : ℝ ↦ 2 * φ) 2 φ := fun φ ↦ by
    simpa using (hasDerivAt_id φ).const_mul 2
  have hcos : ∀ φ, Real.cos (2 * φ) = 1 - 2 * Real.sin φ ^ 2 := fun φ ↦ by
    rw [Real.cos_two_mul, Real.cos_sq']
    ring
  -- the functions
  refine ⟨cg b α γ, fun φ ↦ 2 * cg b α γ φ ^ 2 - 2 / 3 * Real.cos (2 * φ) - cI b α γ φ,
    fun φ ↦ -(2 / 3) * Real.sin (2 * φ) + 1 / 2 * cI' b α γ φ,
    fun φ ↦ 4 * cg b α γ φ * (α * deriv cb (ct b γ φ)) + 4 / 3 * Real.sin (2 * φ) - cI' b α γ φ,
    fun φ ↦ -(4 / 3) * Real.cos (2 * φ) - 2 * cI b α γ φ + (α * deriv cb (ct b γ φ)) ^ 2,
    fun φ ↦ 2 * cg b α γ φ ^ 2 - 2 * Real.cos (2 * φ) - 3 * cI b α γ φ,
    ?_, fun φ ↦ ?_, fun φ ↦ ?_, fun φ ↦ ⟨by ring, ?_, ?_⟩, fun φ ↦ ?_, fun φ hφ ↦ ?_,
    fun φ hφ ↦ ?_, fun φ hφ hφ' ↦ ?_⟩
  · have h3 : ContDiff ℝ 2 (ct b γ) := (contDiff_id.sub contDiff_const).div_const b
    exact contDiff_const.add (contDiff_const.mul
      ((cb_smooth.of_le (by norm_cast)).comp h3))
  · refine (((((dg φ).pow 2).const_mul 2).sub ((d2 φ).cos.const_mul (2 / 3))).sub
      (dI φ)).congr_deriv ?_
    simp
    ring
  · refine (((d2 φ).sin.const_mul (-(2 / 3))).add ((dI' φ).const_mul (1 / 2))).congr_deriv ?_
    ring
  · rw [dg']
    ring
  · rw [dg']
    ring
  · obtain ⟨b1, b2, b3⟩ := hbd (ct b γ φ)
    obtain ⟨i1, i2⟩ := cI_bound (γ := γ) hb0 hE φ
    rw [hE2] at i1 i2
    have i3 := Real.abs_sin_le_one (2 * φ - γ)
    have s1 := Real.abs_sin_le_one (2 * φ)
    have s2 := Real.abs_cos_le_one (2 * φ)
    replace i1 : |cI b α γ φ| ≤ 6 := by linarith
    replace i2 : |cI' b α γ φ| ≤ 12 := by linarith
    have hb1 : 0 < 1 / b := by positivity
    have g0 : |cg b α γ φ| ≤ T := by
      refine (abs_add_le _ _).trans ?_
      rw [abs_one, abs_mul, abs_mul, abs_of_nonneg hα0, abs_of_pos hb0, hT]
      refine (add_le_add_iff_left 1).2 ?_
      calc α * b * |cb (ct b γ φ)| ≤ L * 1 * S₁ := by gcongr; linarith
        _ = L * S₁ * 1 := by ring
        _ ≤ _ := by gcongr; linarith
    have g1 : |α * deriv cb (ct b γ φ)| ≤ T := by
      rw [abs_mul, abs_of_nonneg hα0, hT]
      calc _ ≤ L * S₁ := by gcongr
        _ = L * S₁ * 1 := (mul_one _).symm
        _ ≤ L * S₁ * (1 + 1 / b) := by gcongr; linarith
        _ ≤ _ := by linarith
    have g2 : |α / b * deriv (deriv cb) (ct b γ φ)| ≤ T := by
      rw [abs_mul, abs_div, abs_of_nonneg hα0, abs_of_pos hb0, hT]
      calc _ ≤ L / b * S₁ := by gcongr
        _ = L * S₁ * (1 / b) := by ring
        _ ≤ L * S₁ * (1 + 1 / b) := by gcongr; linarith
        _ ≤ _ := by linarith
    have g3 : cg b α γ φ ^ 2 ≤ T ^ 2 := by
      rw [← sq_abs]
      gcongr
    have g4 : (α * deriv cb (ct b γ φ)) ^ 2 ≤ T ^ 2 := by
      rw [← sq_abs]
      gcongr
    have g5 : |cg b α γ φ * (α * deriv cb (ct b γ φ))| ≤ T * T := by
      rw [abs_mul]
      gcongr
    rw [dg', (cg_deriv2 φ).deriv]
    refine ⟨g0.trans (by linarith), g1.trans (by linarith), g2.trans (by linarith), ?_⟩
    exact corner_bounds i1 i2 s1 s2 g3 g4 g5
  · have ht : ct b γ φ ≤ -1 := ct_le hb0 (by linarith)
    have hg : cg b α γ φ = 1 := by
      rw [cg, cb_zero (by rw [abs_of_nonpos (by linarith)]; linarith)]
      ring
    refine ⟨hg, ?_, ?_⟩
    · simp only [hg, cI, cC_left b ht, cZ_left b ht, hcos]
      ring
    · simp only [cI', cC_left b ht, cZ_left b ht, Real.sin_two_mul]
      ring
  · have ht : 1 ≤ ct b γ φ := ct_ge hb0 (by linarith)
    have hg : cg b α γ φ = 1 := by
      rw [cg, cb_zero (by rw [abs_of_nonneg (by linarith)]; linarith)]
      ring
    have c1 :
        Real.cos (2 * (γ - φ)) = Real.cos (2 * φ) + 2 * Real.sin γ * Real.sin (2 * φ - γ) := by
      rw [show 2 * (γ - φ) = γ - (2 * φ - γ) by ring,
        show Real.cos (2 * φ) = Real.cos (γ + (2 * φ - γ)) by ring_nf, Real.cos_sub, Real.cos_add]
      ring
    have c2 : Real.sin (2 * (γ - φ)) = -Real.sin (2 * φ) +
        2 * Real.sin γ * Real.cos (2 * φ - γ) := by
      rw [show 2 * (γ - φ) = γ - (2 * φ - γ) by ring,
        show Real.sin (2 * φ) = Real.sin (γ + (2 * φ - γ)) by ring_nf, Real.sin_sub, Real.sin_add]
      ring
    refine ⟨hg, ?_, ?_⟩
    · simp only [hg, cI, cC_right b ht, cZ_right b ht]
      have := hcos (γ - φ)
      linear_combination 2 * c1 - 2 * this - 3 * Real.sin (2 * φ - γ) * hEJ
    · simp only [cI', cC_right b ht, cZ_right b ht]
      have := Real.sin_two_mul (γ - φ)
      linear_combination Real.cos (2 * φ - γ) * hEJ - 2 / 3 * c2 + 2 / 3 * this
  · -- positivity
    have hsq : ∀ x, γ₀ / 4 ≤ x → x ≤ Real.pi - γ₀ / 4 → γ₀ ^ 2 / 16 ≤ 4 * Real.sin x ^ 2 :=
      fun x h3 h4 ↦ by
        have h5 := sin_ge (by linarith) h3 h4
        have h6 : (γ₀ / 4 / 2) ^ 2 ≤ Real.sin x ^ 2 := by gcongr
        linarith
    have h3 := hsq φ hφ (by linarith)
    have hg : 1 ≤ cg b α γ φ := by
      have : 0 ≤ α * b * cb (ct b γ φ) := mul_nonneg (by positivity) cb0.nonneg
      rw [cg]
      linarith
    have hg2 : 1 ≤ cg b α γ φ ^ 2 := one_le_pow₀ hg
    have hγp : 0 < γ₀ ^ 2 := by positivity
    rcases le_total φ (γ / 2 - b) with h4 | h4
    · have ht := ct_le hb0 h4
      simp only [cI, cC_left b ht, cZ_left b ht, hcos]
      linarith
    rcases le_total (γ / 2 + b) φ with h5 | h5
    · have ht := ct_ge hb0 h5
      have c1 : Real.cos (2 * (γ - φ)) = Real.cos (2 * φ) +
          2 * Real.sin γ * Real.sin (2 * φ - γ) := by
        rw [show 2 * (γ - φ) = γ - (2 * φ - γ) by ring,
          show Real.cos (2 * φ) = Real.cos (γ + (2 * φ - γ)) by ring_nf, Real.cos_sub, Real.cos_add]
        ring
      have h6 := hsq (γ - φ) (by linarith) (by linarith)
      have h7 : cI b α γ φ = 4 / 3 * Real.sin γ * Real.sin (2 * φ - γ) := by
        simp only [cI, cC_right b ht, cZ_right b ht]
        linear_combination Real.sin (2 * φ - γ) * hEJ
      have h8 := hcos (γ - φ)
      simp only [h7]
      linarith
    · have i1 := (cI_bound (γ := γ) hb0 hE φ).1
      rw [hE2] at i1
      have h6 : |Real.sin (2 * φ - γ)| ≤ 2 * b :=
        Real.abs_sin_le_abs.trans (abs_le.2 ⟨by linarith, by linarith⟩)
      have h7 := (abs_le.1 i1).2
      have h8 : 32 * b = γ₀ ^ 2 / 32 := by rw [hb]; ring
      simp only [hcos]
      linarith

end Confinement
