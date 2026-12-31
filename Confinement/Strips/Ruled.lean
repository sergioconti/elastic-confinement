/-
Copyright (c) 2026 Sergio Conti, Francesco Maggi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sergio Conti, Francesco Maggi
-/
import Confinement.Filling.Local

/-!
# Ruled strips

[CM], Section 6.2. Let `ψ`, `z` be functions of one variable. For each `v` the line
`x₀ = v + z(v) x₁` is a ruling. The scalar `∫_a^v ψ(s) (x₀ - s - z(s) x₁) ds`, where `v` is the
ruling which contains `x`, has the gradient `∫_a^v ψ (1, -z)`, since the integrand vanishes at
`s = v`. The components of the vector have the same form, with `2 ψ p_i` in place of `ψ`. The pair
is exact. No regularity of `ψ` is needed.
-/

open Set Metric Filter Topology MeasureTheory intervalIntegral

namespace Confinement

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)

/-- `∫ (∫ u) u = (∫ u)² / 2`. -/
lemma integral_primitive_mul {u : ℝ → ℝ} (hu : ∀ a b, IntervalIntegrable u volume a b) (a b : ℝ) :
    ∫ s in a..b, 2 * (∫ t in a..s, u t) * u s = (∫ t in a..b, u t) ^ 2 := by
  have h1 : AbsolutelyContinuousOnInterval (fun x ↦ ∫ t in a..x, u t) a b :=
    (hu a b).absolutelyContinuousOnInterval_intervalIntegral left_mem_uIcc
  have h2 := AbsolutelyContinuousOnInterval.integral_deriv_mul_eq_sub h1 h1
  rw [integral_same, mul_zero, sub_zero, ← pow_two] at h2
  rw [← h2]
  refine integral_congr_ae ?_
  filter_upwards [(hu a b).ae_hasDerivAt_integral] with x hx hxm
  rw [(hx (uIoc_subset_uIcc hxm) a left_mem_uIcc).deriv]
  ring

namespace Ruled

variable (a : ℝ) (ψ z : ℝ → ℝ)

/-- The function which is affine on the rulings. -/
noncomputable def R (v : ℝ) (q : ℝ²) : ℝ := ∫ s in a..v, ψ s * (q 0 - s - z s * q 1)

/-- The components of the gradient. -/
noncomputable def g₀ (v : ℝ) : ℝ := ∫ s in a..v, ψ s
noncomputable def g₁ (v : ℝ) : ℝ := -∫ s in a..v, ψ s * z s

/-- The constant term. -/
noncomputable def c₀ (v : ℝ) : ℝ := -∫ s in a..v, ψ s * s

/-- The functions `ψ` and `z`: `ψ` is bounded and measurable, `z` is bounded and Lipschitz. -/
structure OK (S Z L : ℝ) : Prop where
  meas : Measurable ψ
  bdd : ∀ s, |ψ s| ≤ S
  z_bdd : ∀ s, |z s| ≤ Z
  z_lip : ∀ s t, |z s - z t| ≤ L * |s - t|

variable {a ψ z} {S Z L : ℝ}

lemma integrable_of_bdd {f : ℝ → ℝ} (hf : Measurable f) {S : ℝ} (h : ∀ s, |f s| ≤ S) (a b : ℝ) :
    IntervalIntegrable f volume a b :=
  (intervalIntegrable_const (c := S)).mono_fun hf.aestronglyMeasurable
    (.of_forall fun s ↦ (h s).trans (le_abs_self S))

namespace OK

variable (H : OK ψ z S Z L)
include H

lemma cont_z : Continuous z := by
  refine (LipschitzWith.of_dist_le_mul (K := L.toNNReal) fun s t ↦ ?_).continuous
  rw [Real.dist_eq, Real.dist_eq]
  exact (H.z_lip s t).trans (mul_le_mul_of_nonneg_right (Real.le_coe_toNNReal L) (abs_nonneg _))

lemma int (b c : ℝ) : IntervalIntegrable ψ volume b c := integrable_of_bdd H.meas H.bdd b c

lemma int_mul {f : ℝ → ℝ} (hf : Continuous f)
    (b c : ℝ) : IntervalIntegrable (fun s ↦ ψ s * f s) volume b c :=
  (H.int b c).mul_continuousOn hf.continuousOn

lemma R_eq (v : ℝ) (q : ℝ²) : R a ψ z v q = g₀ a ψ v * q 0 + g₁ a ψ z v * q 1 + c₀ a ψ v := by
  have h0 := (H.int a v).mul_const (q 0)
  have h1 := H.int_mul continuous_id a v
  have h2 := (H.int_mul H.cont_z a v).mul_const (q 1)
  have e : R a ψ z v q =
      (∫ s in a..v, ψ s * q 0) - (∫ s in a..v, ψ s * z s * q 1) - ∫ s in a..v, ψ s * id s := by
    rw [← integral_sub h0 h2, ← integral_sub (h0.sub h2) h1, R]
    refine integral_congr fun s _ ↦ ?_
    simp only [id]
    ring
  rw [e, intervalIntegral.integral_mul_const, intervalIntegral.integral_mul_const, g₀, g₁, c₀]
  simp only [id]
  ring

/-- **The gradient.** `v` is the parameter of the ruling which contains the point. -/
theorem hasFDerivAt {v : ℝ² → ℝ} {q : ℝ²} {K r : ℝ}
    (hr : 0 < r) (hv : ∀ᶠ y in 𝓝 q, y 0 = v y + z (v y) * y 1)
    (hY : ∀ᶠ y in 𝓝 q, |y 1| ≤ r) (hvK : ∀ᶠ y in 𝓝 q, |v y - v q| ≤ K * ‖y - q‖) :
    HasFDerivAt (fun y ↦ R a ψ z (v y) y) (g₀ a ψ (v q) • co 0 + g₁ a ψ z (v q) • co 1) q := by
  have hL : 0 ≤ L := by
    have := (abs_nonneg _).trans (H.z_lip 1 0)
    simpa using this
  have hS : 0 ≤ S := (abs_nonneg _).trans (H.bdd 0)
  obtain ⟨T, hT⟩ : ∃ T : ℝ² →L[ℝ] ℝ, T = g₀ a ψ (v q) • co 0 + g₁ a ψ z (v q) • co 1 := ⟨_, rfl⟩
  rw [← hT]
  suffices h :
      HasFDerivAt (fun y ↦ R a ψ z (v y) y - R a ψ z (v q) q - T (y - q)) (0 : ℝ² →L[ℝ] ℝ) q by
    have h1 : HasFDerivAt (fun y ↦ T (y - q)) T q :=
      T.hasFDerivAt.comp q ((hasFDerivAt_id q).sub_const q)
    have h2 := (h.add h1).add_const (R a ψ z (v q) q)
    rw [zero_add] at h2
    refine h2.congr_of_eventuallyEq (.of_forall fun y ↦ ?_)
    simp
  refine Asymptotics.IsBigO.hasFDerivAt (n := 2) ?_ one_lt_two
  rw [hT]
  refine Asymptotics.IsBigO.of_bound (S * (1 + L * r) * K ^ 2) ?_
  filter_upwards [hv, hY, hvK] with y h1 h2 h3
  have e : R a ψ z (v y) y - R a ψ z (v q) q - (g₀ a ψ (v q) • co 0 + g₁ a ψ z (v q) • co 1)
      (y - q) = ∫ s in v q..v y, ψ s * (y 0 - s - z s * y 1) := by
    have e1 : R a ψ z (v y) y - R a ψ z (v q) y = ∫ s in v q..v y, ψ s * (y 0 - s - z s * y 1) := by
      have hc : Continuous fun s ↦ y 0 - s - z s * y 1 := by
        have := H.cont_z
        fun_prop
      exact integral_interval_sub_left (H.int_mul hc _ _) (H.int_mul hc _ _)
    rw [← e1, H.R_eq (v q) q, H.R_eq (v q) y]
    simp
    ring
  rw [e, norm_pow, norm_norm]
  have h4 : ∀ s ∈ uIoc (v q) (v y), ‖ψ s * (y 0 - s - z s * y 1)‖ ≤
      S * ((1 + L * r) * |v y - v q|) := fun s hs ↦ by
    have h5 : |v y - s| ≤ |v y - v q| := by
      rcases mem_uIoc.1 hs with h | h
      · rw [abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)]
        linarith
      · rw [abs_of_nonpos (by linarith), abs_of_nonpos (by linarith)]
        linarith
    have e2 : y 0 - s - z s * y 1 = (v y - s) + (z (v y) - z s) * y 1 := by
      rw [h1]
      ring
    rw [Real.norm_eq_abs, abs_mul, e2]
    refine mul_le_mul (H.bdd s) ?_ (abs_nonneg _) hS
    calc _ ≤ |v y - s| + |z (v y) - z s| * |y 1| := (abs_add_le _ _).trans (by rw [abs_mul])
      _ ≤ |v y - s| + L * |v y - s| * r := by gcongr; exact H.z_lip _ _
      _ = (1 + L * r) * |v y - s| := by ring
      _ ≤ _ := by gcongr
  refine (norm_integral_le_of_norm_le_const h4).trans ?_
  calc S * ((1 + L * r) * |v y - v q|) * |v y - v q| = S * (1 + L * r) * |v y - v q| ^ 2 := by ring
    _ ≤ S * (1 + L * r) * (K * ‖y - q‖) ^ 2 := by gcongr
    _ = _ := by ring

end OK

/-! ### The rulings -/

/-- The parameter of the ruling which contains the point. -/
noncomputable def par (z : ℝ → ℝ) (q : ℝ²) : ℝ := Classical.epsilon fun v ↦ q 0 = v + z v * q 1

/-- The rulings are ordered if `|x₁| ≤ r` and `L r ≤ 1/2`. -/
structure Ord (z : ℝ → ℝ) (Z L r : ℝ) : Prop where
  bdd : ∀ s, |z s| ≤ Z
  lip : ∀ s t, |z s - z t| ≤ L * |s - t|
  r_pos : 0 < r
  small : L * r ≤ 1 / 2

namespace Ord

variable {r : ℝ} (O : Ord z Z L r)
include O

lemma L_nonneg : 0 ≤ L := by
  have := (abs_nonneg _).trans (O.lip 1 0)
  simpa using this

lemma cont : Continuous z := by
  refine (LipschitzWith.of_dist_le_mul (K := L.toNNReal) fun s t ↦ ?_).continuous
  rw [Real.dist_eq, Real.dist_eq]
  exact (O.lip s t).trans (mul_le_mul_of_nonneg_right (Real.le_coe_toNNReal L) (abs_nonneg _))

/-- Every point with `|x₁| ≤ r` is on a ruling. -/
lemma par_spec {q : ℝ²} (hq : |q 1| ≤ r) : q 0 = par z q + z (par z q) * q 1 := by
  have hc := O.cont
  have hb : ∀ s, |z s * q 1| ≤ Z * r := fun s ↦ by
    rw [abs_mul]
    exact mul_le_mul (O.bdd s) hq (abs_nonneg _) ((abs_nonneg _).trans (O.bdd s))
  have h : ∃ v, q 0 = v + z v * q 1 := by
    obtain ⟨v, hv⟩ := mem_range_of_exists_le_of_exists_ge (f := fun v ↦ v + z v * q 1)
        (c := q 0) (by fun_prop) ⟨q 0 - Z * r, by linarith [(abs_le.1 (hb (q 0 - Z * r))).2]⟩
        ⟨q 0 + Z * r, by linarith [(abs_le.1 (hb (q 0 + Z * r))).1]⟩
    exact ⟨v, hv.symm⟩
  exact Classical.epsilon_spec h

/-- The parameter is a Lipschitz function. -/
lemma par_lip {q y : ℝ²} {v v' : ℝ} (hq : |q 1| ≤ r) (h : q 0 = v + z v * q 1)
    (h' : y 0 = v' + z v' * y 1) : |v' - v| ≤ 2 * (1 + Z) * ‖y - q‖ := by
  have h0 : |y 0 - q 0| ≤ ‖y - q‖ := PiLp.norm_apply_le (y - q) 0
  have h1 : |y 1 - q 1| ≤ ‖y - q‖ := PiLp.norm_apply_le (y - q) 1
  have hZ : 0 ≤ Z := (abs_nonneg _).trans (O.bdd 0)
  have hL := O.L_nonneg
  have e : v' - v = (y 0 - q 0) - z v' * (y 1 - q 1) - (z v' - z v) * q 1 := by linarith
  have h2 : |(z v' - z v) * q 1| ≤ 1 / 2 * |v' - v| := by
    rw [abs_mul]
    calc _ ≤ L * |v' - v| * r := mul_le_mul (O.lip _ _) hq (abs_nonneg _) (by positivity)
      _ = L * r * |v' - v| := by ring
      _ ≤ _ := by gcongr; exact O.small
  have h3 : |z v' * (y 1 - q 1)| ≤ Z * ‖y - q‖ := by
    rw [abs_mul]
    exact mul_le_mul (O.bdd _) h1 (abs_nonneg _) hZ
  have h4 : |v' - v| ≤ ‖y - q‖ + Z * ‖y - q‖ + 1 / 2 * |v' - v| := by
    conv_lhs => rw [e]
    exact (abs_sub _ _).trans (add_le_add ((abs_sub _ _).trans (add_le_add h0 h3)) h2)
  linarith

/-- The ruling is unique. -/
lemma par_eq {q : ℝ²} (hq : |q 1| ≤ r) {v : ℝ} (h : q 0 = v + z v * q 1) : par z q = v := by
  have := O.par_lip hq h (O.par_spec hq)
  rw [sub_self, norm_zero, mul_zero] at this
  exact sub_eq_zero.1 (abs_nonpos_iff.1 this)

end Ord

/-! ### The pair -/

/-- The scalar of the strip. -/
noncomputable def F (a : ℝ) (ψ z : ℝ → ℝ) (q : ℝ²) : ℝ := R a ψ z (par z q) q

/-- The density of the components of the vector. -/
noncomputable def dens (a : ℝ) (ψ z : ℝ → ℝ) (j : Fin 2) (s : ℝ) : ℝ :=
  2 * ψ s * if j = 0 then g₀ a ψ s else g₁ a ψ z s

/-- The components of the vector. -/
noncomputable def W (a : ℝ) (ψ z : ℝ → ℝ) (j : Fin 2) : ℝ² → ℝ := F a (dens a ψ z j) z

/-- The function `ψ` is bounded, measurable, and zero outside of `[a, b]`. -/
structure Dens (a b : ℝ) (ψ : ℝ → ℝ) (S : ℝ) : Prop where
  le : a ≤ b
  meas : Measurable ψ
  bdd : ∀ s, |ψ s| ≤ S
  zero : ∀ s, s ∉ Icc a b → ψ s = 0

namespace Dens

variable {b : ℝ} (D : Dens a b ψ S)
include D

/-- Primitives are bounded. -/
lemma prim_le (v : ℝ) : |∫ s in a..v, ψ s| ≤ S * (b - a) := by
  have hS : 0 ≤ S := (abs_nonneg _).trans (D.bdd 0)
  have hab := D.le
  have hi := fun b c ↦ integrable_of_bdd D.meas D.bdd b c
  -- the integral over an interval without points of `(a, b)` is zero
  have h0 : ∀ c d : ℝ, (∀ s ∈ uIoc c d, s ≠ a → s ∉ Icc a b) → ∫ s in c..d, ψ s = 0 :=
    fun c d h ↦ by
    refine integral_zero_ae ?_
    filter_upwards [Measure.ae_ne volume a] with s hs hm
    exact D.zero s (h s hm hs)
  have h1 : ∀ c ∈ Icc a b, |∫ s in a..c, ψ s| ≤ S * (b - a) := fun c hc ↦ by
    refine (norm_integral_le_of_norm_le_const (f := ψ) (C := S) fun s _ ↦ D.bdd s).trans ?_
    rw [abs_of_nonneg (by linarith [hc.1])]
    exact mul_le_mul_of_nonneg_left (by linarith [hc.2]) hS
  rcases le_total v a with h | h
  · rw [h0 a v fun s hs hne hm ↦ ?_, abs_zero]
    · exact mul_nonneg hS (by linarith)
    · rw [uIoc_of_ge h] at hs
      exact hne (le_antisymm hs.2 hm.1)
  · rcases le_total v b with h' | h'
    · exact h1 v ⟨h, h'⟩
    · rw [← integral_add_adjacent_intervals (hi a b) (hi b v), h0 b v fun s hs _ hm ↦ ?_, add_zero]
      · exact h1 b ⟨hab, le_rfl⟩
      · rw [uIoc_of_le h'] at hs
        exact absurd hm.2 (not_le.2 hs.1)

/-- To the left of the strip primitives are zero. -/
lemma prim_left {v : ℝ} (hv : v ≤ a) : ∫ s in a..v, ψ s = 0 := by
  refine integral_zero_ae ?_
  filter_upwards [Measure.ae_ne volume a] with s hs hm
  rw [uIoc_of_ge hv] at hm
  exact D.zero s fun h ↦ hs (le_antisymm hm.2 h.1)

/-- To the right of the strip primitives are constant. -/
lemma prim_right {v : ℝ} (hv : b ≤ v) : ∫ s in a..v, ψ s = ∫ s in a..b, ψ s := by
  have hi := fun b c ↦ integrable_of_bdd D.meas D.bdd b c
  have h0 : ∫ s in b..v, ψ s = 0 := by
    refine integral_zero_ae (.of_forall fun s hm ↦ ?_)
    rw [uIoc_of_le hv] at hm
    exact D.zero s fun h ↦ absurd h.2 (not_le.2 hm.1)
  rw [← integral_add_adjacent_intervals (hi a b) (hi b v), h0, add_zero]

lemma cont_prim : Continuous fun v ↦ ∫ s in a..v, ψ s :=
  continuous_primitive (fun b c ↦ integrable_of_bdd D.meas D.bdd b c) a

lemma mul {f : ℝ → ℝ} (hf : Continuous f) {T : ℝ} (hT : ∀ s, |f s| ≤ T) :
    Dens a b (fun s ↦ ψ s * f s) (S * T) := ⟨D.le, D.meas.mul hf.measurable, fun s ↦ by
    rw [abs_mul]
    exact mul_le_mul (D.bdd s) (hT s) (abs_nonneg _) ((abs_nonneg _).trans (D.bdd s)),
    fun s hs ↦ by rw [D.zero s hs, zero_mul]⟩

variable {r : ℝ} (O : Ord z Z L r)
include O

lemma ok : OK ψ z S Z L := ⟨D.meas, D.bdd, O.bdd, O.lip⟩

/-- The densities of the vector are of the same type. -/
lemma dens (j : Fin 2) :
    Dens a b (Ruled.dens a ψ z j) (S * (2 * (S * (b - a) + S * Z * (b - a)))) := by
  have hS : 0 ≤ S := (abs_nonneg _).trans (D.bdd 0)
  have hZ : 0 ≤ Z := (abs_nonneg _).trans (O.bdd 0)
  have hab := D.le
  have D1 := D.mul O.cont O.bdd
  have n1 : 0 ≤ S * (b - a) := mul_nonneg hS (by linarith)
  have n2 : 0 ≤ S * Z * (b - a) := mul_nonneg (by positivity) (by linarith)
  have e : ∃ f : ℝ → ℝ, Continuous f ∧ (∀ s, |f s| ≤ 2 * (S * (b - a) + S * Z * (b - a))) ∧
      Ruled.dens a ψ z j = fun s ↦ ψ s * f s := by
    by_cases hj : j = 0
    · refine ⟨fun s ↦ 2 * g₀ a ψ s, D.cont_prim.const_mul 2, fun s ↦ ?_, funext fun s ↦ ?_⟩
      · rw [abs_mul, abs_two]
        have := D.prim_le s
        rw [g₀]
        linarith
      · rw [Ruled.dens, ite_eq_left hj]
        ring
    · refine ⟨fun s ↦ 2 * g₁ a ψ z s, D1.cont_prim.neg.const_mul 2, fun s ↦ ?_, funext fun s ↦ ?_⟩
      · rw [abs_mul, abs_two]
        have := D1.prim_le s
        rw [g₁, abs_neg]
        linarith
      · rw [Ruled.dens, ite_eq_right hj]
        ring
  obtain ⟨f, h1, h2, h3⟩ := e
  rw [h3]
  exact D.mul h1 h2

/-- To the left of the strip the scalar is zero. -/
lemma F_left {q : ℝ²} (h : par z q ≤ a) : F a ψ z q = 0 := by
  have D1 := D.mul O.cont O.bdd
  have h1 : ∫ s in a..par z q, ψ s * s = 0 := by
    refine integral_zero_ae ?_
    filter_upwards [Measure.ae_ne volume a] with s hs hm
    rw [uIoc_of_ge h] at hm
    rw [D.zero s fun h' ↦ hs (le_antisymm hm.2 h'.1), zero_mul]
  rw [F, (D.ok O).R_eq, g₀, g₁, c₀, D.prim_left h, D1.prim_left h, h1]
  ring

/-- To the right of the strip the scalar is affine. -/
lemma F_right {q : ℝ²} (h : b ≤ par z q) :
    F a ψ z q = g₀ a ψ b * q 0 + g₁ a ψ z b * q 1 + c₀ a ψ b := by
  have D1 := D.mul O.cont O.bdd
  have hi := (D.ok O).int_mul continuous_id
  have h1 : ∫ s in a..par z q, ψ s * s = ∫ s in a..b, ψ s * s := by
    have h0 : ∫ s in b..par z q, ψ s * s = 0 := by
      refine integral_zero_ae (.of_forall fun s hm ↦ ?_)
      rw [uIoc_of_le h] at hm
      rw [D.zero s fun h' ↦ absurd h'.2 (not_le.2 hm.1), zero_mul]
    have := integral_add_adjacent_intervals (hi a b) (hi b (par z q))
    simp only [id] at this
    rw [← this, h0, add_zero]
  rw [F, (D.ok O).R_eq, g₀, g₁, c₀, D.prim_right h, D1.prim_right h, h1, g₀, g₁, c₀]

/-- **The gradient of the scalar.** -/
theorem hasFDerivAt_F {q : ℝ²} (hq : |q 1| < r) :
    HasFDerivAt (F a ψ z) (g₀ a ψ (par z q) • co 0 + g₁ a ψ z (par z q) • co 1) q := by
  have h1 : ∀ᶠ y : ℝ² in 𝓝 q, |y 1| < r :=
    ((co 1).continuous.abs.continuousAt (x := q)).eventually (gt_mem_nhds hq)
  refine (D.ok O).hasFDerivAt (K := 2 * (1 + Z)) O.r_pos ?_ (h1.mono fun y hy ↦ hy.le) ?_
  · exact h1.mono fun y hy ↦ O.par_spec hy.le
  · exact h1.mono fun y hy ↦ O.par_lip hq.le (O.par_spec hq.le) (O.par_spec hy.le)

/-- **The pair is exact**, [CM], Lemma 6.2. -/
theorem exact {q : ℝ²} (hq : |q 1| < r) (d : ℝ²) : qs (F a ψ z) (W a ψ z) q d = 0 := by
  have h0 := (D.dens O 0).hasFDerivAt_F O hq
  have h1 := (D.dens O 1).hasFDerivAt_F O hq
  have h := D.hasFDerivAt_F O hq
  rw [qs, W, W, h0.fderiv, h1.fderiv, h.fderiv]
  obtain ⟨v, hv⟩ : ∃ v, v = par z q := ⟨_, rfl⟩
  rw [← hv]
  have i0 := fun b c ↦ integrable_of_bdd D.meas D.bdd b c
  have D1 := D.mul O.cont O.bdd
  have i1 := fun b c ↦ integrable_of_bdd D1.meas D1.bdd b c
  obtain ⟨u, hu⟩ : ∃ u : ℝ → ℝ, u = fun s ↦ ψ s * d 0 - ψ s * z s * d 1 := ⟨_, rfl⟩
  have iu : ∀ b c, IntervalIntegrable u volume b c := fun b c ↦ by
    rw [hu]
    exact ((i0 b c).mul_const _).sub ((i1 b c).mul_const _)
  have pu : ∀ s, ∫ t in a..s, u t = g₀ a ψ s * d 0 + g₁ a ψ z s * d 1 := fun s ↦ by
    rw [hu, intervalIntegral.integral_sub ((i0 _ _).mul_const _) ((i1 _ _).mul_const _),
      intervalIntegral.integral_mul_const, intervalIntegral.integral_mul_const, g₀, g₁]
    ring
  have key := integral_primitive_mul iu a v
  rw [pu v] at key
  have ok0 := D.dens O 0
  have ok1 := D.dens O 1
  have j0 := fun b c ↦ integrable_of_bdd ok0.meas ok0.bdd b c
  have j1 := fun b c ↦ integrable_of_bdd ok1.meas ok1.bdd b c
  have ok0' := ok0.mul O.cont O.bdd
  have ok1' := ok1.mul O.cont O.bdd
  have j0' := fun b c ↦ integrable_of_bdd ok0'.meas ok0'.bdd b c
  have j1' := fun b c ↦ integrable_of_bdd ok1'.meas ok1'.bdd b c
  have e : ∫ s in a..v, 2 * (∫ t in a..s, u t) * u s = ∫ s in a..v,
      ((Ruled.dens a ψ z 0 s * (d 0 * d 0) - Ruled.dens a ψ z 0 s * z s * (d 1 * d 0)) +
      (Ruled.dens a ψ z 1 s * (d 0 * d 1) - Ruled.dens a ψ z 1 s * z s * (d 1 * d 1))) := by
    refine integral_congr fun s _ ↦ ?_
    rw [pu, hu]
    simp only [Ruled.dens, ite_true, one_ne_zero, ite_false]
    ring
  rw [e, intervalIntegral.integral_add (((j0 _ _).mul_const _).sub ((j0' _ _).mul_const _))
      (((j1 _ _).mul_const _).sub ((j1' _ _).mul_const _)),
    intervalIntegral.integral_sub ((j0 _ _).mul_const _) ((j0' _ _).mul_const _),
    intervalIntegral.integral_sub ((j1 _ _).mul_const _) ((j1' _ _).mul_const _),
    intervalIntegral.integral_mul_const, intervalIntegral.integral_mul_const,
    intervalIntegral.integral_mul_const, intervalIntegral.integral_mul_const] at key
  simp only [add_apply, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, PiLp.proj_apply]
  rw [← key, g₀, g₁, g₀, g₁]
  ring

end Dens

end Ruled

end Confinement
