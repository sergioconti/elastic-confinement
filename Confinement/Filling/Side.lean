/-
Copyright (c) 2026 Sergio Conti, Francesco Maggi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sergio Conti, Francesco Maggi
-/
import Confinement.Filling.Germ
import Confinement.Filling.Local

/-!
# The pair along an exact side

[CM], proof of Lemma 5.1. The side is `[0,ℓ] × {0}`, the set is contained in `{q 1 > 0}`.
-/

open Set Metric Filter Topology
open scoped NNReal

namespace Confinement

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)

/-- A neighborhood of the side. -/
def sideN (M ℓ : ℝ) : Set ℝ² := {q | (-(1 / M) < q 0 ∧ q 0 < ℓ + 1 / M) ∧ |q 1| < 1 / M}

/-- **(H1)** An exact pair in a neighborhood of a piece of an exact side, with uniform bounds. On
the side the Hessian of `g` is `κ (t + m n)⊗(t + m n)`. -/
structure Side (M ℓ : ℝ) (g : ℝ² → ℝ) (V : ℝ² → ℝ²) (κ m : ℝ → ℝ) : Prop where
  smooth_g : ∀ q ∈ sideN M ℓ, ContDiffAt ℝ 2 g q
  smooth_V : ∀ q ∈ sideN M ℓ, ContDiffAt ℝ 2 V q
  exact : ∀ q ∈ sideN M ℓ, ∀ d, qs g (comps V) q d = 0
  grad_g : ∀ q ∈ sideN M ℓ, ‖fderiv ℝ g q‖ ≤ M
  grad_V : ∀ q ∈ sideN M ℓ, ‖fderiv ℝ V q‖ ≤ M
  hess_lip : ∀ q ∈ sideN M ℓ, ∀ q' ∈ sideN M ℓ,
    ‖fderiv ℝ (fderiv ℝ g) q - fderiv ℝ (fderiv ℝ g) q'‖ ≤ M * ‖q - q'‖
  hess_side : ∀ x ∈ Ioo (-(1 / M)) (ℓ + 1 / M), ∀ u v : ℝ²,
    fderiv ℝ (fderiv ℝ g) !₂[x, 0] u v = κ x * (u 0 + m x * u 1) * (v 0 + m x * v 1)
  smooth_κ : ∀ x ∈ Ioo (-(1 / M)) (ℓ + 1 / M), ContDiffAt ℝ 2 κ x
  smooth_m : ∀ x ∈ Ioo (-(1 / M)) (ℓ + 1 / M), ContDiffAt ℝ 2 m x
  bd_κ : ∀ x ∈ Ioo (-(1 / M)) (ℓ + 1 / M), |κ x| ≤ M ∧ |deriv κ x| ≤ M ∧ |deriv (deriv κ) x| ≤ M
  bd_m : ∀ x ∈ Ioo (-(1 / M)) (ℓ + 1 / M), |m x| ≤ M ∧ |deriv m x| ≤ M ∧ |deriv (deriv m) x| ≤ M
  κ_ge : ∀ x ∈ Ioo (-(1 / M)) (ℓ + 1 / M), 1 ≤ M * |κ x|

/-- The functions `L` and `W` of [CM], proof of Lemma 5.1. -/
noncomputable def ordL (κ : ℝ → ℝ) (q : ℝ²) : ℝ := 1 / 2 * κ (q 0) * q 1 ^ 2

noncomputable def ordW (κ m : ℝ → ℝ) (j : Fin 2) (q : ℝ²) : ℝ :=
  if j = 0 then -(2 / 3) * (κ (q 0) ^ 2 * m (q 0)) * q 1 ^ 3
  else 1 / 3 * (κ (q 0) ^ 2 * (2 - m (q 0) ^ 2)) * q 1 ^ 3

/-- The pair next to the side. -/
noncomputable def ordG (g : ℝ² → ℝ) (κ : ℝ → ℝ) (q : ℝ²) : ℝ := g q + ordL κ q

noncomputable def ordV (g : ℝ² → ℝ) (V : ℝ² → ℝ²) (κ m : ℝ → ℝ) (q : ℝ²) : ℝ² :=
  WithLp.toLp 2 fun j ↦ V q j + 2 * ordL κ q * fderiv ℝ g q (e j) + ordW κ m j q

/-! ### Elementary functions -/

lemma norm_co_le (j : Fin 2) : ‖co j‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun d ↦ by
    simpa using PiLp.norm_apply_le d j

lemma jet_co (j : Fin 2) (y : ℝ²) : Jet 1 0 (fun q : ℝ² ↦ q j) y := by
  have h : fderiv ℝ (fun q : ℝ² ↦ q j) = fun _ ↦ co j := funext fun z ↦ (hasFDerivAt_co j z).fderiv
  refine ⟨.of_forall fun z ↦ (hasFDerivAt_co j z).differentiableAt, ?_, ?_⟩
  · rw [h]
    exact norm_co_le j
  · rw [h]
    exact lp_const _

lemma jet_const (a : ℝ) (y : ℝ²) : Jet 0 0 (fun _ ↦ a) y := by
  have h : fderiv ℝ (fun _ : ℝ² ↦ a) = fun _ ↦ 0 := funext fun z ↦ (hasFDerivAt_const a z).fderiv
  refine ⟨.of_forall fun z ↦ differentiableAt_const _, ?_, ?_⟩
  · rw [h, norm_zero]
  · rw [h]
    exact lp_const _

section

variable {M ℓ : ℝ} {g : ℝ² → ℝ} {V : ℝ² → ℝ²} {κ m : ℝ → ℝ} {q : ℝ²}

lemma axis_mem (hM : 1 ≤ M) (hq : q ∈ sideN M ℓ) : !₂[q 0, 0] ∈ sideN M ℓ := by
  have : 0 < 1 / M := by positivity
  exact ⟨by simpa using hq.1, by simpa using this⟩

lemma norm_sub_axis (q : ℝ²) : ‖q - !₂[q 0, 0]‖ = |q 1| := by
  have h : ‖q - !₂[q 0, 0]‖ ^ 2 = |q 1| ^ 2 := by rw [normSq]; simp
  exact (sq_eq_sq₀ (norm_nonneg _) (abs_nonneg _)).1 h

lemma Side.hess_near (S : Side M ℓ g V κ m) (hM : 1 ≤ M) (hq : q ∈ sideN M ℓ) (u v : ℝ²) :
    |fderiv ℝ (fderiv ℝ g) q u v - κ (q 0) * (u 0 + m (q 0) * u 1) * (v 0 + m (q 0) * v 1)| ≤
      M * |q 1| * (‖u‖ * ‖v‖) := by
  rw [← S.hess_side _ hq.1 u v, ← norm_sub_axis q]
  have h1 := S.hess_lip q hq _ (axis_mem hM hq)
  have h2 := ContinuousLinearMap.le_opNorm₂ (fderiv ℝ (fderiv ℝ g) q -
    fderiv ℝ (fderiv ℝ g) !₂[q 0, 0]) u v
  rw [sub_apply, sub_apply, Real.norm_eq_abs, mul_assoc] at h2
  exact h2.trans (by gcongr)

lemma Side.hess_le (S : Side M ℓ g V κ m) (hM : 1 ≤ M) (hq : q ∈ sideN M ℓ) :
    ‖fderiv ℝ (fderiv ℝ g) q‖ ≤ 5 * M ^ 3 := by
  refine ContinuousLinearMap.opNorm_le_bound₂ _ (by positivity) fun u v ↦ ?_
  have h1 := S.hess_near hM hq u v
  have hk := (S.bd_κ _ hq.1).1
  have hm := (S.bd_m _ hq.1).1
  have h2 : ∀ w : ℝ², |w 0 + m (q 0) * w 1| ≤ 2 * M * ‖w‖ := fun w ↦ by
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul]
    have := mul_le_mul hm (abs_coord_le w 1) (abs_nonneg _) (by linarith)
    nlinarith [abs_coord_le w 0, norm_nonneg w]
  have h3 : |κ (q 0) * (u 0 + m (q 0) * u 1) * (v 0 + m (q 0) * v 1)| ≤
      M * (2 * M * ‖u‖) * (2 * M * ‖v‖) := by
    rw [abs_mul, abs_mul]
    gcongr
    exacts [h2 u, h2 v]
  have h4 : M * |q 1| ≤ 1 := by
    have := hq.2.le
    rwa [le_div_iff₀ (by positivity), mul_comm] at this
  have h5 := abs_sub_abs_le_abs_sub (fderiv ℝ (fderiv ℝ g) q u v)
    (κ (q 0) * (u 0 + m (q 0) * u 1) * (v 0 + m (q 0) * v 1))
  have h6 : 0 ≤ ‖u‖ * ‖v‖ := by positivity
  have h7 : 1 ≤ M ^ 3 := one_le_pow₀ hM
  rw [Real.norm_eq_abs]
  nlinarith [mul_le_mul_of_nonneg_right h4 h6, mul_le_mul_of_nonneg_right h7 h6]

lemma Side.hasFDerivAt_grad (S : Side M ℓ g V κ m) (hq : q ∈ sideN M ℓ) (j : Fin 2) :
    HasFDerivAt (fun y ↦ fderiv ℝ g y (e j)) ((fderiv ℝ (fderiv ℝ g) q).flip (e j)) q := by
  have h1 : HasFDerivAt (fderiv ℝ g) (fderiv ℝ (fderiv ℝ g) q) q :=
    (((S.smooth_g q hq).fderiv_right (m := 1) (by norm_num)).differentiableAt
      (by simp)).hasFDerivAt
  have h2 := h1.clm_apply (hasFDerivAt_const (e j : ℝ²) q)
  convert h2 using 1
  ext d
  simp

lemma ord_alg {a a' b b' y d₀ d₁ r : ℝ} (hM : 1 ≤ M) (k0 : |a| ≤ M) (k1 : |a'| ≤ M) (m0 : |b| ≤ M)
    (m1 : |b'| ≤ M) (hy : |y| ≤ 1) (hd0 : |d₀| ≤ r) (hd1 : |d₁| ≤ r) :
    |-(2 / 3) * (2 * a * a' * b + a ^ 2 * b') * d₀ ^ 2 +
      (1 / 3 * (2 * a * a' * (2 - b ^ 2) - 2 * a ^ 2 * b * b') - a * a') * d₀ * d₁ -
      1 / 4 * a' ^ 2 * y * d₀ ^ 2| ≤ 5 * M ^ 4 * (r * r) := by
  have hM0 : 0 ≤ M := by linarith
  have p2 : ∀ {x z X Z : ℝ}, |x| ≤ X → |z| ≤ Z → |x * z| ≤ X * Z := fun hx hz ↦ by
    rw [abs_mul]
    exact mul_le_mul hx hz (abs_nonneg _) ((abs_nonneg _).trans hx)
  have s1 : |a * a'| ≤ M * M := p2 k0 k1
  have s2 : |a * a| ≤ M * M := p2 k0 k0
  have s3 : |a * a' * b| ≤ M * M * M := p2 s1 m0
  have s4 : |a * a * b'| ≤ M * M * M := p2 s2 m1
  have s5 : |a * a' * b * b| ≤ M * M * M * M := p2 s3 m0
  have s6 : |a * a * b' * b| ≤ M * M * M * M := p2 s4 m0
  have s8 : |a' * a' * y| ≤ M * M * 1 := p2 (p2 k1 k1) hy
  have d00 : |d₀ * d₀| ≤ r * r := p2 hd0 hd0
  have d01 : |d₀ * d₁| ≤ r * r := p2 hd0 hd1
  have u1 := p2 s3 d00
  have u2 := p2 s4 d00
  have u3 := p2 s1 d01
  have u4 := p2 s5 d01
  have u5 := p2 s6 d01
  have u6 := p2 s8 d00
  have hrr : 0 ≤ r * r := mul_self_nonneg r
  have h2 : 1 ≤ M ^ 2 := one_le_pow₀ hM
  have h4 : M * M * M * M = M ^ 4 := by ring
  have q1 : M * M ≤ M ^ 4 := by nlinarith [mul_nonneg hM0 hM0]
  have q2 : M * M * M ≤ M ^ 4 := by nlinarith [mul_nonneg (mul_nonneg hM0 hM0) hM0]
  have q1' := mul_le_mul_of_nonneg_right q1 hrr
  have q2' := mul_le_mul_of_nonneg_right q2 hrr
  have e : -(2 / 3) * (2 * a * a' * b + a ^ 2 * b') * d₀ ^ 2 +
      (1 / 3 * (2 * a * a' * (2 - b ^ 2) - 2 * a ^ 2 * b * b') - a * a') * d₀ * d₁ -
      1 / 4 * a' ^ 2 * y * d₀ ^ 2 =
      -(4 / 3) * (a * a' * b * (d₀ * d₀)) - 2 / 3 * (a * a * b' * (d₀ * d₀)) +
      1 / 3 * (a * a' * (d₀ * d₁)) - 2 / 3 * (a * a' * b * b * (d₀ * d₁)) -
      2 / 3 * (a * a * b' * b * (d₀ * d₁)) - 1 / 4 * (a' * a' * y * (d₀ * d₀)) := by ring
  rw [h4] at u4 u5
  rw [e]
  rw [abs_le] at u1 u2 u3 u4 u5 u6 ⊢
  constructor <;> linarith

/-- The change of the defect along a side, with the exact remainder. -/
lemma Side.qs_ord_eq (S : Side M ℓ g V κ m) (hq : q ∈ sideN M ℓ) (d : ℝ²) :
    qs (ordG g κ) (comps (ordV g V κ m)) q d - κ (q 0) ^ 2 * q 1 ^ 2 * ‖d‖ ^ 2 =
      κ (q 0) * q 1 ^ 2 * (fderiv ℝ (fderiv ℝ g) q d d -
        κ (q 0) * (d 0 + m (q 0) * d 1) ^ 2) + q 1 ^ 3 *
        (-(2 / 3) * (2 * κ (q 0) * deriv κ (q 0) * m (q 0) + κ (q 0) ^ 2 * deriv m (q 0)) *
          d 0 ^ 2 + (1 / 3 * (2 * κ (q 0) * deriv κ (q 0) * (2 - m (q 0) ^ 2) -
          2 * κ (q 0) ^ 2 * m (q 0) * deriv m (q 0)) - κ (q 0) * deriv κ (q 0)) * d 0 * d 1 -
          1 / 4 * deriv κ (q 0) ^ 2 * q 1 * d 0 ^ 2) := by
  have hκ := ((S.smooth_κ _ hq.1).differentiableAt (by simp)).hasDerivAt
  have hm := ((S.smooth_m _ hq.1).differentiableAt (by simp)).hasDerivAt
  have c0 := hasFDerivAt_co 0 q
  have c1 := hasFDerivAt_co 1 q
  have k := hκ.comp_hasFDerivAt q c0
  have n := hm.comp_hasFDerivAt q c0
  have hL : DifferentiableAt ℝ (ordL κ) q :=
    ((k.const_mul (1 / 2)).mul (c1.pow 2)).differentiableAt
  have hW : ∀ j, DifferentiableAt ℝ (ordW κ m j) q := fun j ↦ by
    fin_cases j
    · exact ((((k.pow 2).mul n).const_mul (-(2 / 3))).mul (c1.pow 3)).differentiableAt
    · exact ((((k.pow 2).mul ((n.pow 2).const_sub 2)).const_mul (1 / 3)).mul
        (c1.pow 3)).differentiableAt
  have hVj : ∀ j, DifferentiableAt ℝ (comps V j) q := fun j ↦
    (EuclideanSpace.proj j : ℝ² →L[ℝ] ℝ).differentiableAt.comp q
      ((S.smooth_V q hq).differentiableAt (by simp))
  have e1 :=
    qs_LW ((S.smooth_g q hq).differentiableAt (by simp)) (S.hasFDerivAt_grad hq) hVj hL hW d
  have e2 := defect_ord hκ hm (fderiv ℝ (fderiv ℝ g) q d d) d
  have e3 : fderiv ℝ (fderiv ℝ g) q d d =
      (fderiv ℝ (fderiv ℝ g) q).flip (e 0) d * d 0 +
        (fderiv ℝ (fderiv ℝ g) q).flip (e 1) d * d 1 := clm_co (fderiv ℝ (fderiv ℝ g) q d) d
  rw [S.exact q hq d] at e1
  rw [e3] at e2 ⊢
  have e5 : qs (ordG g κ) (comps (ordV g V κ m)) q d = _ := e1
  rw [e5]
  have e6 : fderiv ℝ (ordW κ m 0) q d * d 0 + fderiv ℝ (ordW κ m 1) q d * d 1 +
      2 * ordL κ q * ((fderiv ℝ (fderiv ℝ g) q).flip (e 0) d * d 0 +
        (fderiv ℝ (fderiv ℝ g) q).flip (e 1) d * d 1) - fderiv ℝ (ordL κ) q d ^ 2 = _ := e2
  linarith

/-- The change of the defect along a side. -/
lemma Side.qs_ord (S : Side M ℓ g V κ m) (hM : 1 ≤ M) (hq : q ∈ sideN M ℓ) (h0 : 0 < q 1)
    (d : ℝ²) : |qs (ordG g κ) (comps (ordV g V κ m)) q d - κ (q 0) ^ 2 * q 1 ^ 2 * ‖d‖ ^ 2| ≤
      8 * M ^ 4 * q 1 ^ 3 * ‖d‖ ^ 2 := by
  obtain ⟨k0, k1, -⟩ := S.bd_κ _ hq.1
  obtain ⟨m0, m1, -⟩ := S.bd_m _ hq.1
  rw [S.qs_ord_eq hq d]
  have hB := S.hess_near hM hq d d
  rw [abs_of_pos h0] at hB
  have hM0 : 0 ≤ M := by linarith
  have hy1 : q 1 ≤ 1 := by
    have h1 := hq.2
    rw [abs_of_pos h0] at h1
    exact h1.le.trans (by rw [div_le_one (by linarith)]; exact hM)
  have t2 := ord_alg hM k0 k1 m0 m1 (by rwa [abs_of_pos h0]) (abs_coord_le d 0) (abs_coord_le d 1)
  have t1 : |κ (q 0) * q 1 ^ 2 * (fderiv ℝ (fderiv ℝ g) q d d -
      κ (q 0) * (d 0 + m (q 0) * d 1) ^ 2)| ≤ M * q 1 ^ 2 * (M * q 1 * (‖d‖ * ‖d‖)) := by
    rw [abs_mul, abs_mul, abs_of_nonneg (sq_nonneg (q 1)), pow_two (d 0 + _), ← mul_assoc (κ _)]
    gcongr
  have hy3 : 0 < q 1 ^ 3 := by positivity
  have t3 := mul_le_mul_of_nonneg_left t2 hy3.le
  rw [← abs_of_pos hy3, ← abs_mul, abs_of_pos hy3] at t3
  refine (abs_add_le _ _).trans ((add_le_add t1 t3).trans ?_)
  · calc _ = (M * M + 5 * M ^ 4) * (q 1 ^ 3 * ‖d‖ ^ 2) := by ring
      _ ≤ 8 * M ^ 4 * (q 1 ^ 3 * ‖d‖ ^ 2) := by
          gcongr
          have h2 : 1 ≤ M ^ 2 := one_le_pow₀ hM
          nlinarith
      _ = _ := by ring

lemma Side.jet_g (S : Side M ℓ g V κ m) (hM : 1 ≤ M) (hq : q ∈ sideN M ℓ) :
    Jet M (5 * M ^ 3 + 1) g q :=
  jet_of_contDiffAt (S.smooth_g q hq) (S.grad_g q hq) (S.hess_le hM hq) one_pos

lemma Side.jet_L (S : Side M ℓ g V κ m) (hM : 1 ≤ M) (hq : q ∈ sideN M ℓ) (h0 : 0 < q 1) :
    Jet (3 * M * q 1) (12 * M) (ordL κ) q ∧ |ordL κ q| ≤ M * q 1 ^ 2 := by
  obtain ⟨k0, k1, k2⟩ := S.bd_κ _ hq.1
  have hy1 : q 1 ≤ 1 := by
    have h1 := hq.2
    rw [abs_of_pos h0] at h1
    exact h1.le.trans (by rw [div_le_one (by linarith)]; exact hM)
  have j1 := (jet_co 0 q).comp le_rfl (S.smooth_κ _ hq.1) k1 k2 one_pos
  have j2 := (jet_const (1 / 2) q).mul j1 le_rfl (by positivity) (b := 1 / 2) (b' := M)
    (by norm_num) k0 one_pos
  have j3 := (jet_co 1 q).mul (jet_co 1 q) le_rfl le_rfl (b := q 1) (b' := q 1)
    (abs_of_pos h0).le (abs_of_pos h0).le one_pos
  have hk : |1 / 2 * κ (q 0)| ≤ M := by
    rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
    linarith [abs_nonneg (κ (q 0))]
  have hy : |q 1 * q 1| ≤ q 1 ^ 2 := by rw [abs_mul_self, pow_two]
  have hy2 : q 1 ^ 2 ≤ q 1 := by nlinarith
  have j4 := j2.mul j3 (by positivity) (by positivity) hk hy one_pos
  constructor
  · refine (j4.congr (.of_forall fun z ↦ ?_)).mono ?_ ?_
    · simp only [ordL]
      ring
    · nlinarith
    · nlinarith
  · rw [ordL, abs_mul, abs_of_nonneg (sq_nonneg (q 1))]
    gcongr

lemma lp_of_comps {V : ℝ² → ℝ²} {y : ℝ²} {K₀ K₁ : ℝ} (h0 : Lp K₀ (comps V 0) y)
    (h1 : Lp K₁ (comps V 1) y) : Lp (K₀ + K₁) V y := by
  filter_upwards [h0, h1] with z hz0 hz1
  refine (vec_norm_le _).trans ?_
  rw [add_mul]
  exact add_le_add hz0 hz1

lemma Lp.comp {V : ℝ² → ℝ²} {y : ℝ²} {K : ℝ} (h : Lp K V y) (j : Fin 2) : Lp K (comps V j) y :=
  Filter.Eventually.mono h fun z hz ↦ (abs_coord_le (V z - V y) j).trans hz

lemma exists_lp_W (hM : 1 ≤ M) : ∃ K, ∀ (ℓ : ℝ) (g : ℝ² → ℝ) (V : ℝ² → ℝ²) (κ m : ℝ → ℝ),
    Side M ℓ g V κ m → ∀ q ∈ sideN M ℓ, ∀ j, Lp K (ordW κ m j) q := by
  have key : ∀ j, ∃ K, ∀ (ℓ : ℝ) (g : ℝ² → ℝ) (V : ℝ² → ℝ²) (κ m : ℝ → ℝ),
      Side M ℓ g V κ m → ∀ q ∈ sideN M ℓ, Lp K (ordW κ m j) q := fun j ↦ by
    have hy1 : ∀ {ℓ}, ∀ q ∈ sideN M ℓ, |q 1| ≤ 1 := fun q hq ↦
      hq.2.le.trans (by rw [div_le_one (by linarith)]; exact hM)
    have a1 : ∀ {ℓ g V κ m}, Side M ℓ g V κ m → ∀ q ∈ sideN M ℓ, _ := fun S q hq ↦
      (jet_co 0 q).comp le_rfl (S.smooth_κ _ hq.1) (S.bd_κ _ hq.1).2.1 (S.bd_κ _ hq.1).2.2 one_pos
    have a2 : ∀ {ℓ g V κ m}, Side M ℓ g V κ m → ∀ q ∈ sideN M ℓ, _ := fun S q hq ↦
      (jet_co 0 q).comp le_rfl (S.smooth_m _ hq.1) (S.bd_m _ hq.1).2.1 (S.bd_m _ hq.1).2.2 one_pos
    have p2 : ∀ {x z X Z : ℝ}, |x| ≤ X → |z| ≤ Z → |x * z| ≤ X * Z := fun hx hz ↦ by
      rw [abs_mul]
      exact mul_le_mul hx hz (abs_nonneg _) ((abs_nonneg _).trans hx)
    have a3 : ∀ {ℓ}, ∀ q ∈ sideN M ℓ, _ := fun {ℓ} q hq ↦
      ((jet_co 1 q).mul (jet_co 1 q) le_rfl le_rfl (hy1 q hq) (hy1 q hq) one_pos).mul (jet_co 1 q)
        (by positivity) le_rfl (p2 (hy1 q hq) (hy1 q hq)) (hy1 q hq) one_pos
    fin_cases j
    · apply Exists.intro
      · intro ℓ g V κ m S q hq
        have k0 := (S.bd_κ _ hq.1).1
        have m0 := (S.bd_m _ hq.1).1
        have h1 := (((jet_const (-(2 / 3)) q).mul (((a1 S q hq).mul (a1 S q hq) (by positivity)
          (by positivity) k0 k0 one_pos).mul (a2 S q hq) (by positivity) (by positivity)
          (p2 k0 k0) m0 one_pos) le_rfl (by positivity) (b := 1) (by norm_num [abs_le])
          (p2 (p2 k0 k0) m0) one_pos).mul (a3 q hq) (by positivity) (by positivity)
          (p2 (X := 1) (by norm_num [abs_le]) (p2 (p2 k0 k0) m0))
          (p2 (p2 (hy1 q hq) (hy1 q hq)) (hy1 q hq)) one_pos).lp one_pos
        refine h1.congr (.of_forall fun z ↦ ?_)
        simp only [ordW, ite_true, Fin.zero_eta]
        ring
    · apply Exists.intro
      · intro ℓ g V κ m S q hq
        have k0 := (S.bd_κ _ hq.1).1
        have m0 := (S.bd_m _ hq.1).1
        have h2 := (jet_const 2 q).sub ((a2 S q hq).mul (a2 S q hq) (by positivity) (by positivity)
          m0 m0 one_pos)
        have m2 : |2 - m (q 0) * m (q 0)| ≤ 2 + M * M := by
          refine (abs_sub _ _).trans ?_
          rw [abs_two]
          gcongr
          exact p2 m0 m0
        have h1 := (((jet_const (1 / 3) q).mul (((a1 S q hq).mul (a1 S q hq) (by positivity)
          (by positivity) k0 k0 one_pos).mul h2 (by positivity) (by positivity)
          (p2 k0 k0) m2 one_pos) le_rfl (by positivity) (b := 1) (by norm_num [abs_le])
          (p2 (p2 k0 k0) m2) one_pos).mul (a3 q hq) (by positivity) (by positivity)
          (p2 (X := 1) (by norm_num [abs_le]) (p2 (p2 k0 k0) m2))
          (p2 (p2 (hy1 q hq) (hy1 q hq)) (hy1 q hq)) one_pos).lp one_pos
        refine h1.congr (.of_forall fun z ↦ ?_)
        simp only [ordW, Fin.mk_one, one_ne_zero, ite_false]
        ring
  obtain ⟨K₀, h0⟩ := key 0
  obtain ⟨K₁, h1⟩ := key 1
  refine ⟨max K₀ K₁, fun ℓ g V κ m S q hq j ↦ ?_⟩
  fin_cases j
  exacts [(h0 ℓ g V κ m S q hq).mono (le_max_left _ _),
    (h1 ℓ g V κ m S q hq).mono (le_max_right _ _)]

lemma Side.abs_W_le (S : Side M ℓ g V κ m) (hM : 1 ≤ M) (hq : q ∈ sideN M ℓ) (h0 : 0 < q 1)
    (j : Fin 2) : |ordW κ m j q| ≤ 2 * M ^ 4 * q 1 ^ 3 := by
  obtain ⟨k0, -⟩ := S.bd_κ _ hq.1
  obtain ⟨m0, -⟩ := S.bd_m _ hq.1
  have h2 : 1 ≤ M ^ 2 := one_le_pow₀ hM
  have k2 : κ (q 0) ^ 2 ≤ M ^ 2 := by rw [← sq_abs]; gcongr
  have m2 : m (q 0) ^ 2 ≤ M ^ 2 := by rw [← sq_abs]; gcongr
  have hy : 0 < q 1 ^ 3 := by positivity
  fin_cases j
  · simp only [ordW, ite_true, Fin.zero_eta]
    rw [abs_mul, abs_mul, abs_mul, abs_of_pos hy, abs_of_nonneg (sq_nonneg (κ _))]
    have : κ (q 0) ^ 2 * |m (q 0)| ≤ M ^ 2 * M := by gcongr
    have h3 : M ^ 2 * M ≤ M ^ 4 := by
      rw [← pow_succ]
      exact pow_le_pow_right₀ hM (by norm_num)
    have h5 := mul_le_mul_of_nonneg_right (this.trans h3) hy.le
    have h6 : 0 ≤ M ^ 4 * q 1 ^ 3 := by positivity
    rw [abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 2 / 3)]
    linarith
  · simp only [ordW, Fin.mk_one, one_ne_zero, ite_false]
    rw [abs_mul, abs_mul, abs_mul, abs_of_pos hy, abs_of_nonneg (sq_nonneg (κ _))]
    have h4 : |2 - m (q 0) ^ 2| ≤ 3 * M ^ 2 := by
      rw [abs_le]
      constructor <;> nlinarith [sq_nonneg (m (q 0))]
    have : κ (q 0) ^ 2 * |2 - m (q 0) ^ 2| ≤ M ^ 2 * (3 * M ^ 2) := by gcongr
    have h5 := mul_le_mul_of_nonneg_right this hy.le
    have h6 : 0 ≤ M ^ 4 * q 1 ^ 3 := by positivity
    rw [abs_of_pos (by norm_num : (0 : ℝ) < 1 / 3)]
    linarith

/-- **The pair along a piece of an exact side.** -/
theorem exists_ord_germ (hM : 1 ≤ M) : ∃ σ K : ℝ, 0 < σ ∧ σ ≤ 1 ∧ 1 ≤ K ∧
    ∀ (ℓ : ℝ) (g : ℝ² → ℝ) (V : ℝ² → ℝ²) (κ m : ℝ → ℝ), Side M ℓ g V κ m → ∀ q ∈ sideN M ℓ,
      0 < q 1 → q 1 ≤ σ →
      Germ (1 / (2 * M ^ 2)) (2 * M ^ 2) K K (q 1) (ordG g κ) (ordV g V κ m) q ∧
      DifferentiableAt ℝ (ordV g V κ m) q := by
  obtain ⟨Kw, hKw⟩ := exists_lp_W hM
  have hM0 : 0 < M := by linarith
  have h2 : 1 ≤ M ^ 2 := one_le_pow₀ hM
  -- the Lipschitz constant of `V`
  have hLV : ∃ Kv, ∀ (ℓ : ℝ) (g : ℝ² → ℝ) (V : ℝ² → ℝ²) (κ m : ℝ → ℝ), Side M ℓ g V κ m →
      ∀ q ∈ sideN M ℓ, 0 < q 1 → Lp Kv (ordV g V κ m) q := by
    refine ⟨((M + 1) + (2 * M * (5 * M ^ 3 + 1) + (2 * (3 * M) + 1) * M + 1) + Kw) +
      ((M + 1) + (2 * M * (5 * M ^ 3 + 1) + (2 * (3 * M) + 1) * M + 1) + Kw),
      fun ℓ g V κ m S q hq h0 ↦ ?_⟩
    obtain ⟨jL, aL⟩ := S.jet_L hM hq h0
    have hy1 : q 1 ≤ 1 := by
      have h1 := hq.2
      rw [abs_of_pos h0] at h1
      exact h1.le.trans (by rw [div_le_one (by linarith)]; exact hM)
    have key : ∀ j, Lp ((M + 1) + (2 * M * (5 * M ^ 3 + 1) + (2 * (3 * M) + 1) * M + 1) + Kw)
        (comps (ordV g V κ m) j) q := fun j ↦ by
      have l1 : Lp (M + 1) (comps V j) q := (lp_of_hasFDerivAt
        ((S.smooth_V q hq).differentiableAt (by simp)).hasFDerivAt one_pos (S.grad_V q hq)).comp j
      have l2 : Lp (5 * M ^ 3 + 1) (fun y ↦ fderiv ℝ g y (e j)) q := by
        refine lp_of_hasFDerivAt (S.hasFDerivAt_grad hq j) one_pos ?_
        refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun d ↦ ?_
        have h3 := ContinuousLinearMap.le_opNorm₂ (fderiv ℝ (fderiv ℝ g) q) d (e j)
        have h4 : ‖(e j : ℝ²)‖ = 1 := by simp [e]
        rw [h4, mul_one] at h3
        exact h3.trans (by gcongr; exact S.hess_le hM hq)
      have l3 : Lp (2 * (3 * M) + 1) (fun y ↦ 2 * ordL κ y) q := by
        have := ((jet_const 2 q).mul jL le_rfl (by positivity) (b := 2) (by norm_num) aL
          one_pos).lp one_pos
        exact this.mono (by nlinarith)
      have b1 : |fderiv ℝ g q (e j)| ≤ M := by
        have := (fderiv ℝ g q).le_of_opNorm_le (S.grad_g q hq) (e j)
        simpa [e] using this
      have b2 : |2 * ordL κ q| ≤ 2 * M := by
        rw [abs_mul, abs_two]
        have : M * q 1 ^ 2 ≤ M * 1 := by gcongr; nlinarith
        linarith
      exact (l1.add (l3.smul l2 (by positivity) (by positivity) b2 b1 one_pos)).add
        (hKw ℓ g V κ m S q hq j)
    exact lp_of_comps (key 0) (key 1)
  obtain ⟨Kv, hKv⟩ := hLV
  refine ⟨1 / (16 * M ^ 6), max (max (4 * M) (5 * M ^ 3 + 1 + 12 * M)) Kv, by positivity, ?_, ?_,
    fun ℓ g V κ m S q hq h0 hσ ↦ ?_⟩
  · rw [div_le_one (by positivity)]
    have : 1 ≤ M ^ 6 := one_le_pow₀ hM
    linarith
  · exact le_max_of_le_left (le_max_of_le_left (by linarith))
  obtain ⟨jL, aL⟩ := S.jet_L hM hq h0
  have hy1 : q 1 ≤ 1 := by
    have h1 := hq.2
    rw [abs_of_pos h0] at h1
    exact h1.le.trans (by rw [div_le_one (by linarith)]; exact hM)
  refine ⟨⟨((S.jet_g hM hq).add jL).mono ?_ ?_, (hKv ℓ g V κ m S q hq h0).mono (le_max_right _ _),
    fun _ d ↦ ?_⟩, ?_⟩
  · refine le_trans ?_ (le_max_of_le_left (le_max_left _ _))
    nlinarith
  · exact le_max_of_le_left (le_max_right _ _)
  · have h3 := abs_le.1 (S.qs_ord hM hq h0 d)
    have k0 := (S.bd_κ _ hq.1).1
    have k1 := S.κ_ge _ hq.1
    have hk : κ (q 0) ^ 2 ≤ M ^ 2 := by rw [← sq_abs]; gcongr
    have hk' : 1 / M ^ 2 ≤ κ (q 0) ^ 2 := by
      rw [div_le_iff₀ (by positivity), ← sq_abs, ← mul_pow, mul_comm]
      exact one_le_pow₀ k1
    have h4 : 8 * M ^ 4 * q 1 ^ 3 ≤ 1 / (2 * M ^ 2) * q 1 ^ 2 := by
      rw [le_div_iff₀ (by positivity)] at hσ
      rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
      calc _ = q 1 * (16 * M ^ 6) * q 1 ^ 2 := by ring
        _ ≤ _ := by gcongr
    have hd : 0 ≤ ‖d‖ ^ 2 := sq_nonneg _
    have h4' := mul_le_mul_of_nonneg_right h4 hd
    have h5 : 1 / (2 * M ^ 2) ≤ M ^ 2 := by
      rw [div_le_iff₀ (by positivity)]
      nlinarith
    have hyd : 0 ≤ q 1 ^ 2 * ‖d‖ ^ 2 := by positivity
    have h6 := mul_le_mul_of_nonneg_right hk hyd
    have h7 := mul_le_mul_of_nonneg_right hk' hyd
    have h8 := mul_le_mul_of_nonneg_right h5 hyd
    have h9 : 1 / M ^ 2 = 2 * (1 / (2 * M ^ 2)) := by field_simp
    rw [h9] at h7
    constructor <;> nlinarith
  · have c0 := hasFDerivAt_co 0 q
    have hκ := ((S.smooth_κ _ hq.1).differentiableAt (by simp)).hasDerivAt.comp_hasFDerivAt q c0
    have hm := ((S.smooth_m _ hq.1).differentiableAt (by simp)).hasDerivAt.comp_hasFDerivAt q c0
    have c1 := hasFDerivAt_co 1 q
    have hW : ∀ j, DifferentiableAt ℝ (ordW κ m j) q := fun j ↦ by
      fin_cases j
      · exact ((((hκ.pow 2).mul hm).const_mul (-(2 / 3))).mul (c1.pow 3)).differentiableAt
      · exact ((((hκ.pow 2).mul ((hm.pow 2).const_sub 2)).const_mul (1 / 3)).mul
          (c1.pow 3)).differentiableAt
    refine differentiableAt_euclidean.2 fun j ↦ ?_
    have hVj : DifferentiableAt ℝ (fun z ↦ V z j) q :=
      (EuclideanSpace.proj j : ℝ² →L[ℝ] ℝ).differentiableAt.comp q
        ((S.smooth_V q hq).differentiableAt (by simp))
    exact (hVj.add ((jL.diff.const_mul 2).mul (S.hasFDerivAt_grad hq j).differentiableAt)).add
      (hW j)

end

end Confinement
