/-
Copyright (c) 2026 Sergio Conti, Francesco Maggi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sergio Conti, Francesco Maggi
-/
import Confinement.Strips.BoxPair

/-!
# The old crease in the coordinates of a box

[CM], Section 6.1. Where the profile is quadratic, the rounded crease has, in the sheared
coordinates of a box, an explicit form. It depends on the width `ω`, on the rescaled distance `r`
between the width and its affine interpolation, on the coordinate `t₀` of the center of the box, and
on the slope `β` of the crease at `t₀`. The functions `R`, `M`, `m` come from the terms of order
zero and one in the defect of the crease at `t₀`. The defect contains only the second derivatives of
`ω` and `r`, and `R₁`, `M₁`. If these functions are close to `1` and to `0` in `C²`, and affine for
`|X| ≥ 1/4`, then the pair satisfies the assumptions of `BoxPair.lean`. In the middle tooth `ω` and
`r` have different slopes at the two seams.
-/

open Set Filter Topology

namespace Confinement

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)

namespace Bx

/-- The data of the crease. -/
structure Cr where
  κ : ℝ
  t₀ : ℝ
  β : ℝ
  ω : ℝ → ℝ
  ω₁ : ℝ → ℝ
  ω₂ : ℝ → ℝ
  r : ℝ → ℝ
  r₁ : ℝ → ℝ
  r₂ : ℝ → ℝ
  R : ℝ → ℝ
  R₁ : ℝ → ℝ
  M : ℝ → ℝ
  M₁ : ℝ → ℝ
  m : ℝ → ℝ
  /-- the parameters at the seams: value and slope of `ω`, slope of `r`, and an infinitesimal rigid
  motion -/
  w : Bool → ℝ
  a : Bool → ℝ
  ρ : Bool → ℝ
  c₀ : Bool → ℝ
  c₁ : Bool → ℝ
  c₂ : Bool → ℝ
  hκ : 0 ≤ κ
  hκ1 : κ ≤ 1 / 4
  ht : |t₀| ≤ 1
  dω : ∀ x, HasDerivAt ω (ω₁ x) x
  dω₁ : ∀ x, HasDerivAt ω₁ (ω₂ x) x
  dr : ∀ x, HasDerivAt r (r₁ x) x
  dr₁ : ∀ x, HasDerivAt r₁ (r₂ x) x
  dR : ∀ x, HasDerivAt R (β ^ 2 * r₁ x ^ 2 + R₁ x) x
  dM : ∀ x, HasDerivAt M (M₁ x) x
  dm : ∀ x, HasDerivAt m (M x) x
  bω : ∀ x, |x| < 2 → |ω x - 1| ≤ κ ∧ |ω₁ x| ≤ κ ∧ |ω₂ x| ≤ κ
  br : ∀ x, |x| < 2 → |r x| ≤ κ ∧ |r₁ x| ≤ κ ∧ |r₂ x| ≤ κ
  bβ : ∀ x, |x| < 2 → |β * r x| ≤ κ ∧ |β * r₁ x| ≤ κ ∧ |β * r₂ x| ≤ κ
  bR : ∀ x, |x| < 2 → |R x| ≤ κ ∧ |R₁ x| ≤ κ ∧ |M x| ≤ κ ∧ |M₁ x| ≤ κ ∧ |m x| ≤ κ
  /-- the form at the seams -/
  ex : ∀ e x, 1 / 4 ≤ ps e * x → ω x = w e + a e * (1 - ps e * x) ∧ ω₁ x = -ps e * a e ∧ r x =
    ρ e * (1 - ps e * x) ∧ r₁ x = -ps e * ρ e ∧ R x = c₀ e - ps e * (β * ρ e) ^ 2 * (1 - ps e * x) ∧
    M x = c₂ e ∧ m x = -c₁ e - ps e * c₂ e * (1 - ps e * x)
  z₂ : ∀ x, 1 / 4 < |x| → ω₂ x = 0 ∧ r₂ x = 0 ∧ R₁ x = 0 ∧ M₁ x = 0

namespace Cr

variable (T : Cr)

/-- The distance to the line where the scalar has its minimum. -/
def S (q : ℝ²) : ℝ := q 1 - T.t₀ * T.r (q 0)

noncomputable def W (q : ℝ²) : ℝ := (T.ω (q 0))⁻¹

/-- The scalar and the vector. -/
noncomputable def g (s : ℝ) (q : ℝ²) : ℝ := T.β * T.r (q 0) + s * (T.S q ^ 2 * T.W q / 2)

noncomputable def v₀ (s : ℝ) (q : ℝ²) : ℝ :=
  s * T.β * (T.r₁ (q 0) * (T.S q ^ 2 * T.W q)) - T.t₀ * (T.r₁ (q 0) * (T.S q ^ 3 * T.W q ^ 2)) / 3 -
    T.ω₁ (q 0) * (T.S q ^ 4 * T.W q ^ 3) / 12 + T.R (q 0) + q 1 * T.M (q 0)

noncomputable def v₁ (q : ℝ²) : ℝ := T.S q ^ 3 * T.W q ^ 2 / 3 - T.m (q 0)

variable {T}

lemma ω_ge {x : ℝ} (hx : |x| < 2) : 3 / 4 ≤ T.ω x := by
  linarith [(abs_le.1 (T.bω x hx).1).1, T.hκ1]

lemma hasFDerivAt_S (q : ℝ²) : HasFDerivAt T.S (co 1 - (T.t₀ * T.r₁ (q 0)) • co 0) q := by
  refine ((hasFDerivAt_co 1 q).sub
    (((T.dr _).comp_hasFDerivAt q (hasFDerivAt_co 0 q)).const_mul T.t₀)).congr_fderiv ?_
  module

lemma hasFDerivAt_W {q : ℝ²} (hq : |q 0| < 2) :
    HasFDerivAt T.W (-(T.ω₁ (q 0) * T.W q ^ 2) • co 0) q := by
  have h : T.ω (q 0) ≠ 0 := by linarith [ω_ge (T := T) hq]
  refine ((hasDerivAt_inv h).comp_hasFDerivAt
    q ((T.dω _).comp_hasFDerivAt q (hasFDerivAt_co 0 q))).congr_fderiv ?_
  rw [smul_smul, W, inv_pow]
  congr 1
  ring

/-- **The defect of the crease.** -/
theorem defect {s : ℝ} (hs : s = 1 ∨ s = -1) {q : ℝ²} (hq : |q 0| < 2) (d : ℝ²) :
    qs (T.g s) (fun j ↦ if j = 0 then T.v₀ s else T.v₁) q d =
    (s * T.β * (T.r₂ (q 0) * (T.S q ^ 2 * T.W q)) - T.t₀ * (T.r₂ (q 0) * (T.S q ^ 3 * T.W q ^ 2)) /
    3 - T.ω₂ (q 0) * (T.S q ^ 4 * T.W q ^ 3) / 12 + T.R₁ (q 0) + q 1 * T.M₁ (q 0)) * d 0 ^ 2 := by
  have hs2 : s ^ 2 = 1 := by rcases hs with rfl | rfl <;> norm_num
  have hS := hasFDerivAt_S (T := T) q
  have hW := hasFDerivAt_W (T := T) hq
  have hx := hasFDerivAt_co 0 q
  have hr := (T.dr _).comp_hasFDerivAt q hx
  have hr₁ := (T.dr₁ _).comp_hasFDerivAt q hx
  have hω₁ := (T.dω₁ _).comp_hasFDerivAt q hx
  have hR := (T.dR _).comp_hasFDerivAt q hx
  have hM := (T.dM _).comp_hasFDerivAt q hx
  have hm := (T.dm _).comp_hasFDerivAt q hx
  have hy := hasFDerivAt_co 1 q
  have k : ∀ n m : ℕ, HasFDerivAt (fun q ↦ T.S q ^ n * T.W q ^ m) _ q :=
    fun n m ↦ (hS.pow n).mul (hW.pow m)
  have k2 := k 2 1
  simp only [pow_one] at k2
  have k3 := k 3 2
  have k4 := k 4 3
  have G : HasFDerivAt (T.g s) _ q :=
    (hr.const_mul T.β).add ((k2.mul_const (1 / 2)).const_mul s) |>.congr_of_eventuallyEq
      (.of_forall fun y ↦ by simp only [Cr.g, Pi.add_apply, Function.comp_apply]; ring)
  have V0 : HasFDerivAt (T.v₀ s) _ q :=
    (((((hr₁.mul k2).const_mul (s * T.β)).sub ((hr₁.mul k3).const_mul (T.t₀ / 3))).sub
      ((hω₁.mul k4).const_mul (1 / 12))).add hR).add (hy.mul hM) |>.congr_of_eventuallyEq
      (.of_forall fun y ↦ by
      simp only [Cr.v₀, Pi.add_apply, Pi.sub_apply, Pi.mul_apply, Function.comp_apply]; ring)
  have V1 : HasFDerivAt T.v₁ _ q := ((k3.mul_const (1 / 3)).sub hm).congr_of_eventuallyEq
    (.of_forall fun y ↦ by simp only [Cr.v₁, Pi.sub_apply, Function.comp_apply]; ring)
  rw [qs]
  simp only [ite_true, show (1 : Fin 2) ≠ 0 from by decide, ite_false]
  rw [G.fderiv, V0.fderiv, V1.fderiv]
  simp
  ring_nf
  rcases hs with rfl | rfl <;> ring

end Cr

/-! ### Uniform bounds in `C¹` and `C²` -/

/-- Bounds in `C¹`. -/
def B1 (K : ℝ) (F : ℝ² → ℝ) : Prop :=
  ∀ q ∈ U, DifferentiableAt ℝ F q ∧ |F q| ≤ K ∧ ‖fderiv ℝ F q‖ ≤ K

/-- Bounds in `C²`. -/
def B2 (K : ℝ) (F : ℝ² → ℝ) : Prop :=
  B1 K F ∧ ∀ q ∈ U, DifferentiableAt ℝ (fderiv ℝ F) q ∧ ‖fderiv ℝ (fderiv ℝ F) q‖ ≤ K

lemma B1.add {K L : ℝ} {F G : ℝ² → ℝ} (hF : B1 K F) (hG : B1 L G) : B1 (K + L) fun q ↦ F q + G q :=
  fun q hq ↦ by
  obtain ⟨a1, a2, a3⟩ := hF q hq
  obtain ⟨b1, b2, b3⟩ := hG q hq
  refine ⟨a1.add b1, (abs_add_le _ _).trans (add_le_add a2 b2), ?_⟩
  have e : fderiv ℝ (fun q ↦ F q + G q) q = fderiv ℝ F q + fderiv ℝ G q :=
    (a1.hasFDerivAt.add b1.hasFDerivAt).fderiv
  rw [e]
  exact (norm_add_le _ _).trans (add_le_add a3 b3)

lemma B2.add {K L : ℝ} {F G : ℝ² → ℝ} (hF : B2 K F)
    (hG : B2 L G) : B2 (K + L) fun q ↦ F q + G q := by
  refine ⟨hF.1.add hG.1, fun q hq ↦ ?_⟩
  obtain ⟨a1, a2⟩ := hF.2 q hq
  obtain ⟨b1, b2⟩ := hG.2 q hq
  have e : fderiv ℝ (fun q ↦ F q + G q) =ᶠ[𝓝 q] fun q ↦ fderiv ℝ F q + fderiv ℝ G q :=
    Filter.Eventually.mono (isOpen_U.mem_nhds hq) fun y hy ↦
      ((hF.1 y hy).1.hasFDerivAt.add (hG.1 y hy).1.hasFDerivAt).fderiv
  have h := (a1.hasFDerivAt.add b1.hasFDerivAt).congr_of_eventuallyEq e
  refine ⟨h.differentiableAt, ?_⟩
  rw [h.fderiv]
  exact (norm_add_le (fderiv ℝ (fderiv ℝ F) q) (fderiv ℝ (fderiv ℝ G) q)).trans (add_le_add a2 b2)

lemma B1.mul {K L : ℝ} {F G : ℝ² → ℝ} (hF : B1 K F) (hG : B1 L G) (hK : 0 ≤ K) (hL : 0 ≤ L) :
    B1 (4 * (K * L)) fun q ↦ F q * G q := fun q hq ↦ by
  obtain ⟨a1, a2, a3⟩ := hF q hq
  obtain ⟨b1, b2, b3⟩ := hG q hq
  have hKL := mul_nonneg hK hL
  refine ⟨a1.mul b1, ?_, ?_⟩
  · rw [abs_mul]
    linarith [mul_le_mul a2 b2 (abs_nonneg _) hK]
  · have e : fderiv ℝ (fun q ↦ F q * G q) q = F q • fderiv ℝ G q + G q • fderiv ℝ F q :=
      (a1.hasFDerivAt.mul b1.hasFDerivAt).fderiv
    rw [e]
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs]
    linarith [mul_le_mul a2 b3 (norm_nonneg _) hK, mul_le_mul b2 a3 (norm_nonneg _) hL]

lemma B2.mul {K L : ℝ} {F G : ℝ² → ℝ} (hF : B2 K F) (hG : B2 L G) (hK : 0 ≤ K) (hL : 0 ≤ L) :
    B2 (4 * (K * L)) fun q ↦ F q * G q := by
  refine ⟨hF.1.mul hG.1 hK hL, fun q hq ↦ ?_⟩
  obtain ⟨a1, a2, a3⟩ := hF.1 q hq
  obtain ⟨b1, b2, b3⟩ := hG.1 q hq
  obtain ⟨a4, a5⟩ := hF.2 q hq
  obtain ⟨b4, b5⟩ := hG.2 q hq
  have e : fderiv ℝ (fun q ↦ F q * G q) =ᶠ[𝓝 q] fun q ↦ F q • fderiv ℝ G q + G q • fderiv ℝ F q :=
    Filter.Eventually.mono (isOpen_U.mem_nhds hq) fun y hy ↦
      ((hF.1 y hy).1.hasFDerivAt.mul (hG.1 y hy).1.hasFDerivAt).fderiv
  have h := ((a1.hasFDerivAt.smul b4.hasFDerivAt).add
      (b1.hasFDerivAt.smul a4.hasFDerivAt)).congr_of_eventuallyEq e
  refine ⟨h.differentiableAt, ?_⟩
  rw [h.fderiv]
  have n1 : ‖F q • fderiv ℝ (fderiv ℝ G) q‖ ≤ K * L := by
    refine (ContinuousLinearMap.opNorm_smul_le _ _).trans ?_
    exact mul_le_mul a2 b5 (ContinuousLinearMap.opNorm_nonneg _) hK
  have n2 : ‖G q • fderiv ℝ (fderiv ℝ F) q‖ ≤ L * K := by
    refine (ContinuousLinearMap.opNorm_smul_le _ _).trans ?_
    exact mul_le_mul b2 a5 (ContinuousLinearMap.opNorm_nonneg _) hL
  have n3 : ‖(fderiv ℝ F q).smulRight (fderiv ℝ G q)‖ ≤ K * L := by
    rw [ContinuousLinearMap.norm_smulRight_apply]
    exact mul_le_mul a3 b3 (norm_nonneg _) hK
  have n4 : ‖(fderiv ℝ G q).smulRight (fderiv ℝ F q)‖ ≤ L * K := by
    rw [ContinuousLinearMap.norm_smulRight_apply]
    exact mul_le_mul b3 a3 (norm_nonneg _) hL
  refine (ContinuousLinearMap.opNorm_add_le _ _).trans ?_
  linarith [ContinuousLinearMap.opNorm_add_le (F q • fderiv ℝ (fderiv ℝ G) q)
    ((fderiv ℝ F q).smulRight (fderiv ℝ G q)), ContinuousLinearMap.opNorm_add_le (G q •
    fderiv ℝ (fderiv ℝ F) q) ((fderiv ℝ G q).smulRight (fderiv ℝ F q))]

/-- Families with bounds proportional to `w`. -/
def F1 (w : Cr → ℝ) (F : Cr → ℝ² → ℝ) : Prop := ∃ K, 0 ≤ K ∧ ∀ T, B1 (K * w T) (F T)
def F2 (w : Cr → ℝ) (F : Cr → ℝ² → ℝ) : Prop := ∃ K, 0 ≤ K ∧ ∀ T, B2 (K * w T) (F T)

/-- The two weights. -/
def one : Cr → ℝ := fun _ ↦ 1

variable {w : Cr → ℝ} {F G : Cr → ℝ² → ℝ}

lemma F2.F1 (h : F2 w F) : F1 w F := by
  obtain ⟨K, hK, h⟩ := h
  exact ⟨K, hK, fun T ↦ (h T).1⟩

lemma F1.add (hF : F1 w F) (hG : F1 w G) : F1 w fun T q ↦ F T q + G T q := by
  obtain ⟨K, hK, h⟩ := hF
  obtain ⟨L, hL, h'⟩ := hG
  exact ⟨K + L, by positivity, fun T ↦ by rw [add_mul]; exact (h T).add (h' T)⟩

lemma F2.add (hF : F2 w F) (hG : F2 w G) : F2 w fun T q ↦ F T q + G T q := by
  obtain ⟨K, hK, h⟩ := hF
  obtain ⟨L, hL, h'⟩ := hG
  exact ⟨K + L, by positivity, fun T ↦ by rw [add_mul]; exact (h T).add (h' T)⟩

lemma F1.mul (hw : ∀ T, 0 ≤ w T) (hF : F1 w F) (hG : F1 one G) : F1 w fun T q ↦ F T q * G T q := by
  obtain ⟨K, hK, h⟩ := hF
  obtain ⟨L, hL, h'⟩ := hG
  refine ⟨4 * (K * L), by positivity, fun T ↦ ?_⟩
  have h1 := (h T).mul (h' T) (mul_nonneg hK (hw T)) (by rw [one, mul_one]; exact hL)
  rwa [one, mul_one, show 4 * (K * w T * L) = 4 * (K * L) * w T by ring] at h1

lemma F2.mul (hw : ∀ T, 0 ≤ w T) (hF : F2 w F) (hG : F2 one G) : F2 w fun T q ↦ F T q * G T q := by
  obtain ⟨K, hK, h⟩ := hF
  obtain ⟨L, hL, h'⟩ := hG
  refine ⟨4 * (K * L), by positivity, fun T ↦ ?_⟩
  have h1 := (h T).mul (h' T) (mul_nonneg hK (hw T)) (by rw [one, mul_one]; exact hL)
  rwa [one, mul_one, show 4 * (K * w T * L) = 4 * (K * L) * w T by ring] at h1

lemma one_nn (T : Cr) : 0 ≤ one T := zero_le_one
lemma κ_nn (T : Cr) : 0 ≤ Cr.κ T := T.hκ

/-- Constants. -/
lemma F2.par {f : Cr → ℝ} {C : ℝ} (h : ∀ T, |f T| ≤ C) : F2 one fun T _ ↦ f T := by
  refine ⟨max C 0, le_max_right _ _, fun T ↦ ?_⟩
  have h0 : ∀ q : ℝ², fderiv ℝ (fun _ : ℝ² ↦ f T) q = 0 := fun q ↦ fderiv_const_apply _
  have h1 : fderiv ℝ (fun _ : ℝ² ↦ f T) = fun _ ↦ 0 := funext h0
  have hp : 0 ≤ max C 0 * one T := mul_nonneg (le_max_right _ _) zero_le_one
  refine ⟨fun q _ ↦ ⟨differentiableAt_const _, ?_, ?_⟩, fun q _ ↦ ?_⟩
  · rw [one, mul_one]
    exact (h T).trans (le_max_left _ _)
  · rw [h0, norm_zero]
    exact hp
  · rw [h1, fderiv_const_apply]
    exact ⟨differentiableAt_const _, (norm_zero (E := ℝ² →L[ℝ] ℝ² →L[ℝ] ℝ)).le.trans hp⟩

/-- The class does not depend on the constant factor. -/
lemma F2.smul (c : ℝ) (hw : ∀ T, 0 ≤ w T) (hF : F2 w F) : F2 w fun T q ↦ F T q * c :=
  hF.mul hw (F2.par (C := |c|) fun _ ↦ le_rfl)
lemma F1.smul (c : ℝ) (hw : ∀ T, 0 ≤ w T) (hF : F1 w F) : F1 w fun T q ↦ F T q * c :=
  hF.mul hw (F2.par (C := |c|) fun _ ↦ le_rfl).F1

lemma F2.pow (hF : F2 one F) (n : ℕ) : F2 one fun T q ↦ F T q ^ n := by
  induction n with
  | zero => simpa using F2.par (f := fun _ ↦ 1) (C := 1) (by simp)
  | succ n ih => simpa only [pow_succ] using ih.mul one_nn hF

/-- Functions of the first coordinate. -/
lemma F1.fun {f f₁ : Cr → ℝ → ℝ} {K : ℝ} (hK : 0 ≤ K) (h : ∀ T x, HasDerivAt (f T) (f₁ T x) x)
    (hb : ∀ T x, |x| < 2 → |f T x| ≤ K * w T ∧ |f₁ T x| ≤ K * w T) : F1 w fun T q ↦ f T (q 0) := by
  refine ⟨K, hK, fun T q hq ↦ ?_⟩
  have h1 := (h T (q 0)).comp_hasFDerivAt q (hasFDerivAt_co 0 q)
  obtain ⟨b1, b2⟩ := hb T (q 0) hq.1
  refine ⟨h1.differentiableAt, b1, ?_⟩
  have e : fderiv ℝ (fun q : ℝ² ↦ f T (q 0)) q = f₁ T (q 0) • co 0 := h1.fderiv
  rw [e, norm_smul, Real.norm_eq_abs]
  exact (mul_le_of_le_one_right (abs_nonneg _) (norm_co_le 0)).trans b2

lemma F2.fun {f f₁ f₂ : Cr → ℝ → ℝ} {K : ℝ} (hK : 0 ≤ K) (h : ∀ T x, HasDerivAt (f T) (f₁ T x) x)
    (h' : ∀ T x, HasDerivAt (f₁ T) (f₂ T x) x)
    (hb : ∀ T x, |x| < 2 → |f T x| ≤ K * w T ∧ |f₁ T x| ≤ K * w T ∧ |f₂ T x| ≤ K * w T) :
    F2 w fun T q ↦ f T (q 0) := by
  refine ⟨K, hK, fun T ↦ ⟨fun q hq ↦ ?_, fun q hq ↦ ?_⟩⟩
  · have h1 := (h T (q 0)).comp_hasFDerivAt q (hasFDerivAt_co 0 q)
    obtain ⟨b1, b2, -⟩ := hb T (q 0) hq.1
    refine ⟨h1.differentiableAt, b1, ?_⟩
    have e : fderiv ℝ (fun q : ℝ² ↦ f T (q 0)) q = f₁ T (q 0) • co 0 := h1.fderiv
    rw [e, norm_smul, Real.norm_eq_abs]
    exact (mul_le_of_le_one_right (abs_nonneg _) (norm_co_le 0)).trans b2
  · have e : fderiv ℝ (fun q : ℝ² ↦ f T (q 0)) = fun q ↦ f₁ T (q 0) • co 0 := funext fun q ↦
      ((h T (q 0)).comp_hasFDerivAt q (hasFDerivAt_co 0 q)).fderiv
    have h2 : HasFDerivAt (fun q : ℝ² ↦ f₁ T (q 0) • (co 0 : ℝ² →L[ℝ] ℝ)) _ q :=
      ((h' T (q 0)).comp_hasFDerivAt q (hasFDerivAt_co 0 q)).smul_const (co 0)
    rw [e, h2.fderiv]
    refine ⟨h2.differentiableAt, ?_⟩
    rw [ContinuousLinearMap.norm_smulRight_apply, norm_smul, Real.norm_eq_abs]
    have n0 := norm_co_le 0
    have b := (hb T (q 0) hq.1).2.2
    have n1 := norm_nonneg (co 0)
    calc |f₂ T (q 0)| * ‖co 0‖ * ‖co 0‖ ≤ |f₂ T (q 0)| * 1 * 1 := by gcongr
      _ ≤ _ := by linarith

lemma f_Y : F2 one fun _ q ↦ q 1 := by
  have e : fderiv ℝ (fun q : ℝ² ↦ q 1) = fun _ ↦ co 1 := funext fun q ↦ (hasFDerivAt_co 1 q).fderiv
  refine ⟨4, by norm_num,
    fun T ↦ ⟨fun q hq ↦ ⟨(hasFDerivAt_co 1 q).differentiableAt, ?_, ?_⟩, fun q _ ↦ ?_⟩⟩
  · rw [one, mul_one]
    exact hq.2.le
  · rw [e, one]
    linarith [norm_co_le 1]
  · rw [e, fderiv_const_apply]
    exact ⟨differentiableAt_const _,
        (norm_zero (E := ℝ² →L[ℝ] ℝ² →L[ℝ] ℝ)).le.trans (by rw [one]; norm_num)⟩

lemma f_r : F2 Cr.κ fun T q ↦ T.r (q 0) :=
  F2.fun (f₁ := Cr.r₁) (f₂ := Cr.r₂) zero_le_one Cr.dr Cr.dr₁ fun T x hx ↦ by
  obtain ⟨h1, h2, h3⟩ := T.br x hx
  rw [one_mul]
  exact ⟨h1, h2, h3⟩

lemma f_r₁ : F1 Cr.κ fun T q ↦ T.r₁ (q 0) := F1.fun (f₁ := Cr.r₂) zero_le_one Cr.dr₁ fun T x hx ↦ by
  obtain ⟨h1, h2, h3⟩ := T.br x hx
  rw [one_mul]
  exact ⟨h2, h3⟩

lemma f_ω₁ : F1 Cr.κ fun T q ↦ T.ω₁ (q 0) := F1.fun (f₁ := Cr.ω₂) zero_le_one Cr.dω₁ fun T x hx ↦ by
  obtain ⟨h1, h2, h3⟩ := T.bω x hx
  rw [one_mul]
  exact ⟨h2, h3⟩

lemma f_R : F1 Cr.κ fun T q ↦ T.R (q 0) := F1.fun (f₁ :=
    fun T x ↦ T.β ^ 2 * T.r₁ x ^ 2 + T.R₁ x) (K := 2) (by norm_num) Cr.dR fun T x hx ↦ by
    obtain ⟨h1, h2, -⟩ := T.bR x hx
    have h3 := (T.bβ x hx).2.1
    have h4 := T.hκ
    have h5 := T.hκ1
    refine ⟨by linarith, (abs_add_le _ _).trans ?_⟩
    rw [← mul_pow, abs_pow]
    nlinarith [abs_nonneg (T.β * T.r₁ x)]

lemma f_M : F1 Cr.κ fun T q ↦ T.M (q 0) := F1.fun (f₁ := Cr.M₁) zero_le_one Cr.dM fun T x hx ↦ by
  obtain ⟨-, -, h3, h4, -⟩ := T.bR x hx
  rw [one_mul]
  exact ⟨h3, h4⟩

lemma f_m : F1 Cr.κ fun T q ↦ T.m (q 0) := F1.fun (f₁ := Cr.M) zero_le_one Cr.dm fun T x hx ↦ by
  obtain ⟨-, -, h3, -, h5⟩ := T.bR x hx
  rw [one_mul]
  exact ⟨h5, h3⟩

lemma f_βr : F2 Cr.κ fun T q ↦ T.β * T.r (q 0) :=
  F2.fun (f := fun T x ↦ T.β * T.r x) (f₁ := fun T x ↦ T.β * T.r₁ x) (f₂ := fun T x ↦ T.β * T.r₂ x)
    zero_le_one (fun T x ↦ (T.dr x).const_mul _) (fun T x ↦ (T.dr₁ x).const_mul _) fun T x hx ↦ by
      rw [one_mul]
      exact T.bβ x hx

lemma f_βr₁ : F1 Cr.κ fun T q ↦ T.β * T.r₁ (q 0) := F1.fun (f := fun T x ↦ T.β * T.r₁ x)
    (f₁ := fun T x ↦ T.β * T.r₂ x) zero_le_one (fun T x ↦ (T.dr₁ x).const_mul _) fun T x hx ↦ by
      rw [one_mul]
      exact (T.bβ x hx).2

lemma f_t : F2 one fun T _ ↦ T.t₀ := F2.par fun T ↦ T.ht

/-- Small functions are bounded. -/
lemma F2.weak (h : F2 Cr.κ F) : F2 one F := by
  obtain ⟨K, hK, h⟩ := h
  refine ⟨K, hK, fun T ↦ ?_⟩
  have h1 : K * T.κ ≤ K * one T :=
    mul_le_mul_of_nonneg_left (T.hκ1.trans (by change (1 / 4 : ℝ) ≤ 1; norm_num)) hK
  exact ⟨fun q hq ↦ ⟨((h T).1 q hq).1, ((h T).1 q hq).2.1.trans h1, ((h T).1 q hq).2.2.trans h1⟩,
    fun q hq ↦ ⟨((h T).2 q hq).1, ((h T).2 q hq).2.trans h1⟩⟩

lemma F2.congr (h : F2 w F) (e : ∀ T q, G T q = F T q) : F2 w G := by
  rwa [show G = F from funext fun T ↦ funext fun q ↦ e T q]

lemma F1.congr (h : F1 w F) (e : ∀ T q, G T q = F T q) : F1 w G := by
  rwa [show G = F from funext fun T ↦ funext fun q ↦ e T q]

/-- `S - η` is small. -/
lemma f_D : F2 Cr.κ fun T q ↦ T.r (q 0) * T.t₀ * (-1) := (f_r.mul κ_nn f_t).smul _ κ_nn

lemma f_S : F2 one fun T q ↦ T.S q := (f_Y.add f_D.weak).congr fun T q ↦ by
  rw [Cr.S]
  ring

lemma W_mem (T : Cr) {x : ℝ} (hx : |x| < 2) : |(T.ω x)⁻¹| ≤ 2 := by
  have h := Cr.ω_ge (T := T) hx
  rw [abs_of_pos (inv_pos.2 (by linarith))]
  exact (inv_anti₀ (by norm_num) (by linarith : 1 / 2 ≤ T.ω x)).trans (by norm_num)

/-- `W - 1` is small. -/
lemma f_W' : F2 Cr.κ fun T q ↦ T.W q - 1 := by
  have key : ∃ K, 0 ≤ K ∧ ∀ T : Cr, B2 (K * T.κ) fun q ↦ T.W q - 1 := by
    -- the two derivatives, as functions of the first coordinate
    refine ⟨20, by norm_num, fun T ↦ ?_⟩
    have hκ := T.hκ
    have hκ1 := T.hκ1
    have b : ∀ q ∈ U, |T.W q| ≤ 2 ∧ |T.W q - 1| ≤ 2 * T.κ ∧ |T.ω₁ (q 0) * T.W q ^ 2| ≤ 4 * T.κ :=
      fun q hq ↦ by
      have h1 := W_mem T hq.1
      have h2 := Cr.ω_ge (T := T) hq.1
      have h3 : T.ω (q 0) ≠ 0 := by linarith
      refine ⟨h1, ?_, ?_⟩
      · rw [show T.W q - 1 = -(T.W q * (T.ω (q 0) - 1)) by rw [Cr.W]; field_simp; ring, abs_neg,
          abs_mul]
        exact mul_le_mul h1 (T.bω _ hq.1).1 (abs_nonneg _) (by norm_num)
      · rw [abs_mul, abs_pow]
        have h4 : |T.W q| ^ 2 ≤ 2 ^ 2 := pow_le_pow_left₀ (abs_nonneg _) h1 2
        linarith [mul_le_mul (T.bω _ hq.1).2.1 h4 (by positivity) hκ]
    have d : ∀ q ∈ U, HasFDerivAt (fun q ↦ T.W q - 1) (-(T.ω₁ (q 0) * T.W q ^ 2) • co 0) q :=
      fun q hq ↦ (Cr.hasFDerivAt_W hq.1).sub_const 1
    refine ⟨fun q hq ↦ ⟨(d q hq).differentiableAt, by linarith [(b q hq).2.1], ?_⟩, fun q hq ↦ ?_⟩
    · rw [(d q hq).fderiv, norm_smul, Real.norm_eq_abs, abs_neg]
      refine (mul_le_of_le_one_right (abs_nonneg _) (norm_co_le 0)).trans ?_
      linarith [(b q hq).2.2]
    · have e : fderiv ℝ (fun q ↦ T.W q - 1) =ᶠ[𝓝 q] fun q ↦ (-(T.ω₁ (q 0) * T.W q ^ 2)) • co 0 :=
        Filter.Eventually.mono (isOpen_U.mem_nhds hq) fun y hy ↦ (d y hy).fderiv
      have h1 : HasFDerivAt (fun q ↦ -(T.ω₁ (q 0) * T.W q ^ 2))
          ((-(T.ω₂ (q 0) * T.W q ^ 2) + 2 * (T.ω₁ (q 0) ^ 2 * T.W q ^ 3)) • co 0) q := by
        refine ((((T.dω₁ _).comp_hasFDerivAt q (hasFDerivAt_co 0 q)).mul
            ((Cr.hasFDerivAt_W (T := T) hq.1).pow 2)).neg).congr_fderiv ?_
        ext v
        simp
        ring
      have h2 := (h1.smul_const (co 0 : ℝ² →L[ℝ] ℝ)).congr_of_eventuallyEq e
      refine ⟨h2.differentiableAt, ?_⟩
      rw [h2.fderiv, ContinuousLinearMap.norm_smulRight_apply, norm_smul, Real.norm_eq_abs]
      obtain ⟨-, o1, o2⟩ := T.bω _ hq.1
      have b1 := (b q hq).1
      have w2 : |T.W q| ^ 2 ≤ 2 ^ 2 := pow_le_pow_left₀ (abs_nonneg _) b1 2
      have w3 : |T.W q| ^ 3 ≤ 2 ^ 3 := pow_le_pow_left₀ (abs_nonneg _) b1 3
      have o3 : |T.ω₁ (q 0)| ^ 2 ≤ T.κ ^ 2 := pow_le_pow_left₀ (abs_nonneg _) o1 2
      have m1 : |-(T.ω₂ (q 0) * T.W q ^ 2) + 2 * (T.ω₁ (q 0) ^ 2 * T.W q ^ 3)| ≤ 20 * T.κ := by
        refine (abs_add_le _ _).trans ?_
        rw [abs_neg, abs_mul, abs_mul, abs_mul, abs_pow, abs_pow, abs_pow, abs_two]
        have k1 := mul_le_mul o2 w2 (by positivity) hκ
        have k2 := mul_le_mul o3 w3 (by positivity) (by positivity)
        nlinarith
      calc _ ≤ |-(T.ω₂ (q 0) * T.W q ^ 2) + 2 * (T.ω₁ (q 0) ^ 2 * T.W q ^ 3)| * 1 * 1 := by
            gcongr <;> exact norm_co_le 0
        _ ≤ _ := by linarith
  exact key

lemma f_W : F2 one fun T q ↦ T.W q :=
  (f_W'.weak.add (F2.par (f := fun _ ↦ 1) (C := 1) (by simp))).congr fun T q ↦ by ring

/-! ### The parameters of the box -/

/-- The difference of the scalars. -/
noncomputable def pP (s : ℝ) (T : Cr) (q : ℝ²) : ℝ := T.g s q - s * (q 1 ^ 2 / 2)

noncomputable def pQ (s : ℝ) (j : Fin 2) (T : Cr) (q : ℝ²) : ℝ :=
  if j = 0 then T.v₀ s q else T.v₁ q - q 1 ^ 3 / 3

lemma f_P (s : ℝ) : F2 Cr.κ (pP s) := by
  -- `S² W - η² = S² (W - 1) + (S - η) (S + η)`
  have h1 := f_W'.mul κ_nn (f_S.pow 2)
  have h2 := f_D.mul κ_nn (f_S.add f_Y)
  refine (((h1.add h2).smul (s / 2) κ_nn).add f_βr).congr fun T q ↦ ?_
  rw [pP, Cr.g, Cr.S]
  ring

lemma f_Q (s : ℝ) (j : Fin 2) : F1 Cr.κ (pQ s j) := by
  revert j
  refine Fin.forall_fin_two.2 ⟨?_, ?_⟩
  · have h1 := f_βr₁.mul κ_nn ((f_S.pow 2).mul one_nn f_W).F1
    have h2 := (f_r₁.mul κ_nn ((f_S.pow 3).mul one_nn (f_W.pow 2)).F1).mul κ_nn f_t.F1
    have h3 := f_ω₁.mul κ_nn ((f_S.pow 4).mul one_nn (f_W.pow 3)).F1
    have h4 := f_M.mul κ_nn f_Y.F1
    refine (((((h1.smul s κ_nn).add (h2.smul (-(1 / 3)) κ_nn)).add (h3.smul (-(1 / 12)) κ_nn)).add
      f_R).add h4).congr fun T q ↦ ?_
    simp only [pQ, ite_true, Cr.v₀]
    ring
  · -- `S³ W² - η³ = S³ (W - 1) (W + 1) + (S - η) (S² + S η + η²)`
    have h1 :=
      (f_W'.mul κ_nn (f_W.add (F2.par (f := fun _ ↦ 1) (C := 1) (by simp)))).mul κ_nn (f_S.pow 3)
    have h2 := f_D.mul κ_nn (((f_S.pow 2).add (f_S.mul one_nn f_Y)).add (f_Y.pow 2))
    refine (((h1.add h2).smul (1 / 3) κ_nn).F1.add (f_m.smul (-1) κ_nn)).congr fun T q ↦ ?_
    simp only [pQ, show (1 : Fin 2) ≠ 0 from by decide, ite_false, Cr.v₁]
    rw [Cr.S]
    ring

/-- The defect is small. -/
lemma defect_small {s : ℝ} (hs : s = 1 ∨ s = -1) (T : Cr) {q : ℝ²} (hq : q ∈ U) (d : ℝ²) :
    |qs (T.g s) (fun j ↦ if j = 0 then T.v₀ s else T.v₁) q d| ≤ 1000 * T.κ * ‖d‖ ^ 2 := by
  have hs1 : |s| = 1 := by rcases hs with rfl | rfl <;> simp
  have hκ := T.hκ
  have hκ1 := T.hκ1
  obtain ⟨-, -, o2⟩ := T.bω _ hq.1
  obtain ⟨r0, -, r2⟩ := T.br _ hq.1
  have βr := (T.bβ _ hq.1).2.2
  obtain ⟨-, R1, -, M1, -⟩ := T.bR _ hq.1
  have hS : |T.S q| ≤ 5 := by
    have h1 : |T.t₀ * T.r (q 0)| ≤ 1 * T.κ := by
      rw [abs_mul]
      exact mul_le_mul T.ht r0 (abs_nonneg _) zero_le_one
    have h2 := abs_sub (q 1) (T.t₀ * T.r (q 0))
    rw [Cr.S]
    linarith [hq.2]
  have hW : |T.W q| ≤ 2 := W_mem T hq.1
  have m : ∀ n k : ℕ, |T.S q ^ n * T.W q ^ k| ≤ 5 ^ n * 2 ^ k := fun n k ↦ by
    rw [abs_mul, abs_pow, abs_pow]
    gcongr
  have m1 := m 2 1
  have m2 := m 3 2
  have m3 := m 4 3
  rw [pow_one] at m1
  have a1 : |s * T.β * (T.r₂ (q 0) * (T.S q ^ 2 * T.W q))| ≤ 1 * (T.κ * (5 ^ 2 * 2 ^ 1)) := by
    rw [show s * T.β * (T.r₂ (q 0) * (T.S q ^ 2 * T.W q)) =
      s * (T.β * T.r₂ (q 0) * (T.S q ^ 2 * T.W q)) by ring, abs_mul, abs_mul, hs1]
    gcongr
  have a4 : |q 1 * T.M₁ (q 0)| ≤ 4 * T.κ := by
    rw [abs_mul]
    exact mul_le_mul hq.2.le M1 (abs_nonneg _) (by norm_num)
  have a2 :
      |T.t₀ * (T.r₂ (q 0) * (T.S q ^ 3 * T.W q ^ 2)) / 3| ≤ 1 * (T.κ * (5 ^ 3 * 2 ^ 2)) / 3 := by
    rw [abs_div, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 3)]
    have := T.ht
    gcongr
  have a3 : |T.ω₂ (q 0) * (T.S q ^ 4 * T.W q ^ 3) / 12| ≤ T.κ * (5 ^ 4 * 2 ^ 3) / 12 := by
    rw [abs_div, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 12)]
    gcongr
  rw [Cr.defect hs hq.1, abs_mul, abs_of_nonneg (sq_nonneg (d 0))]
  have hd : d 0 ^ 2 ≤ ‖d‖ ^ 2 := by
    rw [normSq d]
    linarith [sq_nonneg (d 1)]
  refine mul_le_mul ?_ hd (sq_nonneg _) (by positivity)
  have b1 := abs_le.1 a1
  have b2 := abs_le.1 a2
  have b3 := abs_le.1 a3
  have b4 := abs_le.1 a4
  have b5 := abs_le.1 R1
  rw [abs_le]
  constructor <;> linarith

/-- The parameters at the seams. -/
noncomputable def Cr.N (T : Cr) (e : Bool) : Nr :=
  ⟨T.w e, T.a e, T.t₀ * T.ρ e, T.β * T.ρ e, T.c₀ e, T.c₁ e, T.c₂ e⟩

lemma Cr.N_ok (T : Cr) (e : Bool) : (T.N e).Ok T.κ := by
  have hp := ps_sq e
  have h1 : |ps e| = 1 := by cases e <;> simp [ps]
  have h2 : |ps e| < 2 := by rw [h1]; norm_num
  obtain ⟨e1, e2, -, e4, e5, e6, e7⟩ := T.ex e (ps e) (by rw [hp]; norm_num)
  obtain ⟨o1, o2, -⟩ := T.bω _ h2
  obtain ⟨-, r1, -⟩ := T.br _ h2
  obtain ⟨-, r2, -⟩ := T.bβ _ h2
  obtain ⟨r3, -, r4, -, r5⟩ := T.bR _ h2
  rw [hp, sub_self, mul_zero, add_zero] at e1
  rw [hp, sub_self, mul_zero, sub_zero] at e5
  rw [e1] at o1
  rw [e2, neg_mul, abs_neg, abs_mul, h1, one_mul] at o2
  rw [e4, neg_mul, abs_neg, abs_mul, h1, one_mul] at r1
  rw [e4, show T.β * (-ps e * T.ρ e) = -ps e * (T.β * T.ρ e) by ring, neg_mul, abs_neg, abs_mul, h1,
    one_mul] at r2
  rw [e5] at r3
  rw [e6] at r4
  rw [e7, hp, sub_self, mul_zero, sub_zero, abs_neg] at r5
  refine ⟨o1, o2, ?_, r2, r3, r5, r4⟩
  change |T.t₀ * T.ρ e| ≤ _
  rw [abs_mul]
  linarith [mul_le_mul T.ht r1 (abs_nonneg _) zero_le_one]

/-- **The crease satisfies the assumptions of the boxes.** In the box at the end `β = 0`, and
there is no rigid motion. -/
theorem exists_par : ∃ C : ℝ, 1 ≤ C ∧ ∀ T : Cr, C * T.κ ≤ 1 / 100 →
    ∃ p : Par, p.δ = C * T.κ ∧ p.N = T.N ∧ (∀ s, gC s p = T.g s) ∧ (∀ s, vC s 0 p = T.v₀ s) ∧
    (∀ s, vC s 1 p = T.v₁) ∧ (T.β = 0 → (∀ e, T.c₀ e = 0 ∧ T.c₁ e = 0 ∧ T.c₂ e = 0) → p.Flat) := by
  obtain ⟨A₁, hA₁, a₁⟩ := f_P 1
  obtain ⟨A₂, hA₂, a₂⟩ := f_P (-1)
  obtain ⟨B₁, hB₁, b₁⟩ := f_Q 1 0
  obtain ⟨B₂, hB₂, b₂⟩ := f_Q 1 1
  obtain ⟨B₃, hB₃, b₃⟩ := f_Q (-1) 0
  obtain ⟨B₄, hB₄, b₄⟩ := f_Q (-1) 1
  obtain ⟨C, hC⟩ : ∃ C, C = 1000 + A₁ + A₂ + B₁ + B₂ + B₃ + B₄ := ⟨_, rfl⟩
  refine ⟨C, by linarith, fun T hT ↦ ?_⟩
  have hκ := T.hκ
  have le : ∀ K, K ≤ C → K * T.κ ≤ C * T.κ := fun K h ↦ mul_le_mul_of_nonneg_right h hκ
  have hP : ∀ s, (s = 1 ∨ s = -1) → B2 (C * T.κ) (pP s T) := by
    have t : ∀ K s, K ≤ C → B2 (K * T.κ) (pP s T) → B2 (C * T.κ) (pP s T) := fun K s h h' ↦
      ⟨fun q hq ↦ ⟨(h'.1 q hq).1, (h'.1 q hq).2.1.trans (le K h), (h'.1 q hq).2.2.trans (le K h)⟩,
        fun q hq ↦ ⟨(h'.2 q hq).1, (h'.2 q hq).2.trans (le K h)⟩⟩
    rintro s (rfl | rfl)
    exacts [t _ _ (by linarith) (a₁ T), t _ _ (by linarith) (a₂ T)]
  have hQ : ∀ s, (s = 1 ∨ s = -1) → ∀ j, B1 (C * T.κ) (pQ s j T) := by
    have t : ∀ K s j, K ≤ C → B1 (K * T.κ) (pQ s j T) → B1 (C * T.κ) (pQ s j T) := fun K s j h h' q
        hq ↦ ⟨(h' q hq).1, (h' q hq).2.1.trans (le K h), (h' q hq).2.2.trans (le K h)⟩
    rintro s (rfl | rfl) <;> refine Fin.forall_fin_two.2 ⟨?_, ?_⟩
    exacts [t _ _ _ (by linarith) (b₁ T), t _ _ _ (by linarith) (b₂ T),
      t _ _ _ (by linarith) (b₃ T), t _ _ _ (by linarith) (b₄ T)]
  have g1 : ∀ s, (fun q : ℝ² ↦ s * (q 1 ^ 2 / 2) + pP s T q) = T.g s :=
    fun s ↦ funext fun q ↦ by rw [pP]; ring
  have g2 : ∀ s, (fun (j : Fin 2) (q : ℝ²) ↦ (if j = 0 then 0 else q 1 ^ 3 / 3) + pQ s j T q) =
      fun j ↦ if j = 0 then T.v₀ s else T.v₁ := fun s ↦ by
    funext j q
    revert j
    refine Fin.forall_fin_two.2 ⟨?_, ?_⟩
    · simp [pQ]
    · simp [pQ]
  refine ⟨{ δ := C * T.κ
            N := T.N
            P := fun s ↦ pP s T
            Q := fun s j ↦ pQ s j T
            hδ := mul_nonneg (by linarith) hκ
            hδ1 := hT
            hN := fun e ↦ ?_
            dP := fun s hs q hq ↦ ⟨((hP s hs).1 q hq).1, ((hP s hs).2 q hq).1⟩
            dQ := fun s hs j q hq ↦ (hQ s hs j q hq).1
            bP :=
              fun s hs q hq ↦ ⟨((hP s hs).1 q hq).2.1, ((hP s hs).1 q hq).2.2, ((hP s hs).2 q hq).2⟩
            bQ := fun s hs j q hq ↦ (hQ s hs j q hq).2
            ex := fun s hs e q hq hX ↦ ?_
            df := fun s hs q hq d ↦ ?_ }, rfl, rfl, g1, ?_, ?_, ?_⟩
  · obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := T.N_ok e
    have h := le 1 (by linarith)
    rw [one_mul] at h
    exact ⟨h1.trans h, h2.trans h, h3.trans h, h4.trans h, h5.trans h, h6.trans h, h7.trans h⟩
  · have hp := ps_sq e
    obtain ⟨e1, e2, e3, e4, e5, e6, e7⟩ := T.ex e (q 0) hX
    have i1 : T.S q = q 1 - T.t₀ * T.ρ e * (1 - ps e * q 0) := by rw [Cr.S, e3]; ring
    have i2 : T.W q = (T.w e + T.a e * (1 - ps e * q 0))⁻¹ := by rw [Cr.W, e1]
    refine ⟨?_, ?_, ?_⟩
    · rw [congrFun (g1 s) q, Cr.g, i1, i2, e3]
      simp only [Nr.g, Cr.N]
      ring
    · simp only [pQ, ite_true, Cr.v₀, i1, i2, e2, e4, e5, e6, Nr.v₀, Cr.N]
      ring
    · simp only [pQ, show (1 : Fin 2) ≠ 0 from by decide, ite_false, Cr.v₁, i1, i2, e7, Nr.v₁, Cr.N]
      ring
  · rw [g1, g2]
    refine ⟨(defect_small hs T hq d).trans
      (mul_le_mul_of_nonneg_right (le _ (by linarith)) (by positivity)), fun h ↦ ?_⟩
    obtain ⟨z1, z2, z3, z4⟩ := T.z₂ _ h
    rw [Cr.defect hs hq.1, z1, z2, z3, z4]
    ring
  · exact fun s ↦ funext fun q ↦ by simp [vC, pQ]
  · exact fun s ↦ funext fun q ↦ by simp [vC, pQ]
  · intro hβ h e
    simp [Cr.N, hβ, h]

end Bx

end Confinement
