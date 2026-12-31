/-
Copyright (c) 2026 Sergio Conti, Francesco Maggi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sergio Conti, Francesco Maggi
-/
import Confinement.Filling.Side

/-!
# The exact sides of the reference boxes

[CM], Section 6.1, assumption (H1) for the boxes. In suitable coordinates `(x, y)`, with `x` along
the side and `y` the distance to it, all exact sides of the boxes have the scalar
`s u² / (2 ζ(y)) + k y + g₀`, with `u = x - a - b y`, `ζ(y) = z₀ + z₁ y` and `s = ±1`. On the seams
`ζ` is the width of the crease, divided by `ε`; on the end `z₀ = 1` and `z₁ = b = k = 0`. The
parameters `b` and `k` appear in the middle tooth, where the end of the box is not parallel to the
boundary of the crease.
-/

open Set Filter Topology

namespace Confinement

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)

/-- Bounded by `K` and Lipschitz with constant `K` on `S`. -/
def BL (K : ℝ) (f : ℝ² → ℝ) (S : Set ℝ²) : Prop :=
  (∀ q ∈ S, |f q| ≤ K) ∧ ∀ q ∈ S, ∀ q' ∈ S, |f q - f q'| ≤ K * ‖q - q'‖

lemma BL.mono {K K' : ℝ} {f : ℝ² → ℝ} {S : Set ℝ²} (h : BL K f S) (hK : K ≤ K') : BL K' f S :=
  ⟨fun q hq ↦ (h.1 q hq).trans hK, fun q hq q' hq' ↦ (h.2 q hq q' hq').trans (by gcongr)⟩

lemma BL.mul {K K' : ℝ} {f g : ℝ² → ℝ} {S : Set ℝ²} (hf : BL K f S) (hg : BL K' g S) (hK : 1 ≤ K)
    (hK' : 1 ≤ K') : BL (2 * (K * K')) (fun q ↦ f q * g q) S := by
  have hp : 0 ≤ K * K' := by positivity
  refine ⟨fun q hq ↦ ?_, fun q hq q' hq' ↦ ?_⟩
  · rw [abs_mul]
    have := mul_le_mul (hf.1 q hq) (hg.1 q hq) (abs_nonneg _) (by linarith)
    linarith
  · have h1 : |f q * (g q - g q')| ≤ K * (K' * ‖q - q'‖) := by
      rw [abs_mul]
      exact mul_le_mul (hf.1 q hq) (hg.2 q hq q' hq') (abs_nonneg _) (by linarith)
    have h2 : |(f q - f q') * g q'| ≤ K * ‖q - q'‖ * K' := by
      rw [abs_mul]
      exact mul_le_mul (hf.2 q hq q' hq') (hg.1 q' hq') (abs_nonneg _) (by positivity)
    rw [show f q * g q - f q' * g q' = f q * (g q - g q') + (f q - f q') * g q' by ring]
    refine (abs_add_le _ _).trans ?_
    linarith

lemma BL.const_mul {K c : ℝ} {f : ℝ² → ℝ} {S : Set ℝ²} (hf : BL K f S)
    (hc : |c| ≤ 1) : BL K (fun q ↦ c * f q) S := by
  refine ⟨fun q hq ↦ ?_, fun q hq q' hq' ↦ ?_⟩
  · rw [abs_mul]
    exact (mul_le_of_le_one_left (abs_nonneg _) hc).trans (hf.1 q hq)
  · rw [← mul_sub, abs_mul]
    exact (mul_le_of_le_one_left (abs_nonneg _) hc).trans (hf.2 q hq q' hq')

/-- The symmetric bilinear form with given entries. -/
noncomputable def Hs (p q r : ℝ) : ℝ² →L[ℝ] ℝ² →L[ℝ] ℝ :=
  (p • co 0 + q • co 1 : ℝ² →L[ℝ] ℝ).smulRight (co 0 : ℝ² →L[ℝ] ℝ) +
    (q • co 0 + r • co 1 : ℝ² →L[ℝ] ℝ).smulRight (co 1 : ℝ² →L[ℝ] ℝ)

lemma Hs_apply (p q r : ℝ) (u v : ℝ²) :
    Hs p q r u v = p * u 0 * v 0 + q * (u 1 * v 0 + u 0 * v 1) + r * u 1 * v 1 := by
  change (p * u 0 + q * u 1) * v 0 + (q * u 0 + r * u 1) * v 1 = _
  ring

lemma norm_Hs_sub
    (p q r p' q' r' : ℝ) : ‖Hs p q r - Hs p' q' r'‖ ≤ |p - p'| + 2 * |q - q'| + |r - r'| := by
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun u ↦
    ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v ↦ ?_
  change |Hs p q r u v - Hs p' q' r' u v| ≤ _
  rw [Hs_apply, Hs_apply]
  have key : ∀ i j : Fin 2, |u i * v j| ≤ ‖u‖ * ‖v‖ := fun i j ↦ by
    rw [abs_mul]
    exact mul_le_mul (abs_coord_le _ _) (abs_coord_le _ _) (abs_nonneg _) (norm_nonneg _)
  have m : ∀ (x y : ℝ) (i j : Fin 2), |(x - y) * (u i * v j)| ≤ |x - y| * (‖u‖ * ‖v‖) :=
    fun x y i j ↦ by
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left (key i j) (abs_nonneg _)
  have h1 := abs_le.1 (m p p' 0 0)
  have h2 := abs_le.1 (m q q' 1 0)
  have h3 := abs_le.1 (m q q' 0 1)
  have h4 := abs_le.1 (m r r' 1 1)
  rw [abs_le]
  constructor <;> linarith

lemma norm_two_le (x y : ℝ) : ‖(x • co 0 + y • co 1 : ℝ² →L[ℝ] ℝ)‖ ≤ |x| + |y| := by
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v ↦ ?_
  change |x * v 0 + y * v 1| ≤ _
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, abs_mul, add_mul]
  exact add_le_add (mul_le_mul_of_nonneg_left (abs_coord_le _ _) (abs_nonneg _))
    (mul_le_mul_of_nonneg_left (abs_coord_le _ _) (abs_nonneg _))

/-- The parameters of an exact side. -/
structure Seam where
  s : ℝ
  a : ℝ
  z₀ : ℝ
  z₁ : ℝ
  b : ℝ
  k : ℝ
  g₀ : ℝ
  c₀ : ℝ
  c₁ : ℝ
  c₂ : ℝ

namespace Seam

/-- The admissible parameters. -/
structure Ok (P : Seam) : Prop where
  hs : P.s = 1 ∨ P.s = -1
  ha : 0 ≤ P.a ∧ P.a ≤ 1
  h₀ : |P.z₀ - 1| ≤ 1 / 4
  h₁ : |P.z₁| ≤ 1
  hb : |P.b| ≤ 1
  hk : |P.k| ≤ 1
  hc : |P.c₂| ≤ 1

variable (P : Seam)

/-- The width. -/
def ζ (q : ℝ²) : ℝ := P.z₀ + P.z₁ * q 1

/-- The distance to the line where the scalar has its minimum, along the side. -/
def u (q : ℝ²) : ℝ := q 0 - P.a - P.b * q 1

/-- The inverse of the width. -/
noncomputable def w (q : ℝ²) : ℝ := (P.ζ q)⁻¹

/-- The scalar. -/
noncomputable def G (q : ℝ²) : ℝ := P.s * (P.u q ^ 2 * P.w q / 2) + P.k * q 1 + P.g₀

/-- The components of the vector field. -/
noncomputable def V₀ (q : ℝ²) : ℝ := P.u q ^ 3 * P.w q ^ 2 / 3 + P.c₀ + P.c₂ * q 1

noncomputable def V₁ (q : ℝ²) : ℝ :=
  P.s * P.k * (P.u q ^ 2 * P.w q) - P.b * (P.u q ^ 3 * P.w q ^ 2) / 3 -
    P.z₁ * (P.u q ^ 4 * P.w q ^ 3) / 12 + P.k ^ 2 * q 1 + P.c₁ - P.c₂ * q 0

noncomputable def V (q : ℝ²) : ℝ² := !₂[P.V₀ q, P.V₁ q]

/-- The gradients. -/
noncomputable def gx (q : ℝ²) : ℝ := P.s * (P.u q * P.w q)
noncomputable def gy (q : ℝ²) : ℝ :=
  P.k - P.s * (P.b * (P.u q * P.w q)) - P.s * (P.z₁ * (P.u q ^ 2 * P.w q ^ 2)) / 2
noncomputable def v0x (q : ℝ²) : ℝ := P.u q ^ 2 * P.w q ^ 2
noncomputable def v0y (q : ℝ²) : ℝ :=
  P.c₂ - P.b * (P.u q ^ 2 * P.w q ^ 2) - 2 / 3 * (P.z₁ * (P.u q ^ 3 * P.w q ^ 3))
noncomputable def v1x (q : ℝ²) : ℝ := 2 * (P.s * P.k * (P.u q * P.w q)) -
    P.b * (P.u q ^ 2 * P.w q ^ 2) - P.z₁ * (P.u q ^ 3 * P.w q ^ 3) / 3 - P.c₂
noncomputable def v1y (q : ℝ²) : ℝ := P.k ^ 2 - 2 * (P.s * P.k * P.b * (P.u q * P.w q)) -
  P.s * P.k * P.z₁ * (P.u q ^ 2 * P.w q ^ 2) + P.b ^ 2 * (P.u q ^ 2 * P.w q ^ 2) +
  P.b * P.z₁ * (P.u q ^ 3 * P.w q ^ 3) + P.z₁ ^ 2 * (P.u q ^ 4 * P.w q ^ 4) / 4

/-- The slope of the kernel. -/
noncomputable def mm (q : ℝ²) : ℝ := -(P.b + P.z₁ * (P.u q * P.w q))

variable {P} {q : ℝ²}

lemma hasFDerivAt_u (q : ℝ²) : HasFDerivAt P.u ((1 : ℝ) • co 0 + (-P.b) • co 1) q := by
  refine (((hasFDerivAt_co 0 q).sub_const P.a).sub
    ((hasFDerivAt_co 1 q).const_mul P.b)).congr_fderiv ?_
  module

lemma hasFDerivAt_w (h : P.ζ q ≠ 0) : HasFDerivAt P.w (-(P.z₁ * P.w q ^ 2) • co 1) q := by
  have h1 : HasFDerivAt P.ζ (P.z₁ • co 1) q := ((hasFDerivAt_co 1 q).const_mul P.z₁).const_add P.z₀
  refine ((hasDerivAt_inv h).comp_hasFDerivAt q h1).congr_fderiv ?_
  rw [smul_smul, w, inv_pow]
  congr 1
  ring

lemma hasFDerivAt_G (h : P.ζ q ≠ 0) : HasFDerivAt P.G (P.gx q • co 0 + P.gy q • co 1) q := by
  have h1 := (((((hasFDerivAt_u (P := P) q).pow 2).mul (hasFDerivAt_w h)).mul_const
      (1 / 2)).const_mul P.s).add ((hasFDerivAt_co 1 q).const_mul P.k)
  refine ((h1.add_const P.g₀).congr_fderiv ?_).congr_of_eventuallyEq (.of_forall fun y ↦ ?_)
  · ext v
    simp [gx, gy]
    ring
  · change P.s * (P.u y ^ 2 * P.w y / 2) + P.k * y 1 + P.g₀ =
      P.s * (P.u y ^ 2 * P.w y * (1 / 2)) + P.k * y 1 + P.g₀
    ring

lemma hasFDerivAt_V (h : P.ζ q ≠ 0) : HasFDerivAt P.V₀ (P.v0x q • co 0 + P.v0y q • co 1) q ∧
    HasFDerivAt P.V₁ (P.v1x q • co 0 + P.v1y q • co 1) q := by
  have h1 := hasFDerivAt_u (P := P) q
  have h2 := hasFDerivAt_w h
  have hx := hasFDerivAt_co 0 q
  have hy := hasFDerivAt_co 1 q
  constructor
  · refine (((((h1.pow 3).mul (h2.pow 2)).mul_const (1 / 3)).add (hy.const_mul P.c₂)).add_const
      P.c₀).congr_fderiv ?_ |>.congr_of_eventuallyEq (.of_forall fun y ↦ ?_)
    · ext v
      simp [v0x, v0y]
      ring
    · change P.u y ^ 3 * P.w y ^ 2 / 3 + P.c₀ + P.c₂ * y 1 =
        P.u y ^ 3 * P.w y ^ 2 * (1 / 3) + P.c₂ * y 1 + P.c₀
      ring
  · have k1 := ((h1.pow 2).mul h2).const_mul (P.s * P.k)
    have k2 := ((h1.pow 3).mul (h2.pow 2)).const_mul (-P.b / 3)
    have k3 := ((h1.pow 4).mul (h2.pow 3)).const_mul (-P.z₁ / 12)
    refine (((((k1.add k2).add k3).add (hy.const_mul (P.k ^ 2))).add
      (hx.const_mul (-P.c₂))).add_const P.c₁).congr_fderiv ?_
      |>.congr_of_eventuallyEq (.of_forall fun y ↦ ?_)
    · ext v
      simp [v1x, v1y]
      ring
    · change P.s * P.k * (P.u y ^ 2 * P.w y) - P.b * (P.u y ^ 3 * P.w y ^ 2) / 3 -
        P.z₁ * (P.u y ^ 4 * P.w y ^ 3) / 12 + P.k ^ 2 * y 1 + P.c₁ - P.c₂ * y 0 =
        P.s * P.k * (P.u y ^ 2 * P.w y) + -P.b / 3 * (P.u y ^ 3 * P.w y ^ 2) +
        -P.z₁ / 12 * (P.u y ^ 4 * P.w y ^ 3) + P.k ^ 2 * y 1 + -P.c₂ * y 0 + P.c₁
      ring

/-- **The pair is exact.** -/
theorem exact (h : P.ζ q ≠ 0) (hs : P.s ^ 2 = 1) (d : ℝ²) : qs P.G (comps P.V) q d = 0 := by
  obtain ⟨h1, h2⟩ := hasFDerivAt_V h
  have h1' : HasFDerivAt (comps P.V 0) (P.v0x q • co 0 + P.v0y q • co 1) q := h1
  have h2' : HasFDerivAt (comps P.V 1) (P.v1x q • co 0 + P.v1y q • co 1) q := h2
  rw [qs, h1'.fderiv, h2'.fderiv, (hasFDerivAt_G h).fderiv]
  simp [gx, gy, v0x, v0y, v1x, v1y]
  linear_combination (-((P.u q * P.w q * d 0 -
    (P.b * (P.u q * P.w q) + P.z₁ * (P.u q ^ 2 * P.w q ^ 2) / 2) * d 1) ^ 2)) * hs

/-- The second derivatives. -/
lemma hasFDerivAt_grad (h : P.ζ q ≠ 0) : HasFDerivAt (fderiv ℝ P.G)
    (Hs (P.s * P.w q) (P.s * (P.w q * P.mm q)) (P.s * (P.w q * (P.mm q * P.mm q)))) q := by
  have h1 := hasFDerivAt_u (P := P) q
  have h2 := hasFDerivAt_w h
  have k1 := ((h1.mul h2).const_mul P.s).smul_const (co 0 : ℝ² →L[ℝ] ℝ)
  have k2 := ((((h1.mul h2).const_mul (-(P.s * P.b))).add (((h1.pow 2).mul (h2.pow 2)).const_mul
      (-(P.s * P.z₁ / 2)))).const_add P.k).smul_const (co 1 : ℝ² →L[ℝ] ℝ)
  have hc : Continuous P.ζ := continuous_const.add (continuous_const.mul (co 1).continuous)
  refine ((k1.add k2).congr_fderiv ?_).congr_of_eventuallyEq ?_
  · refine ContinuousLinearMap.ext fun x ↦ ContinuousLinearMap.ext fun v ↦ ?_
    rw [Hs_apply]
    simp [mm]
    ring
  · filter_upwards [hc.continuousAt.eventually_ne h] with y hy
    rw [(hasFDerivAt_G hy).fderiv]
    simp only [Pi.add_apply]
    congr 2
    change P.k - P.s * (P.b * (P.u y * P.w y)) - P.s * (P.z₁ * (P.u y ^ 2 * P.w y ^ 2)) / 2 =
      P.k + (-(P.s * P.b) * (P.u y * P.w y) + -(P.s * P.z₁ / 2) * (P.u y ^ 2 * P.w y ^ 2))
    ring

/-! ### Uniform bounds -/

/-- A neighborhood of the sides. -/
def S : Set ℝ² := {q | |q 0| ≤ 4 ∧ |q 1| ≤ 1 / 8}

/-- Bounds which are uniform in the parameters. -/
def UB (F : Seam → ℝ² → ℝ) : Prop := ∃ K, 1 ≤ K ∧ ∀ P : Seam, P.Ok → BL K (F P) S

lemma UB.mul {F G : Seam → ℝ² → ℝ} (hF : UB F) (hG : UB G) : UB fun P q ↦ F P q * G P q := by
  obtain ⟨K, hK, h1⟩ := hF
  obtain ⟨K', hK', h2⟩ := hG
  exact ⟨2 * (K * K'), by linarith [one_le_mul_of_one_le_of_one_le hK hK'],
    fun P hP ↦ (h1 P hP).mul (h2 P hP) hK hK'⟩

lemma UB.add {F G : Seam → ℝ² → ℝ} (hF : UB F) (hG : UB G) : UB fun P q ↦ F P q + G P q := by
  obtain ⟨K, hK, h1⟩ := hF
  obtain ⟨K', hK', h2⟩ := hG
  refine ⟨K + K', by linarith, fun P hP ↦ ⟨fun q hq ↦ ?_, fun q hq q' hq' ↦ ?_⟩⟩
  · exact (abs_add_le _ _).trans (add_le_add ((h1 P hP).1 q hq) ((h2 P hP).1 q hq))
  · rw [add_sub_add_comm, add_mul]
    exact (abs_add_le _ _).trans (add_le_add ((h1 P hP).2 q hq q' hq') ((h2 P hP).2 q hq q' hq'))

/-- Constants which depend on the parameters. -/
lemma UB.par {f : Seam → ℝ} {C : ℝ} (h : ∀ P : Seam, P.Ok → |f P| ≤ C) : UB fun P _ ↦ f P :=
  ⟨max C 1, le_max_right _ _,
    fun P hP ↦ ⟨fun _ _ ↦ (h P hP).trans (le_max_left _ _), fun _ _ _ _ ↦ by
    rw [sub_self, abs_zero]
    positivity⟩⟩

lemma UB.sub {F G : Seam → ℝ² → ℝ} (hF : UB F) (hG : UB G) : UB fun P q ↦ F P q - G P q := by
  simpa [sub_eq_add_neg] using hF.add ((UB.par (f := fun _ ↦ -1) (C := 1) (by simp)).mul hG)

lemma UB.pow {F : Seam → ℝ² → ℝ} (hF : UB F) (n : ℕ) : UB fun P q ↦ F P q ^ n := by
  induction n with
  | zero => simpa using UB.par (f := fun _ ↦ 1) (C := 1) (by simp)
  | succ n ih => simpa [pow_succ] using ih.mul hF

lemma UB.div {F : Seam → ℝ² → ℝ} (hF : UB F) (c : ℝ) : UB fun P q ↦ F P q / c := by
  simpa [div_eq_mul_inv] using hF.mul (UB.par (f := fun _ ↦ c⁻¹) (C := |c⁻¹|) fun _ _ ↦ le_rfl)

lemma ub_s : UB fun P _ ↦ P.s := UB.par (C := 1) fun P hP ↦ by rcases hP.hs with h | h <;> simp [h]
lemma ub_z : UB fun P _ ↦ P.z₁ := UB.par fun _ hP ↦ hP.h₁
lemma ub_b : UB fun P _ ↦ P.b := UB.par fun _ hP ↦ hP.hb
lemma ub_k : UB fun P _ ↦ P.k := UB.par fun _ hP ↦ hP.hk
lemma ub_c : UB fun P _ ↦ P.c₂ := UB.par fun _ hP ↦ hP.hc
lemma ub_c' (c : ℝ) : UB fun _ _ ↦ c := UB.par (C := |c|) fun _ _ ↦ le_rfl

lemma ub_u : UB u := by
  refine ⟨6, by norm_num, fun P hP ↦ ⟨fun q hq ↦ ?_, fun q _ q' _ ↦ ?_⟩⟩
  · have h1 := abs_le.1 hq.1
    have h2 : |P.b * q 1| ≤ 1 * (1 / 8) := by
      rw [abs_mul]
      exact mul_le_mul hP.hb hq.2 (abs_nonneg _) zero_le_one
    have h3 := abs_le.1 h2
    rw [u, abs_le]
    constructor <;> linarith [hP.ha.1, hP.ha.2]
  · have h1 : |q 0 - q' 0| ≤ ‖q - q'‖ := abs_coord_le (q - q') 0
    have h2 : |q 1 - q' 1| ≤ ‖q - q'‖ := abs_coord_le (q - q') 1
    rw [u, u, show q 0 - P.a - P.b * q 1 - (q' 0 - P.a - P.b * q' 1) =
      (q 0 - q' 0) + -(P.b * (q 1 - q' 1)) by ring]
    refine (abs_add_le _ _).trans ?_
    rw [abs_neg, abs_mul]
    have h3 := mul_le_mul hP.hb h2 (abs_nonneg _) zero_le_one
    linarith [norm_nonneg (q - q')]

lemma ζ_ge (hP : P.Ok) (hq : q ∈ S) : 1 / 2 ≤ P.ζ q := by
  have h1 : |P.z₁ * q 1| ≤ 1 * (1 / 8) := by
    rw [abs_mul]
    exact mul_le_mul hP.h₁ hq.2 (abs_nonneg _) zero_le_one
  rw [ζ]
  linarith [(abs_le.1 h1).1, (abs_le.1 hP.h₀).1]

lemma ub_w : UB w := by
  have hb : ∀ P : Seam, P.Ok → ∀ q ∈ S, |P.w q| ≤ 2 := fun P hP q hq ↦ by
    have := ζ_ge hP hq
    rw [w, abs_of_pos (inv_pos.2 (by linarith))]
    exact (inv_anti₀ (by norm_num) this).trans (by norm_num)
  refine ⟨4, by norm_num,
    fun P hP ↦ ⟨fun q hq ↦ (hb P hP q hq).trans (by norm_num), fun q hq q' hq' ↦ ?_⟩⟩
  have e1 : P.w q - P.w q' = P.w q * P.w q' * (P.z₁ * (q' 1 - q 1)) := by
    have h1 : P.ζ q ≠ 0 := by linarith [ζ_ge hP hq]
    have h2 : P.ζ q' ≠ 0 := by linarith [ζ_ge hP hq']
    simp only [w]
    field_simp
    simp only [ζ]
    ring
  have h1 : |q' 1 - q 1| ≤ ‖q - q'‖ := by
    rw [abs_sub_comm]
    exact abs_coord_le (q - q') 1
  rw [e1, abs_mul, abs_mul, abs_mul]
  calc |P.w q| * |P.w q'| * (|P.z₁| * |q' 1 - q 1|) ≤ 2 * 2 * (1 * ‖q - q'‖) := by
        gcongr
        exacts [hb P hP q hq, hb P hP q' hq', hP.h₁]
    _ = 4 * ‖q - q'‖ := by ring

lemma ub_uw (n : ℕ) : UB fun P q ↦ P.u q ^ n * P.w q ^ n := (ub_u.pow n).mul (ub_w.pow n)

lemma ub_gx : UB gx := ub_s.mul (ub_u.mul ub_w)
lemma ub_gy : UB gy :=
  (ub_k.sub (ub_s.mul (ub_b.mul (ub_u.mul ub_w)))).sub ((ub_s.mul (ub_z.mul (ub_uw 2))).div 2)
lemma ub_v0x : UB v0x := ub_uw 2
lemma ub_v0y : UB v0y := (ub_c.sub (ub_b.mul (ub_uw 2))).sub ((ub_c' _).mul (ub_z.mul (ub_uw 3)))
lemma ub_v1x : UB v1x :=
  ((((ub_c' 2).mul ((ub_s.mul ub_k).mul (ub_u.mul ub_w))).sub (ub_b.mul (ub_uw 2))).sub
    ((ub_z.mul (ub_uw 3)).div 3)).sub ub_c
lemma ub_v1y : UB v1y :=
  (((((ub_k.pow 2).sub ((ub_c' 2).mul (((ub_s.mul ub_k).mul ub_b).mul (ub_u.mul ub_w)))).sub
    (((ub_s.mul ub_k).mul ub_z).mul (ub_uw 2))).add ((ub_b.pow 2).mul (ub_uw 2))).add
    ((ub_b.mul ub_z).mul (ub_uw 3))).add (((ub_z.pow 2).mul (ub_uw 4)).div 4)
lemma ub_mm : UB mm := by
  have h := (ub_c' (-1)).mul (ub_b.add (ub_z.mul (ub_u.mul ub_w)))
  simp only [neg_mul, one_mul] at h
  exact h

lemma contDiffAt_uw (h : P.ζ q ≠ 0) : ContDiffAt ℝ 2 P.u q ∧ ContDiffAt ℝ 2 P.w q := by
  have h0 : ContDiffAt ℝ 2 P.ζ q :=
    contDiffAt_const.add (contDiffAt_const.mul (co 1).contDiff.contDiffAt)
  refine ⟨?_, h0.inv h⟩
  exact ((co 0).contDiff.contDiffAt.sub contDiffAt_const).sub
    (contDiffAt_const.mul (co 1).contDiff.contDiffAt)

/-- **(H1)**, with a uniform constant. -/
theorem side : ∃ M₀ : ℝ, 1 ≤ M₀ ∧ ∀ M, M₀ ≤ M → ∀ (P : Seam) (ℓ : ℝ), P.Ok → ℓ ≤ 3 →
    Side M ℓ P.G P.V (fun _ ↦ P.s * P.z₀⁻¹) (fun x ↦ -(P.b + P.z₁ * ((x - P.a) * P.z₀⁻¹))) := by
  obtain ⟨K₁, h1, k1⟩ := ub_gx
  obtain ⟨K₂, h2, k2⟩ := ub_gy
  obtain ⟨K₃, h3, k3⟩ := ub_v0x
  obtain ⟨K₄, h4, k4⟩ := ub_v0y
  obtain ⟨K₅, h5, k5⟩ := ub_v1x
  obtain ⟨K₆, h6, k6⟩ := ub_v1y
  obtain ⟨K₇, h7, k7⟩ := ub_s.mul ub_w
  obtain ⟨K₈, h8, k8⟩ := ub_s.mul (ub_w.mul ub_mm)
  obtain ⟨K₉, h9, k9⟩ := ub_s.mul (ub_w.mul (ub_mm.mul ub_mm))
  refine ⟨20 + K₁ + K₂ + K₃ + K₄ + K₅ + K₆ + K₇ + 2 * K₈ + K₉, by linarith, fun M hM P ℓ hP hℓ ↦ ?_⟩
  have hM0 : 0 < M := by linarith
  have hMi : 1 / M ≤ 1 / 8 := one_div_le_one_div_of_le (by norm_num) (by linarith)
  have hMi0 : 0 < 1 / M := by positivity
  have hs1 : |P.s| = 1 := by rcases hP.hs with h | h <;> simp [h]
  have hs2 : P.s ^ 2 = 1 := by rcases hP.hs with h | h <;> norm_num [h]
  have z0 := abs_le.1 hP.h₀
  have hsub : ∀ q ∈ sideN M ℓ, q ∈ S := fun q hq ↦
    ⟨abs_le.2 ⟨by linarith [hq.1.1], by linarith [hq.1.2]⟩, hq.2.le.trans hMi⟩
  have hne : ∀ q ∈ sideN M ℓ, P.ζ q ≠ 0 := fun q hq ↦ by linarith [ζ_ge hP (hsub q hq)]
  have hzi : |P.z₀⁻¹| ≤ 2 := by
    rw [abs_of_pos (inv_pos.2 (by linarith))]
    exact (inv_anti₀ (by norm_num) (by linarith : 1 / 2 ≤ P.z₀)).trans (by norm_num)
  refine ⟨fun q hq ↦ ?_, fun q hq ↦ ?_, fun q hq ↦ exact (hne q hq) hs2, fun q hq ↦ ?_,
    fun q hq ↦ ?_, fun q hq q' hq' ↦ ?_, fun x hx y v ↦ ?_, fun x _ ↦ contDiffAt_const,
    fun x _ ↦ by fun_prop, fun x _ ↦ ?_, fun x hx ↦ ?_, fun x _ ↦ ?_⟩
  · obtain ⟨c1, c2⟩ := contDiffAt_uw (hne q hq)
    change ContDiffAt ℝ 2 (fun q ↦ P.s * (P.u q ^ 2 * P.w q / 2) + P.k * q 1 + P.g₀) q
    fun_prop
  · obtain ⟨c1, c2⟩ := contDiffAt_uw (hne q hq)
    rw [contDiffAt_euclidean]
    refine Fin.forall_fin_two.2 ⟨?_, ?_⟩
    · change ContDiffAt ℝ 2 (fun q ↦ P.u q ^ 3 * P.w q ^ 2 / 3 + P.c₀ + P.c₂ * q 1) q
      fun_prop
    · change ContDiffAt ℝ 2 (fun q ↦ P.s * P.k * (P.u q ^ 2 * P.w q) - P.b * (P.u q ^ 3 *
        P.w q ^ 2) / 3 - P.z₁ * (P.u q ^ 4 * P.w q ^ 3) / 12 + P.k ^ 2 * q 1 + P.c₁ - P.c₂ * q 0) q
      fun_prop
  · rw [(hasFDerivAt_G (hne q hq)).fderiv]
    refine (norm_two_le _ _).trans ?_
    linarith [(k1 P hP).1 q (hsub q hq), (k2 P hP).1 q (hsub q hq)]
  · obtain ⟨d1, d2⟩ := hasFDerivAt_V (hne q hq)
    have d1' : HasFDerivAt (comps P.V 0) (P.v0x q • co 0 + P.v0y q • co 1) q := d1
    have d2' : HasFDerivAt (comps P.V 1) (P.v1x q • co 0 + P.v1y q • co 1) q := d2
    have hd : DifferentiableAt ℝ P.V q := by
      rw [differentiableAt_euclidean]
      exact Fin.forall_fin_two.2 ⟨d1.differentiableAt, d2.differentiableAt⟩
    refine ContinuousLinearMap.opNorm_le_bound _ hM0.le fun v ↦ ?_
    refine (vec_norm_le _).trans ?_
    rw [← fderiv_comps hd, ← fderiv_comps hd, d1'.fderiv, d2'.fderiv]
    have m1 := ContinuousLinearMap.le_of_opNorm_le _ (norm_two_le (P.v0x q) (P.v0y q)) v
    have m2 := ContinuousLinearMap.le_of_opNorm_le _ (norm_two_le (P.v1x q) (P.v1y q)) v
    rw [Real.norm_eq_abs] at m1 m2
    have m3 : (|P.v0x q| + |P.v0y q| + (|P.v1x q| + |P.v1y q|)) * ‖v‖ ≤ M * ‖v‖ := by
      refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
      linarith [(k3 P hP).1 q (hsub q hq), (k4 P hP).1 q (hsub q hq), (k5 P hP).1 q (hsub q hq),
        (k6 P hP).1 q (hsub q hq)]
    linarith
  · rw [(hasFDerivAt_grad (hne q hq)).fderiv, (hasFDerivAt_grad (hne q' hq')).fderiv]
    refine (norm_Hs_sub _ _ _ _ _ _).trans ?_
    have m1 := (k7 P hP).2 q (hsub q hq) q' (hsub q' hq')
    have m2 := (k8 P hP).2 q (hsub q hq) q' (hsub q' hq')
    have m3 := (k9 P hP).2 q (hsub q hq) q' (hsub q' hq')
    have m4 : (K₇ + 2 * K₈ + K₉) * ‖q - q'‖ ≤ M * ‖q - q'‖ :=
      mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)
    linarith
  · have hq : (!₂[x, 0] : ℝ²) ∈ sideN M ℓ := ⟨hx, by simpa using hM0⟩
    rw [(hasFDerivAt_grad (hne _ hq)).fderiv, Hs_apply]
    simp only [mm, u, w, ζ]
    simp
    ring
  · have e1 : |P.s * P.z₀⁻¹| ≤ 2 := by rwa [abs_mul, hs1, one_mul]
    refine ⟨e1.trans (by linarith), ?_, ?_⟩
    · rw [deriv_const, abs_zero]
      exact hM0.le
    · rw [show deriv (fun _ : ℝ ↦ P.s * P.z₀⁻¹) = fun _ ↦ 0 from funext fun x ↦ deriv_const x _,
        deriv_const, abs_zero]
      exact hM0.le
  · have e2 : |P.z₁ * P.z₀⁻¹| ≤ 2 := by
      rw [abs_mul]
      linarith [mul_le_mul hP.h₁ hzi (abs_nonneg _) zero_le_one]
    have e3 : |x - P.a| ≤ 4 := abs_le.2 ⟨by linarith [hx.1, hP.ha.2], by linarith [hx.2, hP.ha.1]⟩
    have e4 : deriv (fun x ↦ -(P.b + P.z₁ * ((x - P.a) * P.z₀⁻¹))) = fun _ ↦ -(P.z₁ * P.z₀⁻¹) :=
      funext fun x ↦ ((((((hasDerivAt_id' x).sub_const P.a).mul_const P.z₀⁻¹).const_mul
        P.z₁).const_add P.b).neg.congr_deriv (by ring)).deriv
    refine ⟨?_, ?_, ?_⟩
    · rw [abs_neg, show P.z₁ * ((x - P.a) * P.z₀⁻¹) = P.z₁ * P.z₀⁻¹ * (x - P.a) by ring]
      refine (abs_add_le _ _).trans ?_
      rw [abs_mul]
      linarith [mul_le_mul e2 e3 (abs_nonneg _) (by norm_num), hP.hb]
    · rw [e4, abs_neg]
      linarith
    · rw [e4, deriv_const, abs_zero]
      exact hM0.le
  · rw [abs_mul, hs1, one_mul, abs_of_pos (inv_pos.2 (by linarith))]
    have e1 : 1 / 2 ≤ P.z₀⁻¹ := by
      rw [← one_div]
      exact one_div_le_one_div_of_le (by linarith) (by linarith)
    nlinarith

end Seam

end Confinement
