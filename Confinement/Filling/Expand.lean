/-
Copyright (c) 2026 Sergio Conti, Francesco Maggi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sergio Conti, Francesco Maggi
-/
import Confinement.Filling.Side

/-!
# Exact pairs near a vertex

[CM], proof of Lemma 5.1: an exact pair is compared with its leading part at the end point `0` of
the side.
-/

open Set Metric Filter Topology
open scoped NNReal

namespace Confinement

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)

/-- Taylor's formula, for a function whose value and gradient vanish at `0`. -/
lemma taylor2 {f : ℝ² → ℝ} {ρ E : ℝ} (hf : ∀ z ∈ closedBall 0 ρ, ContDiffAt ℝ 2 f z)
    (h0 : f 0 = 0) (h1 : fderiv ℝ f 0 = 0)
    (hE : ∀ z ∈ closedBall 0 ρ, ‖fderiv ℝ (fderiv ℝ f) z‖ ≤ E) :
    ∀ z ∈ closedBall (0 : ℝ²) ρ, ‖fderiv ℝ f z‖ ≤ E * ‖z‖ ∧ |f z| ≤ E * ‖z‖ ^ 2 := by
  have hd : ∀ z ∈ closedBall (0 : ℝ²) ρ, ‖fderiv ℝ f z‖ ≤ E * ‖z‖ := fun z hz ↦ by
    have h2 : (0 : ℝ²) ∈ closedBall 0 ρ := mem_closedBall_self
      ((norm_nonneg _).trans (mem_closedBall_zero_iff.1 hz))
    have := (convex_closedBall (0 : ℝ²) ρ).norm_image_sub_le_of_norm_fderiv_le (𝕜 := ℝ)
      (fun w hw ↦ (((hf w hw).fderiv_right (m := 1) (by norm_num)).differentiableAt (by simp)))
      hE h2 hz
    simpa [h1] using this
  refine fun z hz ↦ ⟨hd z hz, ?_⟩
  have hz' := mem_closedBall_zero_iff.1 hz
  have hsub : closedBall (0 : ℝ²) ‖z‖ ⊆ closedBall 0 ρ := closedBall_subset_closedBall hz'
  have hE0 : 0 ≤ E := (norm_nonneg (fderiv ℝ (fderiv ℝ f) z)).trans (hE z hz)
  have := (convex_closedBall (0 : ℝ²) ‖z‖).norm_image_sub_le_of_norm_fderiv_le (𝕜 := ℝ) (f := f)
    (C := E * ‖z‖) (fun w hw ↦ (hf w (hsub hw)).differentiableAt (by simp))
    (fun w hw ↦ (hd w (hsub hw)).trans (by
      gcongr
      exact mem_closedBall_zero_iff.1 hw))
    (mem_closedBall_self (norm_nonneg _)) (mem_closedBall_zero_iff.2 le_rfl)
  rw [h0, sub_zero, sub_zero, Real.norm_eq_abs] at this
  exact this.trans (le_of_eq (by ring))

section

variable {M ℓ : ℝ} {g : ℝ² → ℝ} {V : ℝ² → ℝ²} {κ m : ℝ → ℝ} {q : ℝ²}

lemma isOpen_sideN (M ℓ : ℝ) : IsOpen (sideN M ℓ) := by
  have c0 : Continuous fun q : ℝ² ↦ q 0 := (co 0).continuous
  have c1 : Continuous fun q : ℝ² ↦ q 1 := (co 1).continuous
  exact ((isOpen_lt continuous_const c0).inter (isOpen_lt c0 continuous_const)).inter
    (isOpen_lt c1.abs continuous_const)

lemma e_apply (i j : Fin 2) : (e i : ℝ²) j = if i = j then 1 else 0 := by
  fin_cases i <;> fin_cases j <;> simp [e]

/-- The second derivatives of the vector field of an exact pair, [CM], (2.4). -/
theorem exact_hess (hg : ContDiffAt ℝ 2 g q) (hV : ContDiffAt ℝ 2 V q)
    (hE : ∀ᶠ y in 𝓝 q, ∀ d, qs g (comps V) y d = 0) (k : Fin 2) (u v : ℝ²) : fderiv ℝ
    (fderiv ℝ (comps V k)) q u v = 2 * fderiv ℝ g q (e k) * fderiv ℝ (fderiv ℝ g) q u v := by
  have hVk : ∀ k, ContDiffAt ℝ 2 (comps V k) q := fun k ↦
    (EuclideanSpace.proj k : ℝ² →L[ℝ] ℝ).contDiff.contDiffAt.comp q hV
  have sV : ∀ k u v, fderiv ℝ (fderiv ℝ (comps V k)) q u v =
      fderiv ℝ (fderiv ℝ (comps V k)) q v u := fun k u v ↦
    ((hVk k).isSymmSndFDerivAt (by simp)).eq u v
  have sg : ∀ u v, fderiv ℝ (fderiv ℝ g) q u v = fderiv ℝ (fderiv ℝ g) q v u := fun u v ↦
    (hg.isSymmSndFDerivAt (by simp)).eq u v
  have dV : ∀ k, HasFDerivAt (fderiv ℝ (comps V k)) (fderiv ℝ (fderiv ℝ (comps V k)) q) q :=
    fun k ↦ (((hVk k).fderiv_right (m := 1) (by norm_num)).differentiableAt (by simp)).hasFDerivAt
  have dg : HasFDerivAt (fderiv ℝ g) (fderiv ℝ (fderiv ℝ g) q) q :=
    ((hg.fderiv_right (m := 1) (by norm_num)).differentiableAt
      (by simp)).hasFDerivAt
  -- differentiate the equation `S = 0`
  have key : ∀ u d : ℝ², fderiv ℝ (fderiv ℝ (comps V 0)) q u d * d 0 +
      fderiv ℝ (fderiv ℝ (comps V 1)) q u d * d 1 =
      2 * fderiv ℝ g q d * fderiv ℝ (fderiv ℝ g) q u d := fun u d ↦ by
    have h1 := (((dV 0).clm_apply (hasFDerivAt_const d q)).mul_const (d 0)).add
      (((dV 1).clm_apply (hasFDerivAt_const d q)).mul_const (d 1))
    have h2 := (dg.clm_apply (hasFDerivAt_const d q)).pow 2
    have h3 : (fun y ↦ fderiv ℝ (comps V 0) y d * d 0 + fderiv ℝ (comps V 1) y d * d 1) =ᶠ[𝓝 q]
        fun y ↦ fderiv ℝ g y d ^ 2 := by
      filter_upwards [hE] with y hy
      have := hy d
      rw [qs] at this
      linarith
    have h4 := congrArg (fun T : ℝ² →L[ℝ] ℝ ↦ T u) (h1.unique (h2.congr_of_eventuallyEq h3))
    simp at h4
    linarith
  have k00 := key (e 0) (e 0)
  have k01 := key (e 0) (e 1)
  have k10 := key (e 1) (e 0)
  have k11 := key (e 1) (e 1)
  have k0s := key (e 0) (e 0 + e 1)
  have k1s := key (e 1) (e 0 + e 1)
  simp only [map_add, PiLp.add_apply, e_apply] at k00 k01 k10 k11 k0s k1s
  norm_num at k00 k01 k10 k11 k0s k1s
  have s0 := sV 0 (e 0) (e 1)
  have s1 := sV 1 (e 0) (e 1)
  have sg' := sg (e 0) (e 1)
  rw [sg'] at k01 k0s
  rw [s0] at k0s
  rw [s1] at k01 k0s
  have ent : ∀ i j, fderiv ℝ (fderiv ℝ (comps V k)) q (e i) (e j) =
      2 * fderiv ℝ g q (e k) * fderiv ℝ (fderiv ℝ g) q (e i) (e j) := fun i j ↦ by
    fin_cases k <;> fin_cases i <;> fin_cases j <;> simp only [Fin.zero_eta, Fin.mk_one] <;>
      first
      | linarith
      | (rw [s0, sg']; linarith)
      | (rw [s1, sg']; linarith)
  have hu : u = u 0 • (e 0 : ℝ²) + u 1 • e 1 := by ext j; fin_cases j <;> simp [e]
  have hv : v = v 0 • (e 0 : ℝ²) + v 1 • e 1 := by ext j; fin_cases j <;> simp [e]
  rw [hu, hv]
  simp only [map_add, map_smul, add_apply, smul_apply, smul_eq_mul, ent]
  ring

lemma Side.hess_V (S : Side M ℓ g V κ m) (hq : q ∈ sideN M ℓ) (k : Fin 2) (u v : ℝ²) :
    fderiv ℝ (fderiv ℝ (comps V k)) q u v = 2 * fderiv ℝ g q (e k) * fderiv ℝ (fderiv ℝ g) q u v :=
  exact_hess (S.smooth_g q hq) (S.smooth_V q hq)
    (Filter.eventually_of_mem ((isOpen_sideN M ℓ).mem_nhds hq) S.exact) k u v

/-- **The leading part of an exact pair at a vertex.** The curvature at the vertex is close to
`2 a`, and the kernel of the Hessian is close to the normal. -/
theorem Side.expand (S : Side M ℓ g V κ m) (hM : 1 ≤ M) (hℓ : 0 ≤ ℓ) {a μ : ℝ}
    (ha : |κ 0 - 2 * a| ≤ μ) (hm : |m 0| ≤ μ) (hq : ‖q‖ < 1 / M) {ε : ℝ} (hε : μ + M * ‖q‖ ≤ ε)
    (hε1 : ε ≤ 1) :
    |g q - g 0 - fderiv ℝ g 0 q - a * q 0 ^ 2| ≤ 5 * M * ε * ‖q‖ ^ 2 ∧
    ‖fderiv ℝ g q - fderiv ℝ g 0 - (2 * a * q 0) • co 0‖ ≤ 5 * M * ε * ‖q‖ ∧
    ∀ k, |V q k - V 0 k - fderiv ℝ V 0 q k - 2 * (g q - g 0 - fderiv ℝ g 0 q) *
      fderiv ℝ g 0 (e k) - (if k = 0 then 4 / 3 * a ^ 2 * q 0 ^ 3 else 0)| ≤
        90 * M ^ 2 * ε * ‖q‖ ^ 3 := by
  have hM0 : 0 < M := by linarith
  set ρ := ‖q‖ with hρ
  have hρ0 : 0 ≤ ρ := norm_nonneg _
  have hμ : 0 ≤ μ := (abs_nonneg _).trans ha
  have hε0 : 0 ≤ ε := le_trans (by positivity) hε
  have hin : ∀ z ∈ closedBall (0 : ℝ²) ρ, z ∈ sideN M ℓ := fun z hz ↦ by
    have h1 := mem_closedBall_zero_iff.1 hz
    have h2 := abs_le.1 ((abs_coord_le z 0).trans h1)
    have h3 := (abs_coord_le z 1).trans h1
    exact ⟨⟨by linarith, by linarith⟩, by linarith⟩
  have h0N : (0 : ℝ²) ∈ sideN M ℓ := hin 0 (mem_closedBall_self hρ0)
  have hqB : q ∈ closedBall (0 : ℝ²) ρ := mem_closedBall_zero_iff.2 le_rfl
  have h2a : |2 * a| ≤ 2 * M := by
    have h1 := (S.bd_κ 0 (by simpa using h0N.1)).1
    have h2 : 2 * a = κ 0 - (κ 0 - 2 * a) := by ring
    rw [h2]
    refine (abs_sub _ _).trans ?_
    have : μ ≤ 1 := by nlinarith
    linarith
  -- `κ` and `m` near the vertex
  have near : ∀ z ∈ closedBall (0 : ℝ²) ρ, |κ (z 0) - 2 * a| ≤ ε ∧ |m (z 0)| ≤ ε := fun z hz ↦ by
    have hz0 : |z 0| ≤ ρ := (abs_coord_le z 0).trans (mem_closedBall_zero_iff.1 hz)
    have hI : Convex ℝ (Ioo (-(1 / M)) (ℓ + 1 / M)) := convex_Ioo _ _
    have hzI := (hin z hz).1
    have h0I : (0 : ℝ) ∈ Ioo (-(1 / M)) (ℓ + 1 / M) := by simpa using h0N.1
    have l1 := hI.norm_image_sub_le_of_norm_deriv_le (f := κ) (C := M) (fun x hx ↦
        (S.smooth_κ x hx).differentiableAt (by simp)) (fun x hx ↦ (S.bd_κ x hx).2.1) h0I hzI
    have l2 := hI.norm_image_sub_le_of_norm_deriv_le (f := m) (C := M) (fun x hx ↦
        (S.smooth_m x hx).differentiableAt (by simp)) (fun x hx ↦ (S.bd_m x hx).2.1) h0I hzI
    rw [sub_zero, Real.norm_eq_abs, Real.norm_eq_abs] at l1 l2
    have l3 : M * |z 0| ≤ M * ρ := by gcongr
    constructor
    · rw [show κ (z 0) - 2 * a = (κ (z 0) - κ 0) + (κ 0 - 2 * a) by ring]
      exact (abs_add_le _ _).trans (by linarith)
    · rw [show m (z 0) = (m (z 0) - m 0) + m 0 by ring]
      exact (abs_add_le _ _).trans (by linarith)
  have hH : ∀ z ∈ closedBall (0 : ℝ²) ρ, ∀ u v : ℝ²,
      |fderiv ℝ (fderiv ℝ g) z u v - 2 * a * (u 0 * v 0)| ≤ 5 * M * ε * (‖u‖ * ‖v‖) :=
    fun z hz u v ↦ by
      have n1 := S.hess_near hM (hin z hz) u v
      obtain ⟨n2, n3⟩ := near z hz
      have n4 := (S.bd_κ _ (hin z hz).1).1
      have hz1 : M * |z 1| ≤ ε := by
        have h1 := (abs_coord_le z 1).trans (mem_closedBall_zero_iff.1 hz)
        have h2 : M * |z 1| ≤ M * ρ := by gcongr
        linarith
      have p : ∀ i j, |u i * v j| ≤ ‖u‖ * ‖v‖ := fun i j ↦ by
        rw [abs_mul]
        exact mul_le_mul (abs_coord_le u i) (abs_coord_le v j) (abs_nonneg _) (norm_nonneg _)
      have e1 : κ (z 0) * (u 0 + m (z 0) * u 1) * (v 0 + m (z 0) * v 1) - 2 * a * (u 0 * v 0) =
          (κ (z 0) - 2 * a) * (u 0 * v 0) + κ (z 0) * m (z 0) * (u 1 * v 0) +
          κ (z 0) * m (z 0) * (u 0 * v 1) + κ (z 0) * m (z 0) * m (z 0) * (u 1 * v 1) := by ring
      set X := ‖u‖ * ‖v‖
      have hX : 0 ≤ X := by positivity
      have t1 : |(κ (z 0) - 2 * a) * (u 0 * v 0)| ≤ ε * X := by
        rw [abs_mul]; gcongr; exact p 0 0
      have t2 : |κ (z 0) * m (z 0) * (u 1 * v 0)| ≤ M * ε * X := by
        rw [abs_mul, abs_mul]; gcongr; exact p 1 0
      have t3 : |κ (z 0) * m (z 0) * (u 0 * v 1)| ≤ M * ε * X := by
        rw [abs_mul, abs_mul]; gcongr; exact p 0 1
      have t4 : |κ (z 0) * m (z 0) * m (z 0) * (u 1 * v 1)| ≤ M * ε * 1 * X := by
        rw [abs_mul, abs_mul, abs_mul]; gcongr; exacts [n3.trans hε1, p 1 1]
      have t5 : M * |z 1| * X ≤ ε * X := by gcongr
      have t6 : ε * X ≤ M * ε * X := by
        have : 0 ≤ ε * X := by positivity
        nlinarith
      have e2 : fderiv ℝ (fderiv ℝ g) z u v - 2 * a * (u 0 * v 0) =
          (fderiv ℝ (fderiv ℝ g) z u v - κ (z 0) * (u 0 + m (z 0) * u 1) * (v 0 + m (z 0) * v 1)) +
          (κ (z 0) * (u 0 + m (z 0) * u 1) * (v 0 + m (z 0) * v 1) - 2 * a * (u 0 * v 0)) := by ring
      rw [e2, e1]
      rw [abs_le] at n1 t1 t2 t3 t4 ⊢
      constructor <;> linarith
  -- the scalar
  set φ : ℝ² → ℝ := fun z ↦ g z - g 0 - fderiv ℝ g 0 z - a * z 0 ^ 2 with hφ
  have hc0 : ContDiff ℝ 2 fun z : ℝ² ↦ z 0 := (co 0).contDiff
  have dg : ∀ z ∈ sideN M ℓ, HasFDerivAt g (fderiv ℝ g z) z := fun z hz ↦
    ((S.smooth_g z hz).differentiableAt (by simp)).hasFDerivAt
  have dφ : ∀ z ∈ sideN M ℓ, fderiv ℝ φ z = fderiv ℝ g z - fderiv ℝ g 0 - (2 * a * z 0) • co 0 :=
    fun z hz ↦ by
      have h1 := ((((dg z hz).sub_const (g 0)).sub (fderiv ℝ g 0).hasFDerivAt).sub
        (((hasFDerivAt_co 0 z).pow 2).const_mul a))
      have h2 : fderiv ℝ φ z = _ := h1.fderiv
      rw [h2]
      ext d
      simp
      ring
  have ddg : ∀ z ∈ sideN M ℓ, HasFDerivAt (fderiv ℝ g) (fderiv ℝ (fderiv ℝ g) z) z := fun z hz ↦
    (((S.smooth_g z hz).fderiv_right (m := 1) (by norm_num)).differentiableAt
      (by simp)).hasFDerivAt
  have ddφ : ∀ z ∈ sideN M ℓ, ∀ u v : ℝ², fderiv ℝ (fderiv ℝ φ) z u v =
      fderiv ℝ (fderiv ℝ g) z u v - 2 * a * (u 0 * v 0) := fun z hz u v ↦ by
    have h1 : fderiv ℝ φ =ᶠ[𝓝 z] fun z ↦ fderiv ℝ g z - fderiv ℝ g 0 - (2 * a * z 0) • co 0 := by
      filter_upwards [(isOpen_sideN M ℓ).mem_nhds hz] with w hw using dφ w hw
    have h2 := ((ddg z hz).sub_const (fderiv ℝ g 0)).sub
      (((hasFDerivAt_co 0 z).const_mul (2 * a)).smul_const (co 0))
    rw [(h2.congr_of_eventuallyEq h1).fderiv]
    simp
    ring
  have tφ := taylor2 (f := φ) (ρ := ρ) (E := 5 * M * ε) (fun z hz ↦
      ((((S.smooth_g z (hin z hz)).sub contDiffAt_const).sub
        (fderiv ℝ g 0).contDiff.contDiffAt).sub
          (contDiffAt_const.mul (hc0.contDiffAt.pow 2)))) (by simp [hφ])
    (by rw [dφ 0 h0N]; simp) fun z hz ↦ by
      refine ContinuousLinearMap.opNorm_le_bound₂ _ (by positivity) fun u v ↦ ?_
      rw [ddφ z (hin z hz), Real.norm_eq_abs, mul_assoc (5 * M * ε)]
      exact hH z hz u v
  obtain ⟨t1, t2⟩ := tφ q hqB
  refine ⟨t2, by rwa [dφ q (hin q hqB)] at t1, fun k ↦ ?_⟩
  -- the vector
  set pk := fderiv ℝ g 0 (e k) with hpk
  set b : ℝ := if k = 0 then 4 / 3 * a ^ 2 else 0 with hb
  set ψ : ℝ² → ℝ := fun z ↦ comps V k z - comps V k 0 - fderiv ℝ (comps V k) 0 z -
    2 * pk * (g z - g 0 - fderiv ℝ g 0 z) - b * z 0 ^ 3 with hψ
  have hVk : ∀ z ∈ sideN M ℓ, ContDiffAt ℝ 2 (comps V k) z := fun z hz ↦
    (EuclideanSpace.proj k : ℝ² →L[ℝ] ℝ).contDiff.contDiffAt.comp z (S.smooth_V z hz)
  have dψ : ∀ z ∈ sideN M ℓ, fderiv ℝ ψ z = fderiv ℝ (comps V k) z - fderiv ℝ (comps V k) 0 -
      (2 * pk) • (fderiv ℝ g z - fderiv ℝ g 0) - (3 * b * z 0 ^ 2) • co 0 := fun z hz ↦ by
    have h1 := (((((hVk z hz).differentiableAt (by simp)).hasFDerivAt.sub_const
      (comps V k 0)).sub (fderiv ℝ (comps V k) 0).hasFDerivAt).sub
      ((((dg z hz).sub_const (g 0)).sub (fderiv ℝ g 0).hasFDerivAt).const_mul (2 * pk))).sub
      (((hasFDerivAt_co 0 z).pow 3).const_mul b)
    have h2 : fderiv ℝ ψ z = _ := h1.fderiv
    rw [h2]
    ext d
    simp
    ring
  have ddψ : ∀ z ∈ sideN M ℓ, ∀ u v : ℝ², fderiv ℝ (fderiv ℝ ψ) z u v =
      2 * (fderiv ℝ g z (e k) - pk) * fderiv ℝ (fderiv ℝ g) z u v -
        6 * b * z 0 * (u 0 * v 0) := fun z hz u v ↦ by
    have h1 : fderiv ℝ ψ =ᶠ[𝓝 z] fun z ↦ fderiv ℝ (comps V k) z - fderiv ℝ (comps V k) 0 -
        (2 * pk) • (fderiv ℝ g z - fderiv ℝ g 0) - (3 * b * z 0 ^ 2) • co 0 := by
      filter_upwards [(isOpen_sideN M ℓ).mem_nhds hz] with w hw using dψ w hw
    have h3 : HasFDerivAt (fderiv ℝ (comps V k)) (fderiv ℝ (fderiv ℝ (comps V k)) z) z :=
      (((hVk z hz).fderiv_right (m := 1) (by norm_num)).differentiableAt (by simp)).hasFDerivAt
    have h2 := ((h3.sub_const (fderiv ℝ (comps V k) 0)).sub
      (((ddg z hz).sub_const (fderiv ℝ g 0)).const_smul (2 * pk))).sub
      ((((hasFDerivAt_co 0 z).pow 2).const_mul (3 * b)).smul_const (co 0))
    rw [(h2.congr_of_eventuallyEq h1).fderiv]
    have h4 := S.hess_V hz k u v
    simp only [Fin.isValue, Nat.add_one_sub_one, pow_one, nsmul_eq_mul, Nat.cast_ofNat, sub_apply,
      smul_apply, ContinuousLinearMap.smulRight_apply, PiLp.proj_apply, smul_eq_mul]
    rw [h4]
    ring
  have hψE : ∀ z ∈ closedBall (0 : ℝ²) ρ, ‖fderiv ℝ (fderiv ℝ ψ) z‖ ≤ 90 * M ^ 2 * ε * ρ :=
    fun z hz ↦ by
      refine ContinuousLinearMap.opNorm_le_bound₂ _ (by positivity) fun u v ↦ ?_
      rw [ddψ z (hin z hz), Real.norm_eq_abs]
      have hzρ := mem_closedBall_zero_iff.1 hz
      have hz0 : |z 0| ≤ ρ := (abs_coord_le z 0).trans hzρ
      have g1 : |fderiv ℝ g z (e k) - pk - 2 * a * z 0 * (if k = 0 then 1 else 0)| ≤
          5 * M * ε * ρ := by
        have h1 := (tφ z hz).1
        rw [dφ z (hin z hz)] at h1
        have h2 := ContinuousLinearMap.le_of_opNorm_le _ h1 (e k)
        have h3 : ‖(e k : ℝ²)‖ = 1 := by simp [e]
        rw [h3, mul_one] at h2
        have h4 : (fderiv ℝ g z - fderiv ℝ g 0 - (2 * a * z 0) • co 0) (e k) =
            fderiv ℝ g z (e k) - pk - 2 * a * z 0 * (if k = 0 then 1 else 0) := by
          have h5 : co 0 (e k) = if k = 0 then 1 else 0 := by fin_cases k <;> simp [e]
          simp only [sub_apply, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, h5, hpk]
        rw [h4, Real.norm_eq_abs] at h2
        exact h2.trans (by gcongr)
      have g2 := hH z hz u v
      have g3 : |u 0 * v 0| ≤ ‖u‖ * ‖v‖ := by
        rw [abs_mul]
        exact mul_le_mul (abs_coord_le u 0) (abs_coord_le v 0) (abs_nonneg _) (norm_nonneg _)
      rw [mul_assoc (90 * M ^ 2 * ε * ρ)]
      set X := ‖u‖ * ‖v‖
      have hX : 0 ≤ X := by positivity
      set H := fderiv ℝ (fderiv ℝ g) z u v
      set γ := fderiv ℝ g z (e k) - pk
      set i : ℝ := if k = 0 then 1 else 0 with hi
      have hi1 : |i| ≤ 1 := by rw [hi]; split_ifs <;> simp
      have hbi : 6 * b = 2 * (2 * a * i) * (2 * a) := by
        rw [hb, hi]; split_ifs <;> ring
      set A := 2 * a * z 0 * i with hA
      have hA1 : |A| ≤ 2 * M * ρ := by
        rw [hA, abs_mul, abs_mul]
        calc _ ≤ 2 * M * ρ * 1 := by gcongr
          _ = _ := by ring
      have e1 : 2 * γ * H - 6 * b * z 0 * (u 0 * v 0) =
          2 * ((γ - A) * (H - 2 * a * (u 0 * v 0)) + (γ - A) * (2 * a * (u 0 * v 0)) +
            A * (H - 2 * a * (u 0 * v 0))) := by
        rw [hbi, hA]; ring
      rw [e1, abs_mul, abs_two]
      have s1 : |(γ - A) * (H - 2 * a * (u 0 * v 0))| ≤ 5 * M * ε * ρ * (5 * M * 1 * X) := by
        rw [abs_mul]
        gcongr
        exact g2.trans (by gcongr)
      have s2 : |(γ - A) * (2 * a * (u 0 * v 0))| ≤ 5 * M * ε * ρ * (2 * M * X) := by
        rw [abs_mul, abs_mul (2 * a)]
        gcongr
      have s3 : |A * (H - 2 * a * (u 0 * v 0))| ≤ 2 * M * ρ * (5 * M * ε * X) := by
        rw [abs_mul]
        gcongr
      have s4 := abs_add_three ((γ - A) * (H - 2 * a * (u 0 * v 0)))
        ((γ - A) * (2 * a * (u 0 * v 0))) (A * (H - 2 * a * (u 0 * v 0)))
      calc _ ≤ 2 * (5 * M * ε * ρ * (5 * M * 1 * X) + 5 * M * ε * ρ * (2 * M * X) +
            2 * M * ρ * (5 * M * ε * X)) := by linarith
        _ = _ := by ring
  have t3 := (taylor2 (f := ψ) (ρ := ρ) (fun z hz ↦
      ((((hVk z (hin z hz)).sub contDiffAt_const).sub
        (fderiv ℝ (comps V k) 0).contDiff.contDiffAt).sub (contDiffAt_const.mul
        (((S.smooth_g z (hin z hz)).sub contDiffAt_const).sub
          (fderiv ℝ g 0).contDiff.contDiffAt))).sub (contDiffAt_const.mul (hc0.contDiffAt.pow 3)))
    (by simp [hψ]) (by rw [dψ 0 h0N]; simp) hψE q hqB).2
  have h5 : fderiv ℝ (comps V k) 0 q = fderiv ℝ V 0 q k :=
    fderiv_comps ((S.smooth_V 0 h0N).differentiableAt (by simp)) k q
  have e3 : ψ q = V q k - V 0 k - fderiv ℝ V 0 q k - 2 * (g q - g 0 - fderiv ℝ g 0 q) * pk -
      (if k = 0 then 4 / 3 * a ^ 2 * q 0 ^ 3 else 0) := by
    simp only [hψ, h5, comps, hb]
    split_ifs <;> ring
  rw [e3] at t3
  exact t3.trans (le_of_eq (by ring))

end

end Confinement
