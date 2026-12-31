/-
Copyright (c) 2026 Sergio Conti, Francesco Maggi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sergio Conti, Francesco Maggi
-/
import Confinement.Regions.Centered

/-!
# The given pair in the centered gauge

[CM], Section 3.2, proof of (3.4). In a ball around `x ∈ Ω` with radius `t β(x) / A`, with
`t ≤ 1/4`, the pair `(F, V)` has bounded gradients in the gauge of `x` (`Admissible.cen`): the
gradient of the scalar is at most `C β(x)`, the one of the vector is at most `C β(x)²`, with a
constant which depends on `Cδ`. The symmetric part is given by the defect. The derivatives of the
skew part are linear combinations of the derivatives of the symmetric part, which are bounded by
(3.1), and its value at one point is the infinitesimal rotation in the definition of the gauge.
-/

open Set Metric Filter Topology
open scoped RealInnerProductSpace ContDiff

namespace Confinement

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)

open GFrame (J inner_two)

variable {δ Cδ : ℝ} {F : ℝ² → ℝ} {V : ℝ² → ℝ²} {R : Region}

/-- **The derivatives of the skew part**, at a point of `Ω`. -/
lemma Admissible.skew_deriv (h : Admissible δ Cδ F V R) {z : ℝ²} (hz : z ∈ R.Ω) (p : ℝ²) :
    let f := fun y ↦ fderiv ℝ V y (e 0) 1 - 2 * fderiv ℝ F y (e 0) * p 1
    DifferentiableAt ℝ f z ∧
    |fderiv ℝ f z (e 0)| ≤ 3 * (Cδ * R.β z * R.A) + 2 * R.A * |fderiv ℝ F z (e 1) - p 1| ∧
    |fderiv ℝ f z (e 1)| ≤ Cδ * R.β z * R.A + 2 * R.A * |fderiv ℝ F z (e 1) - p 1| := by
  intro f
  have hO := h.isOpen.mem_nhds hz
  have cF : ContDiffAt ℝ 2 F z := (h.smooth_F.contDiffAt hO).of_le (by norm_cast)
  have cV : ContDiffAt ℝ 2 V z := (h.smooth_V.contDiffAt hO).of_le (by norm_cast)
  have hVk : ∀ k, ContDiffAt ℝ 2 (comps V k) z :=
    fun k ↦ (EuclideanSpace.proj k : ℝ² →L[ℝ] ℝ).contDiff.contDiffAt.comp z cV
  have sV :
      ∀ k u v, fderiv ℝ (fderiv ℝ (comps V k)) z u v = fderiv ℝ (fderiv ℝ (comps V k)) z v u :=
    fun k u v ↦ ((hVk k).isSymmSndFDerivAt (by simp)).eq u v
  have sF : ∀ u v, fderiv ℝ (fderiv ℝ F) z u v = fderiv ℝ (fderiv ℝ F) z v u :=
    fun u v ↦ (cF.isSymmSndFDerivAt (by simp)).eq u v
  have dV : ∀ k v, HasFDerivAt (fun y ↦ fderiv ℝ (comps V k) y v)
      ((fderiv ℝ (fderiv ℝ (comps V k)) z).flip v) z := fun k v ↦ by
    have h1 := (((hVk k).fderiv_right (m := 1) (by norm_num)).differentiableAt
        (by simp)).hasFDerivAt.clm_apply (hasFDerivAt_const v z)
    refine h1.congr_fderiv ?_
    ext u
    simp
  have dF : ∀ v, HasFDerivAt (fun y ↦ fderiv ℝ F y v) ((fderiv ℝ (fderiv ℝ F) z).flip v) z :=
    fun v ↦ by
    have h1 := ((cF.fderiv_right (m := 1) (by norm_num)).differentiableAt
        (by simp)).hasFDerivAt.clm_apply (hasFDerivAt_const v z)
    refine h1.congr_fderiv ?_
    ext u
    simp
  have ev : ∀ᶠ y in 𝓝 z, ∀ j d, fderiv ℝ V y d j = fderiv ℝ (comps V j) y d := by
    filter_upwards [hO] with y hy j d
    exact (fderiv_comps (h.differentiableAt_V hy) j d).symm
  -- the derivatives of the defect
  have dS : ∀ i j, HasFDerivAt (fun y ↦ defect F V y i j) ((1 / 2 : ℝ) •
      ((fderiv ℝ (fderiv ℝ (comps V j)) z).flip (e i) + (fderiv ℝ (fderiv ℝ (comps V i)) z).flip
      (e j)) - (fderiv ℝ F z (e i) • (fderiv ℝ (fderiv ℝ F) z).flip (e j) +
      fderiv ℝ F z (e j) • (fderiv ℝ (fderiv ℝ F) z).flip (e i))) z := fun i j ↦ by
    have h1 :=
      (((dV j (e i)).add (dV i (e j))).const_smul (1 / 2 : ℝ)).sub ((dF (e i)).mul (dF (e j)))
    refine h1.congr_of_eventuallyEq ?_
    filter_upwards [ev] with y hy
    simp only [defect, hy, Pi.smul_apply, Pi.sub_apply, Pi.add_apply, Pi.mul_apply, smul_eq_mul]
    ring
  have bS : ∀ i j k, |fderiv ℝ (fun y ↦ defect F V y i j) z (e k)| ≤ Cδ * R.β z * R.A :=
    fun i j k ↦ by
    have h1 :=
      (fderiv ℝ (fun y ↦ defect F V y i j) z).le_of_opNorm_le (h.fderiv_defect_le z hz i j) (e k)
    rwa [Real.norm_eq_abs, show ‖(e k : ℝ²)‖ = 1 by simp [e], mul_one] at h1
  have bF : ∀ i j, |fderiv ℝ (fderiv ℝ F) z (e j) (e i)| ≤ R.A := fun i j ↦ by
    have h1 := (abs_le_frob _ i j).trans (h.hess_le z hz)
    rw [hess, (dF (e i)).fderiv] at h1
    exact h1
  have df : HasFDerivAt f ((fderiv ℝ (fderiv ℝ (comps V 1)) z).flip (e 0) -
      (2 * p 1) • (fderiv ℝ (fderiv ℝ F) z).flip (e 0)) z := by
    refine ((dV 1 (e 0)).sub ((dF (e 0)).const_smul (2 * p 1))).congr_of_eventuallyEq ?_
    filter_upwards [ev] with y hy
    simp only [f, hy, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    ring
  refine ⟨df.differentiableAt, ?_, ?_⟩
  · have h1 := bS 0 1 0
    have h2 := bS 0 0 1
    rw [(dS _ _).fderiv] at h1 h2
    rw [df.fderiv]
    simp only [sub_apply, add_apply, smul_apply, ContinuousLinearMap.flip_apply, smul_eq_mul]
      at h1 h2 ⊢
    have h3 := bF 0 0
    rw [sV 0 (e 1) (e 0), sF (e 1) (e 0)] at h2
    obtain ⟨X, hX⟩ : ∃ X, X = 1 / 2 * (fderiv ℝ (fderiv ℝ (comps V 1)) z (e 0) (e 0) +
        fderiv ℝ (fderiv ℝ (comps V 0)) z (e 0) (e 1)) - (fderiv ℝ F z (e 0) * fderiv ℝ (fderiv ℝ F)
        z (e 0) (e 1) + fderiv ℝ F z (e 1) * fderiv ℝ (fderiv ℝ F) z (e 0) (e 0)) := ⟨_, rfl⟩
    obtain ⟨Y, hY⟩ : ∃ Y, Y = 1 / 2 * (fderiv ℝ (fderiv ℝ (comps V 0)) z (e 0) (e 1) +
        fderiv ℝ (fderiv ℝ (comps V 0)) z (e 0) (e 1)) - (fderiv ℝ F z (e 0) * fderiv ℝ (fderiv ℝ F)
        z (e 0) (e 1) + fderiv ℝ F z (e 0) * fderiv ℝ (fderiv ℝ F) z (e 0) (e 1)) := ⟨_, rfl⟩
    rw [← hX] at h1
    rw [← hY] at h2
    have e1 : fderiv ℝ (fderiv ℝ (comps V 1)) z (e 0) (e 0) -
        2 * p 1 * fderiv ℝ (fderiv ℝ F) z (e 0) (e 0) =
        2 * X - Y + 2 * (fderiv ℝ (fderiv ℝ F) z (e 0) (e 0) * (fderiv ℝ F z (e 1) - p 1)) := by
      rw [hX, hY]
      ring
    rw [e1]
    have h4 : |fderiv ℝ (fderiv ℝ F) z (e 0) (e 0) * (fderiv ℝ F z (e 1) - p 1)| ≤
        R.A * |fderiv ℝ F z (e 1) - p 1| := by
      rw [abs_mul]
      gcongr
    rw [abs_le] at h1 h2 h4 ⊢
    constructor <;> linarith
  · have h1 := bS 1 1 0
    rw [(dS _ _).fderiv] at h1
    rw [df.fderiv]
    simp only [sub_apply, add_apply, smul_apply, ContinuousLinearMap.flip_apply, smul_eq_mul]
      at h1 ⊢
    have h3 := bF 1 0
    rw [sV 1 (e 1) (e 0), sF (e 1) (e 0)]
    obtain ⟨X, hX⟩ : ∃ X, X = 1 / 2 * (fderiv ℝ (fderiv ℝ (comps V 1)) z (e 0) (e 1) +
        fderiv ℝ (fderiv ℝ (comps V 1)) z (e 0) (e 1)) - (fderiv ℝ F z (e 1) * fderiv ℝ (fderiv ℝ F)
        z (e 0) (e 1) + fderiv ℝ F z (e 1) * fderiv ℝ (fderiv ℝ F) z (e 0) (e 1)) := ⟨_, rfl⟩
    rw [← hX] at h1
    have e1 : fderiv ℝ (fderiv ℝ (comps V 1)) z (e 0) (e 1) -
        2 * p 1 * fderiv ℝ (fderiv ℝ F) z (e 0) (e 1) =
        X + 2 * (fderiv ℝ (fderiv ℝ F) z (e 0) (e 1) * (fderiv ℝ F z (e 1) - p 1)) := by
      rw [hX]
      ring
    rw [e1]
    have h4 : |fderiv ℝ (fderiv ℝ F) z (e 0) (e 1) * (fderiv ℝ F z (e 1) - p 1)| ≤
        R.A * |fderiv ℝ F z (e 1) - p 1| := by
      rw [abs_mul]
      gcongr
    rw [abs_le] at h1 h4 ⊢
    constructor <;> linarith

/-- The rotation by a right angle, as a linear map. -/
noncomputable def JL : ℝ² →L[ℝ] ℝ² := (co 0).smulRight (e 1) - (co 1).smulRight (e 0)

lemma JL_apply (d : ℝ²) : JL d = J d := by
  ext i
  revert i
  refine Fin.forall_fin_two.2 ⟨?_, ?_⟩ <;> simp [JL, J, e, co]

/-- **The gradients in the gauge of `x`.** -/
theorem Admissible.grad_near (h : Admissible δ Cδ F V R) (hδ1 : δ ≤ 1) {x : ℝ²} (hx : x ∈ R.Ω)
    {t : ℝ} (ht : 0 < t) (ht4 : t ≤ 1 / 4) {z : ℝ²} (hz : z ∈ closedBall x (t * (R.β x / R.A)))
    (d : ℝ²) : ‖fderiv ℝ V z d - (2 * fderiv ℝ F z d) • dvec F x + ⟪dvec F x, d⟫ • dvec F x -
    crot F V x (R.β x) (t * (R.β x / R.A)) • J d‖ ≤ (20 + 5 * Cδ) * R.β x ^ 2 * ‖d‖ := by
  have hA := h.A_pos
  have hD := h.β_pos x hx
  obtain ⟨D, hD'⟩ : ∃ D, D = R.β x := ⟨_, rfl⟩
  obtain ⟨ρ, hρ⟩ : ∃ ρ, ρ = t * (R.β x / R.A) := ⟨_, rfl⟩
  obtain ⟨p, hp⟩ : ∃ p, p = dvec F x := ⟨_, rfl⟩
  have hρ0 : 0 < ρ := by rw [hρ]; positivity
  have hρA : R.A * ρ ≤ D / 4 := by
    have : R.A * ρ = t * D := by rw [hρ, hD']; field_simp
    rw [this]
    nlinarith
  have hs := h.ball_subset hx (t := t) (by linarith)
  have hC : 0 ≤ Cδ := by
    have h1 := (norm_nonneg _).trans (h.fderiv_defect_le x hx 0 0)
    by_contra hc
    have : Cδ * R.β x * R.A < 0 := mul_neg_of_neg_of_pos (mul_neg_of_neg_of_pos (not_le.1 hc) hD) hA
    linarith
  -- the scalar
  have pe : ∀ i, p i = fderiv ℝ F x (e i) := by
    rw [hp]
    exact Fin.forall_fin_two.2 ⟨by simp [Confinement.dvec], by simp [Confinement.dvec]⟩
  have b1 : ∀ y ∈ closedBall x ρ,
      (∀ i, |fderiv ℝ F y (e i) - p i| ≤ D) ∧ 0 ≤ R.β y ∧ R.β y ≤ 5 / 4 * D := fun y hy ↦ by
    rw [hρ] at hy
    refine ⟨fun i ↦ ?_, (h.β_pos y (hs hy)).le, ?_⟩
    · have h1 :=
        (fderiv ℝ F y - fderiv ℝ F x).le_of_opNorm_le (h.fderiv_near hx (by linarith) hy) (e i)
      rw [sub_apply, Real.norm_eq_abs, show ‖(e i : ℝ²)‖ = 1 by simp [e], mul_one] at h1
      rw [pe]
      refine h1.trans ?_
      rw [← hD']
      nlinarith
    · have h1 := (abs_le.1 (h.near hy)).2
      rw [← hD'] at h1
      nlinarith
  -- the skew part
  obtain ⟨f, hf⟩ :
      ∃ f : ℝ² → ℝ, f = fun y ↦ fderiv ℝ V y (e 0) 1 - 2 * fderiv ℝ F y (e 0) * p 1 := ⟨_, rfl⟩
  have b2 : ∀ y ∈ closedBall x ρ,
      DifferentiableAt ℝ f y ∧ ‖fderiv ℝ f y‖ ≤ (5 * Cδ + 4) * D * R.A := fun y hy ↦ by
    obtain ⟨c1, c2, c3⟩ := h.skew_deriv (hs (hρ ▸ hy)) p
    rw [← hf] at c1 c2 c3
    obtain ⟨a1, a2, a3⟩ := b1 y hy
    refine ⟨c1, (clm_norm_le _).trans ?_⟩
    have h1 : Cδ * R.β y * R.A ≤ Cδ * (5 / 4 * D) * R.A := by gcongr
    have h2 : 2 * R.A * |fderiv ℝ F y (e 1) - p 1| ≤ 2 * R.A * D := by
      have := a1 1
      gcongr
    linarith
  have b3 : ∀ y ∈ closedBall x ρ, ∀ y' ∈ closedBall x ρ, |f y - f y'| ≤ (5 * Cδ + 4) / 2 * D ^ 2 :=
    fun y hy y' hy' ↦ by
    have h1 := seg_le (Ω := closedBall x ρ) (fun y hy ↦ (b2 y hy).1) (fun y hy ↦ (b2 y hy).2)
        ((convex_closedBall x ρ).segment_subset hy hy')
    have h2 : ‖y - y'‖ ≤ 2 * ρ := by
      rw [← dist_eq_norm]
      linarith [dist_triangle_right y y' x, mem_closedBall.1 hy, mem_closedBall.1 hy']
    have hD0 : 0 < D := hD' ▸ hD
    calc _ ≤ (5 * Cδ + 4) * D * R.A * (2 * ρ) := h1.trans (by gcongr)
      _ = (5 * Cδ + 4) * D * 2 * (R.A * ρ) := by ring
      _ ≤ (5 * Cδ + 4) * D * 2 * (D / 4) := by gcongr
      _ = _ := by ring
  -- the rotation is the skew part at one point
  obtain ⟨w, hw⟩ : ∃ w, w = crot F V x (R.β x) (t * (R.β x / R.A)) := ⟨_, rfl⟩
  have b4 : ∃ y ∈ closedBall x ρ, w = f y + p 0 * p 1 := by
    obtain ⟨l, hl⟩ : ∃ l : ℝ → ℝ², l = fun s ↦ x + s • e 0 := ⟨_, rfl⟩
    have l1 : ∀ s ∈ Icc 0 ρ, l s ∈ closedBall x ρ := fun s hs' ↦ by
      rw [hl, mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_smul,
        show ‖(e 0 : ℝ²)‖ = 1 by simp [e], mul_one, Real.norm_of_nonneg hs'.1]
      exact hs'.2
    have l2 : ∀ s, HasDerivAt l (e 0) s := fun s ↦ by
      rw [hl]
      simpa using ((hasDerivAt_id s).smul_const (e 0 : ℝ²)).const_add x
    have l3 : ∀ s ∈ Icc 0 ρ, HasDerivAt (fun s ↦ V (l s) 1 - 2 * (F (l s) - F x) * p 1 +
        s * (p 0 * p 1)) (f (l s) + p 0 * p 1) s := fun s hs' ↦ by
      have hO := hs (hρ ▸ l1 s hs')
      have d1 := (h.differentiableAt_V hO).hasFDerivAt.comp_hasDerivAt s (l2 s)
      have d2 := (h.differentiableAt_F hO).hasFDerivAt.comp_hasDerivAt s (l2 s)
      have d3 := (co 1).hasFDerivAt.comp_hasDerivAt s d1
      have d4 := ((d3.sub (((d2.sub_const (F x)).const_mul 2).mul_const (p 1))).add
          ((hasDerivAt_id s).mul_const (p 0 * p 1)))
      rw [hf]
      refine d4.congr_deriv ?_
      simp [co]
    obtain ⟨s, s1, s2⟩ :=
      exists_hasDerivAt_eq_slope _ _ hρ0 (fun s hs' ↦ (l3 s hs').continuousAt.continuousWithinAt)
        (fun s hs' ↦ l3 s (Ioo_subset_Icc_self hs'))
    refine ⟨l s, l1 s (Ioo_subset_Icc_self s1), ?_⟩
    rw [s2, hw, crot, ← hρ, ← hD']
    have e1 : l ρ = !₂[x 0 + ρ, x 1] := by
      rw [hl]
      ext i
      revert i
      refine Fin.forall_fin_two.2 ⟨?_, ?_⟩ <;> simp [e]
    have e2 : l 0 = x := by simp [hl]
    rw [e2, ← e1, sub_zero]
    have e3 : (l ρ - x) 0 = ρ ∧ (l ρ - x) 1 = 0 := by rw [e1]; simp
    have e4 : ⟪p, l ρ - x⟫ = p 0 * ρ := by rw [inner_two, e3.1, e3.2]; ring
    congr 1
    simp only [cfield, ← hp, e4, sub_self, inner_zero_right, PiLp.sub_apply, PiLp.add_apply,
      PiLp.smul_apply, PiLp.zero_apply, smul_eq_mul]
    have e5 := e3.2
    rw [PiLp.sub_apply] at e5
    rw [e5]
    ring
  -- the entries
  rw [← hρ] at hz
  obtain ⟨y₀, y1, y2⟩ := b4
  obtain ⟨a1, a2, a3⟩ := b1 z hz
  have a4 := b3 z hz y₀ y1
  have hzO := hs (hρ ▸ hz)
  have hD0 : 0 < D := hD' ▸ hD
  have s1 : ∀ i j, |defect F V z i j - if i = j then R.β z ^ 2 else 0| ≤ 2 * D ^ 2 := fun i j ↦ by
    refine ((abs_le_frob (fun i j ↦ defect F V z i j - if i = j then R.β z ^ 2 else 0) i j).trans
      (h.defect_le z hzO)).trans ?_
    have h1 : δ * R.β z ^ 2 ≤ 1 * R.β z ^ 2 := by gcongr
    have h2 : R.β z ^ 2 ≤ (5 / 4 * D) ^ 2 := by gcongr
    nlinarith
  have s2 : ∀ i j, |(fderiv ℝ F z (e i) - p i) * (fderiv ℝ F z (e j) - p j)| ≤ D ^ 2 := fun i j ↦ by
    rw [abs_mul, sq]
    exact mul_le_mul (a1 i) (a1 j) (abs_nonneg _) hD0.le
  have h2 : R.β z ^ 2 ≤ 2 * D ^ 2 := by
    have : R.β z ^ 2 ≤ (5 / 4 * D) ^ 2 := by gcongr
    nlinarith
  have h2' := sq_nonneg (R.β z)
  rw [← hw, ← hp, ← hD']
  obtain ⟨T, hT⟩ : ∃ T : Fin 2 → Fin 2 → ℝ,
      T = fun i k ↦ fderiv ℝ V z (e k) i - 2 * fderiv ℝ F z (e k) * p i + p k * p i := ⟨_, rfl⟩
  have t00 : ∀ i, |T i i| ≤ 5 * D ^ 2 := fun i ↦ by
    have e1 : T i i = (defect F V z i i - R.β z ^ 2) + R.β z ^ 2 +
        (fderiv ℝ F z (e i) - p i) * (fderiv ℝ F z (e i) - p i) := by
      rw [hT]
      simp only [defect]
      ring
    have k1 := s1 i i
    have k2 := s2 i i
    rw [ite_eq_left rfl] at k1
    rw [e1]
    rw [abs_le] at k1 k2 ⊢
    constructor <;> linarith
  have t10 : |T 1 0 - w| ≤ (5 * Cδ + 4) / 2 * D ^ 2 := by
    have e1 : T 1 0 - w = f z - f y₀ := by
      rw [hT, y2, hf]
      ring
    rw [e1]
    exact a4
  have t01 : |T 0 1 + w| ≤ (6 + (5 * Cδ + 4) / 2) * D ^ 2 := by
    have e1 : T 0 1 + w = 2 * defect F V z 0 1 +
        2 * ((fderiv ℝ F z (e 0) - p 0) * (fderiv ℝ F z (e 1) - p 1)) - (T 1 0 - w) := by
      rw [hT]
      simp only [defect]
      ring
    have k1 := s1 0 1
    have k2 := s2 0 1
    rw [ite_eq_right (by decide), sub_zero] at k1
    rw [e1]
    rw [abs_le] at k1 k2 t10 ⊢
    constructor <;> linarith
  have hd0 := PiLp.norm_apply_le d 0
  have hd1 := PiLp.norm_apply_le d 1
  rw [Real.norm_eq_abs] at hd0 hd1
  have dd : d = d 0 • (e 0 : ℝ²) + d 1 • e 1 := by ext j; fin_cases j <;> simp [e]
  have eV : ∀ i, fderiv ℝ V z d i = d 0 * fderiv ℝ V z (e 0) i + d 1 * fderiv ℝ V z (e 1) i :=
    fun i ↦ by
    conv_lhs => rw [dd]
    simp
  have eF : fderiv ℝ F z d = d 0 * fderiv ℝ F z (e 0) + d 1 * fderiv ℝ F z (e 1) := clm_expand _ _
  refine (vec_norm_le _).trans ?_
  have c0 : (fderiv ℝ V z d - (2 * fderiv ℝ F z d) • p + ⟪p, d⟫ • p - w • J d) 0 =
      d 0 * T 0 0 + d 1 * (T 0 1 + w) := by
    simp only [inner_two, PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, eV, eF, hT,
      J, Matrix.cons_val_zero]
    ring
  have c1 : (fderiv ℝ V z d - (2 * fderiv ℝ F z d) • p + ⟪p, d⟫ • p - w • J d) 1 =
      d 0 * (T 1 0 - w) + d 1 * T 1 1 := by
    simp only [inner_two, PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, eV, eF, hT,
      J, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    ring
  rw [c0, c1]
  have m : ∀ {a b c : ℝ}, |a| ≤ ‖d‖ → |b| ≤ c → |a * b| ≤ ‖d‖ * c := fun h1 h2 ↦ by
    rw [abs_mul]
    exact mul_le_mul h1 h2 (abs_nonneg _) (norm_nonneg _)
  have m1 := m hd0 (t00 0)
  have m2 := m hd1 t01
  have m3 := m hd0 t10
  have m4 := m hd1 (t00 1)
  have m5 := abs_add_le (d 0 * T 0 0) (d 1 * (T 0 1 + w))
  have m6 := abs_add_le (d 0 * (T 1 0 - w)) (d 1 * T 1 1)
  linarith

/-- **The given pair is bounded in the gauge of `x`**, in a ball around `x`. -/
theorem Admissible.cen (h : Admissible δ Cδ F V R) (hδ1 : δ ≤ 1) {x : ℝ²}
    (hx : x ∈ R.Ω) {t : ℝ} (ht : 0 < t) (ht4 : t ≤ 1 / 4) {z z' : ℝ²}
    (hz : z ∈ closedBall x (t * (R.β x / R.A))) (hz' : z' ∈ closedBall x (t * (R.β x / R.A))) :
    Cen (dvec F x) (crot F V x (R.β x) (t * (R.β x / R.A))) ((20 + 5 * |Cδ|) * R.β x) F V z z' := by
  have hD := h.β_pos x hx
  have hs := h.ball_subset hx (t := t) (by linarith)
  obtain ⟨p, hp⟩ : ∃ p, p = dvec F x := ⟨_, rfl⟩
  obtain ⟨w, hw⟩ : ∃ w, w = crot F V x (R.β x) (t * (R.β x / R.A)) := ⟨_, rfl⟩
  have hc := convex_closedBall x (t * (R.β x / R.A))
  have h0 := abs_nonneg Cδ
  have h1 := le_abs_self Cδ
  rw [← hp, ← hw]
  constructor
  · have k := hc.norm_image_sub_le_of_norm_hasFDerivWithin_le (f := fun y ↦ F y - fderiv ℝ F x y)
        (f' := fun y ↦ fderiv ℝ F y - fderiv ℝ F x) (C := 4 * t * R.β x)
        (fun y hy ↦ ((h.differentiableAt_F (hs hy)).hasFDerivAt.sub (fderiv ℝ F
        x).hasFDerivAt).hasFDerivWithinAt) (fun y hy ↦ h.fderiv_near hx (by linarith) hy) hz hz'
    rw [Real.norm_eq_abs] at k
    have e1 : F z' - F z - ⟪p, z' - z⟫ = F z' - fderiv ℝ F x z' - (F z - fderiv ℝ F x z) := by
      rw [hp, inner_grad, map_sub]
      ring
    rw [e1]
    refine k.trans ?_
    gcongr
    linarith
  · obtain ⟨U, hU⟩ :
        ∃ U : ℝ² → ℝ², U = fun y ↦ V y - (2 * F y) • p + ⟪p, y⟫ • p - w • JL y := ⟨_, rfl⟩
    have d1 : ∀ y ∈ closedBall x (t * (R.β x / R.A)),
        HasFDerivWithinAt U (fderiv ℝ V y - ((2 : ℝ) • fderiv ℝ F y).smulRight p +
        (innerSL ℝ p).smulRight p - w • JL) (closedBall x (t * (R.β x / R.A))) y := fun y hy ↦ by
      rw [hU]
      have k1 := (h.differentiableAt_V (hs hy)).hasFDerivAt
      have k2 := ((h.differentiableAt_F (hs hy)).hasFDerivAt.const_mul 2).smul_const p
      have k3 := ((innerSL ℝ p).hasFDerivAt (x := y)).smul_const p
      have k4 := (JL.hasFDerivAt (x := y)).const_smul w
      exact (((k1.sub k2).add k3).sub k4).hasFDerivWithinAt
    have hC : Cδ * R.β x ^ 2 ≤ |Cδ| * R.β x ^ 2 := by gcongr
    have d2 : ∀ y
        ∈ closedBall x (t * (R.β x / R.A)), ‖fderiv ℝ V y - ((2 : ℝ) • fderiv ℝ F y).smulRight p +
        (innerSL ℝ p).smulRight p - w • JL‖ ≤ (20 + 5 * |Cδ|) * R.β x ^ 2 := fun y hy ↦ by
      refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun d ↦ ?_
      have k := h.grad_near hδ1 hx ht ht4 hy d
      rw [← hp, ← hw] at k
      simp only [sub_apply, add_apply, ContinuousLinearMap.smulRight_apply, smul_apply, JL_apply,
        innerSL_apply_apply, smul_eq_mul]
      refine k.trans ?_
      gcongr
    have k := hc.norm_image_sub_le_of_norm_hasFDerivWithin_le d1 d2 hz hz'
    have e2 :
        V z' - V z - (2 * (F z' - F z)) • p + ⟪p, z' - z⟫ • p - w • J (z' - z) = U z' - U z := by
      rw [hU, ← JL_apply, map_sub, inner_sub_right]
      module
    rw [e2]
    refine k.trans ?_
    have : (20 + 5 * |Cδ|) * R.β x ^ 2 ≤ ((20 + 5 * |Cδ|) * R.β x) ^ 2 := by
      rw [mul_pow, sq (20 + 5 * |Cδ|), mul_assoc]
      exact le_mul_of_one_le_left (by positivity) (by linarith)
    gcongr

end Confinement
