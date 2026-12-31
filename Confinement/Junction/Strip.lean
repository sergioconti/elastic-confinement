/-
Copyright (c) 2026 Sergio Conti, Francesco Maggi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sergio Conti, Francesco Maggi
-/
import Confinement.Junction.Family
import Confinement.Junction.Frame
import Confinement.Strips.PieceKnots
import Confinement.Strips.ChainKnots

/-!
# The strips in the junction frame

[CM], Lemma 6.4 and Lemma 7.1: the strips constructed in Section 6, written in the junction frame,
satisfy the assumptions `Fam`.
-/

open Set Metric Filter Topology MeasureTheory
open scoped RealInnerProductSpace ContDiff

namespace Confinement

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)

open GFrame (J inner_two)

namespace Jn

/-- All parameters of one side: the half width of a tooth, the tangent, the value of the vector at
the left end, and the perturbation. -/
abbrev ZS : Type := ℝ × ℝ² × ℝ² × P

/-- The strip as a function of all parameters and of the point. -/
noncomputable def gJ (G' : Pc.Th × ℝ² → ℝ) (x : ZS × ℝ²) : ℝ :=
  G x.1.1 1 x.1.2.1 x.1.2.2.1 G' x.1.2.2.2 x.2
noncomputable def wJ (G' : Pc.Th × ℝ² → ℝ) (W' : Pc.Th × ℝ² → ℝ²) (x : ZS × ℝ²) : ℝ² :=
  V x.1.1 1 x.1.2.1 x.1.2.2.1 G' W' x.1.2.2.2 x.2
noncomputable def lJ (x : ZS × ℝ²) : ℝ² := loc x.1.1 x.1.2.1 x.1.2.2.2 x.2

/-- The linear map `fr t`. -/
noncomputable def frL (t : ℝ²) : ℝ² →L[ℝ] ℝ² :=
  LinearMap.toContinuousLinearMap ⟨⟨fr t, fr_add t⟩, fr_smul t⟩

lemma frL_apply (t x : ℝ²) : frL t x = fr t x := rfl

/-- The parameters for which the formulas are smooth. -/
def Reg (z : ZS) : Prop := z.1 ≠ 0 ∧ 1 + z.2.2.2.2.1.1 ≠ 0

variable {G' G'' : Pc.Th × ℝ² → ℝ} {W' W'' : Pc.Th × ℝ² → ℝ²} {z : ZS} {X : ℝ²}

lemma loc_deriv (z : ZS) (X : ℝ²) :
    HasFDerivAt (fun y ↦ lJ (z, y)) ((z.1 * (1 + z.2.2.2.2.1.1))⁻¹ • frL z.2.1) X :=
  (((frL z.2.1).hasFDerivAt (x := X)).const_smul (z.1 * (1 + z.2.2.2.2.1.1))⁻¹).add_const
    (z.2.2.2.2.1.2.2 • e 0) |>.congr_of_eventuallyEq (.of_forall fun _ ↦ rfl)

/-- **The derivatives of the strip** depend only on the values and on the derivatives of the fields
at the corresponding point. -/
lemma derivJ {g₁ : ℝ² →L[ℝ] ℝ} {w₁ : ℝ² →L[ℝ] ℝ²}
    (hG : HasFDerivAt (fun y ↦ G' (z.2.2.2.1, y)) g₁ (lJ (z, X)))
    (hW : HasFDerivAt (fun y ↦ W' (z.2.2.2.1, y)) w₁ (lJ (z, X))) :
    HasFDerivAt (fun y ↦ gJ G' (z, y)) ((z.1 * (1 + z.2.2.2.2.1.2.1)) •
    g₁.comp ((z.1 * (1 + z.2.2.2.2.1.1))⁻¹ • frL z.2.1) + innerSL ℝ z.2.2.2.2.2.1.1) X ∧
    HasFDerivAt (fun y ↦ wJ G' W' (z, y)) ((z.1 * (1 + z.2.2.2.2.1.2.1) ^ 2 / (1 + z.2.2.2.2.1.1)) •
    (Jt.unL z.2.1).comp (w₁.comp ((z.1 * (1 + z.2.2.2.2.1.1))⁻¹ • frL z.2.1)) + (2 •
    ((z.1 * (1 + z.2.2.2.2.1.2.1)) • g₁.comp ((z.1 * (1 + z.2.2.2.2.1.1))⁻¹ • frL z.2.1))).smulRight
    z.2.2.2.2.2.1.1 + ((innerSL ℝ z.2.2.2.2.2.1.1).smulRight z.2.2.2.2.2.1.1 +
    z.2.2.2.2.2.2.1 • Jt.unL (J (e 0)))) X := by
  have hl := loc_deriv z X
  have g0 : HasFDerivAt (fun y ↦ z.1 * (1 + z.2.2.2.2.1.2.1) * G' (z.2.2.2.1, lJ (z, y))) _ X :=
    (hG.comp X hl).const_mul (z.1 * (1 + z.2.2.2.2.1.2.1))
  have ip : HasFDerivAt (fun y ↦ ⟪z.2.2.2.2.2.1.1, y⟫) (innerSL ℝ z.2.2.2.2.2.1.1) X :=
    (innerSL ℝ z.2.2.2.2.2.1.1).hasFDerivAt
  constructor
  · refine (g0.add (ip.const_add z.2.2.2.2.2.1.2)).congr_of_eventuallyEq (.of_forall fun y ↦ ?_)
    simp only [gJ, G, G₀, aff, Aff.G, Aff.g, lJ, one_mul, Pi.add_apply]
  · have w0 : HasFDerivAt (fun y ↦ (z.1 * (1 + z.2.2.2.2.1.2.1) ^ 2 / (1 + z.2.2.2.2.1.1)) •
        Jt.unL z.2.1 (W' (z.2.2.2.1, lJ (z, y)))) _ X := ((Jt.unL z.2.1).hasFDerivAt.comp
        X (hW.comp X hl)).const_smul (z.1 * (1 + z.2.2.2.2.1.2.1) ^ 2 / (1 + z.2.2.2.2.1.1))
    have r0 : HasFDerivAt (fun y ↦ z.2.2.2.2.2.2.1 • Jt.unL (J (e 0)) y) (z.2.2.2.2.2.2.1 •
        Jt.unL (J (e 0))) X := ((Jt.unL (J (e 0))).hasFDerivAt (x := X)).const_smul z.2.2.2.2.2.2.1
        |>.congr_of_eventuallyEq (.of_forall fun _ ↦ rfl)
    have hJ : ∀ y, Jt.unL (J (e 0)) y = J y := fun y ↦ by
      rw [Jt.unL_apply]
      ext i
      fin_cases i <;> simp [un, J, e]
    have g2 := (g0.const_mul 2).smul_const z.2.2.2.2.2.1.1
    refine ((w0.add g2).add (((ip.smul_const z.2.2.2.2.2.1.1).add r0).const_add
      (z.2.2.1 + z.2.2.2.2.2.2.2))).congr_fderiv ?_ |>.congr_of_eventuallyEq (.of_forall fun y ↦ ?_)
    · ext d i
      simp
    · simp only [wJ, V, G₀, aff, Aff.V, Aff.v, lJ, one_mul, Jt.unL_apply, hJ, Pi.add_apply]
      abel

/-- Contact to first order is preserved. -/
lemma contactJ (hG : DifferentiableAt ℝ (fun y ↦ G' (z.2.2.2.1, y)) (lJ (z, X)))
    (hW : DifferentiableAt ℝ (fun y ↦ W' (z.2.2.2.1, y)) (lJ (z, X)))
    (hG' : DifferentiableAt ℝ (fun y ↦ G'' (z.2.2.2.1, y)) (lJ (z, X)))
    (hW' : DifferentiableAt ℝ (fun y ↦ W'' (z.2.2.2.1, y)) (lJ (z, X)))
    (h1 : G' (z.2.2.2.1, lJ (z, X)) = G'' (z.2.2.2.1, lJ (z, X)))
    (h2 : W' (z.2.2.2.1, lJ (z, X)) = W'' (z.2.2.2.1, lJ (z, X))) (h3 : fderiv ℝ
    (fun y ↦ G' (z.2.2.2.1, y)) (lJ (z, X)) = fderiv ℝ (fun y ↦ G'' (z.2.2.2.1, y)) (lJ (z, X)))
    (h4 : fderiv ℝ (fun y ↦ W' (z.2.2.2.1, y)) (lJ (z, X)) = fderiv ℝ (fun y ↦ W'' (z.2.2.2.1, y))
    (lJ (z, X))) : gJ G' (z, X) = gJ G'' (z, X) ∧ wJ G' W' (z, X) = wJ G'' W'' (z, X) ∧
    fderiv ℝ (fun y ↦ gJ G' (z, y)) X = fderiv ℝ (fun y ↦ gJ G'' (z, y)) X ∧
    fderiv ℝ (fun y ↦ wJ G' W' (z, y)) X = fderiv ℝ (fun y ↦ wJ G'' W'' (z, y)) X := by
  obtain ⟨a1, a2⟩ := derivJ hG.hasFDerivAt hW.hasFDerivAt
  obtain ⟨b1, b2⟩ := derivJ hG'.hasFDerivAt hW'.hasFDerivAt
  simp only [lJ] at h1 h2
  refine ⟨by simp only [gJ, G, G₀, h1], by simp only [wJ, V, G₀, h1, h2], ?_, ?_⟩
  · rw [a1.fderiv, b1.fderiv, h3]
  · rw [a2.fderiv, b2.fderiv, h3, h4]

/-- The strip is exact. -/
lemma exactJ (hz : Reg z) (hG : DifferentiableAt ℝ (fun y ↦ G' (z.2.2.2.1, y)) (lJ (z, X)))
    (hW : DifferentiableAt ℝ (fun y ↦ W' (z.2.2.2.1, y)) (lJ (z, X)))
    (h : ∀ d, qs (fun y ↦ G' (z.2.2.2.1, y)) (comps fun y ↦ W' (z.2.2.2.1, y)) (lJ (z, X)) d = 0)
    (d : ℝ²) : qs (fun y ↦ gJ G' (z, y)) (comps fun y ↦ wJ G' W' (z, y)) X d = 0 := by
  obtain ⟨a1, a2⟩ := derivJ hG.hasFDerivAt hW.hasFDerivAt
  obtain ⟨h1, h2⟩ := hz
  have cp : ∀ {f : ℝ² → ℝ²} {f' : ℝ² →L[ℝ] ℝ²} {y : ℝ²}, HasFDerivAt f f' y →
      ∀ (j : Fin 2) (d : ℝ²), fderiv ℝ (comps f j) y d = f' d j := fun hf j d ↦ by
    have : HasFDerivAt (comps _ j) _ _ := (EuclideanSpace.proj j : ℝ² →L[ℝ] ℝ).hasFDerivAt.comp _ hf
    rw [this.fderiv]
    rfl
  obtain ⟨m, hm⟩ : ∃ m, m = (z.1 * (1 + z.2.2.2.2.1.1))⁻¹ := ⟨_, rfl⟩
  have h3 := h (m • fr z.2.1 d)
  rw [qs, cp hW.hasFDerivAt, cp hW.hasFDerivAt] at h3
  rw [qs, cp a2, cp a2, a1.fderiv, ← hm]
  obtain ⟨g₁, hg₁⟩ : ∃ g₁, g₁ = fderiv ℝ (fun y ↦ G' (z.2.2.2.1, y)) (lJ (z, X)) := ⟨_, rfl⟩
  obtain ⟨w₁, hw₁⟩ : ∃ w₁, w₁ = fderiv ℝ (fun y ↦ W' (z.2.2.2.1, y)) (lJ (z, X)) := ⟨_, rfl⟩
  rw [← hg₁, ← hw₁] at h3 ⊢
  obtain ⟨w, hw⟩ : ∃ w, w = w₁ (m • fr z.2.1 d) := ⟨_, rfl⟩
  obtain ⟨u, hu⟩ : ∃ u, u = g₁ (m • fr z.2.1 d) := ⟨_, rfl⟩
  rw [← hw, ← hu] at h3
  have m0 : m ≠ 0 := by rw [hm]; exact inv_ne_zero (mul_ne_zero h1 h2)
  have h5 : w 0 * fr z.2.1 d 0 + w 1 * fr z.2.1 d 1 = u ^ 2 * (z.1 * (1 + z.2.2.2.2.1.1)) := by
    have h6 : m * (w 0 * fr z.2.1 d 0 + w 1 * fr z.2.1 d 1) = u ^ 2 := by
      simp only [PiLp.smul_apply, smul_eq_mul] at h3
      linarith
    rw [← h6, hm]
    field_simp
  simp only [add_apply, smul_apply, ContinuousLinearMap.comp_apply, frL_apply, ← hw,
    ← hu, Jt.unL_apply, ContinuousLinearMap.smulRight_apply, innerSL_apply_apply,
    PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, nsmul_eq_mul, Nat.cast_ofNat]
  simp only [fr, inner_two, J, Matrix.cons_val_zero, Matrix.cons_val_one] at h5
  simp only [un, inner_two, J, e, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
    Matrix.cons_val_zero, Matrix.cons_val_one]
  simp only [Fin.isValue, mul_neg, ne_eq, one_ne_zero, not_false_eq_true, PiLp.single_eq_of_ne,
    neg_zero, mul_zero, PiLp.single_eq_same, mul_one, zero_add, add_zero]
  have h7 : z.1 * (1 + z.2.2.2.2.1.2.1) ^ 2 / (1 + z.2.2.2.2.1.1) *
      (u ^ 2 * (z.1 * (1 + z.2.2.2.2.1.1))) = (z.1 * (1 + z.2.2.2.2.1.2.1) * u) ^ 2 := by
    field_simp
  linear_combination (z.1 * (1 + z.2.2.2.2.1.2.1) ^ 2 / (1 + z.2.2.2.2.1.1)) * h5 + h7

/-! ### Smooth dependence on the parameters -/

lemma isOpen_reg : IsOpen {x : ZS × ℝ² | Reg x.1} := by
  have h1 : IsOpen {x : ZS × ℝ² | x.1.1 ≠ 0} := isOpen_ne_fun (by fun_prop) (by fun_prop)
  have h2 : IsOpen {x : ZS × ℝ² | 1 + x.1.2.2.2.2.1.1 ≠ 0} :=
    isOpen_ne_fun (by fun_prop) (by fun_prop)
  exact h1.inter h2

lemma smooth_lJ : ContDiffOn ℝ ∞ lJ {x : ZS × ℝ² | Reg x.1} := by
  have h1 : ContDiffOn ℝ ∞ (fun x : ZS × ℝ² ↦ (x.1.1 * (1 + x.1.2.2.2.2.1.1))⁻¹) {x | Reg x.1} := by
    have h0 : ContDiffOn ℝ ∞ (fun x : ZS × ℝ² ↦ x.1.1 * (1 + x.1.2.2.2.2.1.1)) {x | Reg x.1} := by
      fun_prop
    exact h0.inv fun x hx ↦ mul_ne_zero hx.1 hx.2
  have h2 : ContDiffOn ℝ ∞ (fun x : ZS × ℝ² ↦ x.1.2.2.2.2.1.2.2 • (e 0 : ℝ²)) {x | Reg x.1} := by
    fun_prop
  exact (h1.smul (Jt.smooth_fr (f := fun x : ZS × ℝ² ↦ x.1.2.1) (f' := fun x ↦ x.2) (by fun_prop)
      (by fun_prop)).1).add h2

/-- The strip is smooth in all variables. -/
theorem smoothJ {S : Set (Pc.Th × ℝ²)} (oS : IsOpen S)
    (hG : ContDiffOn ℝ ∞ G' S) (hW : ContDiffOn ℝ ∞ W' S) :
    IsOpen ({x : ZS × ℝ² | Reg x.1} ∩ (fun x ↦ (x.1.2.2.2.1, lJ x)) ⁻¹' S) ∧
    ContDiffOn ℝ ∞ (gJ G') ({x : ZS × ℝ² | Reg x.1} ∩ (fun x ↦ (x.1.2.2.2.1, lJ x)) ⁻¹' S) ∧
    ContDiffOn ℝ ∞ (wJ G' W') ({x : ZS × ℝ² | Reg x.1} ∩ (fun x ↦ (x.1.2.2.2.1, lJ x)) ⁻¹' S) := by
  have hΛ : ContDiffOn ℝ ∞ (fun x : ZS × ℝ² ↦ (x.1.2.2.2.1, lJ x)) {x | Reg x.1} :=
    ContDiffOn.prodMk (by fun_prop) smooth_lJ
  obtain ⟨D, hD⟩ :
      ∃ D, D = {x : ZS × ℝ² | Reg x.1} ∩ (fun x ↦ (x.1.2.2.2.1, lJ x)) ⁻¹' S := ⟨_, rfl⟩
  have s1 : D ⊆ {x : ZS × ℝ² | Reg x.1} := by rw [hD]; exact inter_subset_left
  have s2 : ContDiffOn ℝ ∞ (fun x : ZS × ℝ² ↦ G' (x.1.2.2.2.1, lJ x)) D :=
    hG.comp (hΛ.mono s1) (by rw [hD]; exact fun x hx ↦ hx.2)
  have s3 : ContDiffOn ℝ ∞ (fun x : ZS × ℝ² ↦ W' (x.1.2.2.2.1, lJ x)) D :=
    hW.comp (hΛ.mono s1) (by rw [hD]; exact fun x hx ↦ hx.2)
  refine ⟨hΛ.continuousOn.isOpen_inter_preimage isOpen_reg oS, ?_⟩
  rw [← hD]
  have cg : ContDiffOn ℝ ∞
      (fun x : ZS × ℝ² ↦ 1 * (x.1.1 * (1 + x.1.2.2.2.2.1.2.1)) * G' (x.1.2.2.2.1, lJ x)) D :=
    ContDiffOn.mul (by fun_prop) s2
  have ci : ContDiffOn ℝ ∞ (fun x : ZS × ℝ² ↦ ⟪x.1.2.2.2.2.2.1.1, x.2⟫) D :=
    ContDiffOn.inner ℝ (by fun_prop) (by fun_prop)
  have cd : ContDiffOn ℝ ∞
      (fun x : ZS × ℝ² ↦ x.1.1 * (1 + x.1.2.2.2.2.1.2.1) ^ 2 / (1 + x.1.2.2.2.2.1.1)) D :=
    ContDiffOn.div (by fun_prop) (by fun_prop) fun x hx ↦ (s1 hx).2
  have cu := (Jt.smooth_fr (f := fun x : ZS × ℝ² ↦ x.1.2.1) (S := D) (by fun_prop) s3).2
  have cJ : ContDiff ℝ ∞ J := by
    have : J = fun y ↦ Jt.unL (J (e 0)) y := funext fun y ↦ by
      rw [Jt.unL_apply]
      ext i
      fin_cases i <;> simp [un, J, e]
    rw [this]
    exact (Jt.unL (J (e 0))).contDiff
  have cj : ContDiffOn ℝ ∞ (fun x : ZS × ℝ² ↦ J x.2) D := cJ.comp_contDiffOn (by fun_prop)
  have k1 : ContDiffOn ℝ ∞ (fun x : ZS × ℝ² ↦ x.1.2.2.2.2.2.1.2) D := by fun_prop
  have k2 : ContDiffOn ℝ ∞ (fun x : ZS × ℝ² ↦ x.1.2.2.2.2.2.1.1) D := by fun_prop
  have k3 : ContDiffOn ℝ ∞ (fun x : ZS × ℝ² ↦ x.1.2.2.2.2.2.2.1) D := by fun_prop
  have k4 : ContDiffOn ℝ ∞ (fun x : ZS × ℝ² ↦ x.1.2.2.1 + x.1.2.2.2.2.2.2.2) D := by fun_prop
  exact ⟨cg.add (k1.add ci), ((cd.smul cu).add ((contDiffOn_const.mul cg).smul k2)).add
    ((k4.add (ci.smul k2)).add (k3.smul cj))⟩

end Jn

end Confinement
