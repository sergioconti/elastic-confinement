/-
Copyright (c) 2026 Sergio Conti, Francesco Maggi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sergio Conti, Francesco Maggi
-/
import Confinement.Junction.End
import Confinement.Iteration.Basic

/-!
# Admissible pairs in the coordinates of an edge or a junction

[CM], Section 3.2. The pairs in the edges and in the junctions are constructed in units in which the
length and the slope are one. Return to the original coordinates is a change of gauge together with
a rotation and a scaling, `phG`, `phV`. An admissible pair remains admissible, with `β` multiplied
by the slope `D` and `A` by `D / ℓ` (`Admissible.ph`). The constant `Cδ` is multiplied by `4`, since
it is defined with the entries of the defect. The areas are multiplied by `ℓ²`.
-/

open Set Metric Filter Topology MeasureTheory
open scoped RealInnerProductSpace ContDiff

namespace Confinement

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)

open GFrame (J inner_two)

/-- The coordinates in the units of an edge. -/
noncomputable def phx (t C : ℝ²) (ℓ : ℝ) (z : ℝ²) : ℝ² := ℓ⁻¹ • fr t (z - C)

/-- The matrix of the rotation. -/
noncomputable def rtm2 (t : ℝ²) (k i : Fin 2) : ℝ := fr t (e i) k

/-- The region in the original coordinates. -/
noncomputable def Region.ph (R : Region) (t C : ℝ²) (ℓ D : ℝ) : Region :=
  ⟨phx t C ℓ ⁻¹' R.Ω, fun z ↦ D * R.β (phx t C ℓ z), D / ℓ * R.A⟩

/-- A rotated matrix. -/
noncomputable def rotM (t : ℝ²) (M : Fin 2 → Fin 2 → ℝ) (i j : Fin 2) : ℝ :=
  ∑ k, ∑ l, rtm2 t k i * rtm2 t l j * M k l

lemma rtm2_val (t : ℝ²) :
    rtm2 t 0 0 = t 0 ∧ rtm2 t 1 0 = -t 1 ∧ rtm2 t 0 1 = t 1 ∧ rtm2 t 1 1 = t 0 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> simp [rtm2, fr, e, inner_two, J]

lemma fr_e (t : ℝ²) (i : Fin 2) : fr t (e i) = rtm2 t 0 i • e 0 + rtm2 t 1 i • e 1 := by
  ext k
  fin_cases k <;> simp [rtm2, e]

lemma rotM_id {t : ℝ²} (ht : ‖t‖ = 1) (a : ℝ)
    (i j : Fin 2) : rotM t (fun i j ↦ if i = j then a else 0) i j = if i = j then a else 0 := by
  have h := unit_two ht
  obtain ⟨r1, r2, r3, r4⟩ := rtm2_val t
  revert i j
  refine Fin.forall_fin_two.2 ⟨Fin.forall_fin_two.2 ⟨?_, ?_⟩, Fin.forall_fin_two.2 ⟨?_, ?_⟩⟩ <;>
    simp only [rotM, Fin.sum_univ_two, r1, r2, r3, r4] <;>
    simp only [Fin.isValue, ↓reduceIte, mul_neg, zero_ne_one, mul_zero, add_zero, neg_mul,
      one_ne_zero, neg_neg, zero_add] <;>
    first | (ring; done) | linear_combination a * h

lemma frob_rotM {t : ℝ²} (ht : ‖t‖ = 1) (M : Fin 2 → Fin 2 → ℝ) : frob (rotM t M) = frob M := by
  have h := unit_two ht
  obtain ⟨r1, r2, r3, r4⟩ := rtm2_val t
  unfold frob
  congr 1
  simp only [rotM, Fin.sum_univ_two, r1, r2, r3, r4]
  linear_combination (M 0 0 ^ 2 + M 0 1 ^ 2 + M 1 0 ^ 2 + M 1 1 ^ 2) * (t 0 * t 0 + t 1 * t 1 + 1) *
    h

lemma frob_smul {a : ℝ} (ha : 0 ≤ a)
    (M : Fin 2 → Fin 2 → ℝ) : frob (fun i j ↦ a * M i j) = a * frob M := by
  unfold frob
  simp only [Fin.sum_univ_two]
  rw [show (a * M 0 0) ^ 2 + (a * M 0 1) ^ 2 + ((a * M 1 0) ^ 2 + (a * M 1 1) ^ 2) =
    a ^ 2 * (M 0 0 ^ 2 + M 0 1 ^ 2 + (M 1 0 ^ 2 + M 1 1 ^ 2)) by ring,
    Real.sqrt_mul (sq_nonneg a), Real.sqrt_sq ha]

lemma abs_rtm2 {t : ℝ²} (ht : ‖t‖ = 1) (k i : Fin 2) : |rtm2 t k i| ≤ 1 := by
  have h1 : ‖fr t (e i)‖ = 1 := by rw [norm_fr ht]; simp [e]
  have h2 := PiLp.norm_apply_le (fr t (e i)) k
  rwa [h1] at h2

section

variable {t C : ℝ²} {ℓ D : ℝ} {γ : Aff} {g : ℝ² → ℝ} {v : ℝ² → ℝ²} {z : ℝ²}

lemma phx_deriv (t C : ℝ²) (ℓ : ℝ) (z : ℝ²) : HasFDerivAt (phx t C ℓ) (ℓ⁻¹ • Jn.frL t) z :=
  (((Jn.frL t).hasFDerivAt.comp z ((hasFDerivAt_id z).sub_const C)).const_smul ℓ⁻¹).congr_fderiv
    (by ext; simp)

lemma phx_smooth (t C : ℝ²) (ℓ : ℝ) : ContDiff ℝ ∞ (phx t C ℓ) :=
  ((Jn.frL t).contDiff.comp (contDiff_id.sub contDiff_const)).const_smul ℓ⁻¹

lemma phx_dist (ht : ‖t‖ = 1) (hℓ : 0 < ℓ)
    (z z' : ℝ²) : ‖phx t C ℓ z - phx t C ℓ z'‖ = ℓ⁻¹ * ‖z - z'‖ := by
  rw [phx, phx, ← smul_sub, ← fr_sub, norm_smul, norm_fr ht,
    Real.norm_of_nonneg (inv_nonneg.2 hℓ.le), sub_sub_sub_cancel_right]

/-- The derivative of the scalar. -/
lemma phG_deriv (hℓ : 0 < ℓ) (h : DifferentiableAt ℝ g (phx t C ℓ z)) :
    HasFDerivAt (phG γ t C ℓ D g) (D • (fderiv ℝ g (phx t C ℓ z)).comp (Jn.frL t) + innerSL ℝ γ.p)
    z := by
  have h1 := (h.hasFDerivAt.comp z (phx_deriv t C ℓ z)).const_mul (D * ℓ)
  have h2 : HasFDerivAt (fun q ↦ γ.g (q - C)) (innerSL ℝ γ.p) z :=
    (((innerSL ℝ γ.p).hasFDerivAt.comp z ((hasFDerivAt_id z).sub_const C)).const_add
      γ.c).congr_fderiv (by ext; simp)
  refine (h1.add h2).congr_fderiv ?_
  ext d
  simp only [add_apply, smul_apply, ContinuousLinearMap.comp_apply, map_smul, smul_eq_mul]
  field_simp

/-- The derivative of the vector. -/
lemma phV_deriv (hℓ : 0 < ℓ) (h : DifferentiableAt ℝ g (phx t C ℓ z))
    (h' : DifferentiableAt ℝ v (phx t C ℓ z)) : DifferentiableAt ℝ (phV γ t C ℓ D g v) z ∧
    ∀ d, fderiv ℝ (phV γ t C ℓ D g v) z d = D ^ 2 • un t (fderiv ℝ v (phx t C ℓ z) (fr t d)) +
    (2 * D * fderiv ℝ g (phx t C ℓ z) (fr t d)) • γ.p + (⟪γ.p, d⟫ • γ.p + γ.ω • J d) := by
  have h1 := (((Jt.unL t).hasFDerivAt.comp z (h'.hasFDerivAt.comp z (phx_deriv t C ℓ z))).const_smul
      (D ^ 2 * ℓ))
  have h2 :=
    (((h.hasFDerivAt.comp z (phx_deriv t C ℓ z)).const_mul (D * ℓ)).const_mul 2).smul_const γ.p
  have hJ : HasFDerivAt (fun q ↦ J (q - C)) (Jt.unL (J (e 0))) z := by
    have : (fun q ↦ J (q - C)) = fun q ↦ Jt.unL (J (e 0)) (q - C) := funext fun y ↦ by
      rw [Jt.unL_apply]
      ext i
      fin_cases i <;> simp [un, J, e]
    rw [this]
    exact ((Jt.unL (J (e 0))).hasFDerivAt.comp z ((hasFDerivAt_id z).sub_const C)).congr_fderiv
      (by ext; simp)
  have hp : HasFDerivAt (fun q ↦ ⟪γ.p, q - C⟫) (innerSL ℝ γ.p) z :=
    ((innerSL ℝ γ.p).hasFDerivAt.comp z ((hasFDerivAt_id z).sub_const C)).congr_fderiv
      (by ext; simp)
  have h3 := ((hp.smul_const γ.p).const_add γ.b).add (hJ.const_smul γ.ω)
  have h4 : HasFDerivAt (phV γ t C ℓ D g v) _ z := (h1.add h2).add h3
  refine ⟨h4.differentiableAt, fun d ↦ ?_⟩
  rw [h4.fderiv]
  have eJ : Jt.unL (J (e 0)) d = J d := by
    rw [Jt.unL_apply]
    ext i
    fin_cases i <;> simp [un, J, e]
  simp only [add_apply, smul_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.smulRight_apply, map_smul, smul_eq_mul, eJ,
    Jt.unL_apply, Jn.frL_apply, innerSL_apply_apply, smul_smul]
  congr 2
  · congr 1
    field_simp
  · congr 1
    field_simp

/-- **The defect.** -/
theorem ph_defect (hℓ : 0 < ℓ) (h : DifferentiableAt ℝ g (phx t C ℓ z))
    (h' : DifferentiableAt ℝ v (phx t C ℓ z)) (i j : Fin 2) : defect (phG γ t C ℓ D g)
    (phV γ t C ℓ D g v) z i j = D ^ 2 * rotM t (defect g v (phx t C ℓ z)) i j := by
  obtain ⟨-, hV⟩ := phV_deriv (γ := γ) (D := D) hℓ h h'
  have hG : ∀ d, fderiv ℝ (phG γ t C ℓ D g) z d =
      D * fderiv ℝ g (phx t C ℓ z) (fr t d) + ⟪γ.p, d⟫ := fun d ↦ by
    rw [(phG_deriv (γ := γ) (D := D) hℓ h).fderiv]
    rfl
  obtain ⟨r1, r2, r3, r4⟩ := rtm2_val t
  unfold defect rotM
  rw [hV, hV, hG, hG]
  simp only [fr_e, map_add, map_smul, Fin.sum_univ_two]
  generalize fderiv ℝ g (phx t C ℓ z) (e 0) = a₀
  generalize fderiv ℝ g (phx t C ℓ z) (e 1) = a₁
  generalize fderiv ℝ v (phx t C ℓ z) (e 0) = b₀
  generalize fderiv ℝ v (phx t C ℓ z) (e 1) = b₁
  revert i j
  refine Fin.forall_fin_two.2 ⟨Fin.forall_fin_two.2 ⟨?_, ?_⟩, Fin.forall_fin_two.2 ⟨?_, ?_⟩⟩ <;>
    simp only [r1, r2, r3, r4, un, inner_two] <;> simp [J, e] <;> ring

/-- **The second derivatives.** -/
theorem ph_hess (hℓ : 0 < ℓ) (h : ∀ᶠ y in 𝓝 (phx t C ℓ z), DifferentiableAt ℝ g y)
    (h2 : DifferentiableAt ℝ (fderiv ℝ g) (phx t C ℓ z)) (i j : Fin 2) :
    hess (phG γ t C ℓ D g) z i j = D / ℓ * rotM t (hess g (phx t C ℓ z)) i j := by
  have hc : ContinuousAt (phx t C ℓ) z := (phx_deriv t C ℓ z).continuousAt
  have e1 : (fun x ↦ fderiv ℝ (phG γ t C ℓ D g) x (e i)) =ᶠ[𝓝 z]
      fun x ↦ D * fderiv ℝ g (phx t C ℓ x) (fr t (e i)) + ⟪γ.p, e i⟫ := by
    filter_upwards [hc.eventually h] with x hx
    rw [(phG_deriv (γ := γ) (D := D) hℓ hx).fderiv]
    rfl
  have d1 : ∀ d, HasFDerivAt (fun x ↦ fderiv ℝ g x d) ((ContinuousLinearMap.apply ℝ ℝ d).comp
      (fderiv ℝ (fderiv ℝ g) (phx t C ℓ z))) (phx t C ℓ z) :=
    fun d ↦ (ContinuousLinearMap.apply ℝ ℝ d).hasFDerivAt.comp _ h2.hasFDerivAt
  have d2 : HasFDerivAt (fun x ↦ D * fderiv ℝ g (phx t C ℓ x) (fr t (e i)) + ⟪γ.p, e i⟫) _ z :=
    (((d1 (fr t (e i))).comp z (phx_deriv t C ℓ z)).const_mul D).add_const _
  have e2 : ∀ k l, hess g (phx t C ℓ z) k l = fderiv ℝ (fderiv ℝ g) (phx t C ℓ z) (e l) (e k) :=
    fun k l ↦ by
    rw [hess, (d1 (e k)).fderiv]
    rfl
  rw [hess, e1.fderiv_eq, d2.fderiv, rotM]
  simp only [e2, Fin.sum_univ_two, smul_apply, ContinuousLinearMap.comp_apply, Jn.frL_apply, fr_e,
    map_add, map_smul, add_apply, smul_eq_mul, ContinuousLinearMap.apply_apply]
  field_simp
  ring

/-- **Admissible pairs in the original coordinates.** -/
theorem Admissible.ph {δ Cδ : ℝ} {R : Region} (H : Admissible δ Cδ g v R)
    (hC : 0 ≤ Cδ) (γ : Aff) (ht : ‖t‖ = 1) (hℓ : 0 < ℓ) (hD : 0 < D) :
    Admissible δ (4 * Cδ) (phG γ t C ℓ D g) (phV γ t C ℓ D g v) (R.ph t C ℓ D) := by
  have hx := phx_smooth t C ℓ
  have hm : MapsTo (phx t C ℓ) (phx t C ℓ ⁻¹' R.Ω) R.Ω := fun _ h ↦ h
  have hg : ∀ x ∈ R.Ω, ContDiffAt ℝ ∞ g x := fun x hx ↦ H.smooth_F.contDiffAt (H.isOpen.mem_nhds hx)
  have hv : ∀ x ∈ R.Ω, ContDiffAt ℝ ∞ v x := fun x hx ↦ H.smooth_V.contDiffAt (H.isOpen.mem_nhds hx)
  have dg : ∀ x ∈ R.Ω, DifferentiableAt ℝ g x := fun x hx ↦ (hg x hx).differentiableAt (by simp)
  have dv : ∀ x ∈ R.Ω, DifferentiableAt ℝ v x := fun x hx ↦ (hv x hx).differentiableAt (by simp)
  have ev : ∀ z ∈ phx t C ℓ ⁻¹' R.Ω, ∀ᶠ y in 𝓝 (phx t C ℓ z), y ∈ R.Ω :=
    fun z hz ↦ H.isOpen.mem_nhds hz
  have ho : IsOpen (phx t C ℓ ⁻¹' R.Ω) := H.isOpen.preimage hx.continuous
  have hA : 0 < D / ℓ * R.A := by have := H.A_pos; positivity
  have sg : ContDiff ℝ ∞ fun q ↦ γ.g (q - C) :=
    (contDiff_const.add ((innerSL ℝ γ.p).contDiff.comp (contDiff_id.sub contDiff_const)))
  have sJ : ContDiff ℝ ∞ fun q ↦ J (q - C) := by
    have : (fun q ↦ J (q - C)) = fun q ↦ Jt.unL (J (e 0)) (q - C) := funext fun y ↦ by
      rw [Jt.unL_apply]
      ext i
      fin_cases i <;> simp [un, J, e]
    rw [this]
    exact (Jt.unL (J (e 0))).contDiff.comp (contDiff_id.sub contDiff_const)
  have sv : ContDiff ℝ ∞ fun q ↦ γ.v (q - C) :=
    (contDiff_const.add (((innerSL ℝ γ.p).contDiff.comp (contDiff_id.sub contDiff_const)).smul
      contDiff_const)).add (sJ.const_smul γ.ω)
  have cg : ContDiffOn ℝ ∞ (fun z ↦ D * ℓ * g (phx t C ℓ z)) (phx t C ℓ ⁻¹' R.Ω) :=
    contDiffOn_const.mul (H.smooth_F.comp hx.contDiffOn hm)
  have cv : ContDiffOn ℝ ∞ (fun z ↦ (D ^ 2 * ℓ) • un t (v (phx t C ℓ z))) (phx t C ℓ ⁻¹' R.Ω) :=
    ((Jt.unL t).contDiff.comp_contDiffOn (H.smooth_V.comp hx.contDiffOn hm)).const_smul _
  exact
    { isOpen := ho
      smooth_F := cg.add sg.contDiffOn
      smooth_V := (cv.add ((contDiffOn_const.mul cg).smul contDiffOn_const)).add sv.contDiffOn
      A_pos := hA
      β_pos := fun z hz ↦ mul_pos hD (H.β_pos _ hz)
      β_zero := fun z hz ↦ by
        change D * R.β (phx t C ℓ z) = 0
        rw [H.β_zero _ hz, mul_zero]
      β_lip := fun z z' ↦ by
        change |D * R.β (phx t C ℓ z) - D * R.β (phx t C ℓ z')| ≤ D / ℓ * R.A * ‖z - z'‖
        rw [← mul_sub, abs_mul, abs_of_pos hD]
        calc _ ≤ D * (R.A * ‖phx t C ℓ z - phx t C ℓ z'‖) := by gcongr; exact H.β_lip _ _
          _ = _ := by rw [phx_dist ht hℓ]; ring
      hess_le := fun z hz ↦ by
        have h1 : DifferentiableAt ℝ (fderiv ℝ g) (phx t C ℓ z) :=
          ((hg _ hz).fderiv_right (m := 1) (by simp)).differentiableAt (by simp)
        have h2 : hess (phG γ t C ℓ D g) z = fun i j ↦ D / ℓ * rotM t (hess g (phx t C ℓ z)) i j :=
          funext₂ fun i j ↦ ph_hess hℓ ((ev z hz).mono dg) h1 i j
        rw [h2, frob_smul (by positivity), frob_rotM ht]
        exact mul_le_mul_of_nonneg_left (H.hess_le _ hz) (by positivity)
      defect_le := fun z hz ↦ by
        change _ ≤ δ * (D * R.β (phx t C ℓ z)) ^ 2
        have h1 : (fun i j ↦ defect (phG γ t C ℓ D g) (phV γ t C ℓ D g v) z i j -
            if i = j then (D * R.β (phx t C ℓ z)) ^ 2 else 0) = fun i j ↦ D ^ 2 * rotM t (fun i j ↦
            defect g v (phx t C ℓ z) i j - if i = j then R.β (phx t C ℓ z) ^ 2 else 0) i j :=
          funext₂ fun i j ↦ by
          have h3 := rotM_id ht (R.β (phx t C ℓ z) ^ 2) i j
          rw [ph_defect hℓ (dg _ hz) (dv _ hz)]
          have h4 : rotM t (fun i j ↦ defect g v (phx t C ℓ z) i j - if i = j then
              R.β (phx t C ℓ z) ^ 2 else 0) i j = rotM t (defect g v (phx t C ℓ z)) i j -
              rotM t (fun i j ↦ if i = j then R.β (phx t C ℓ z) ^ 2 else 0) i j := by
            unfold rotM
            simp only [mul_sub, Finset.sum_sub_distrib]
          rw [h4, h3]
          split_ifs <;> ring
        refine (le_of_eq (congrArg frob h1)).trans ?_
        rw [frob_smul (sq_nonneg D), frob_rotM ht, mul_pow, mul_left_comm]
        exact mul_le_mul_of_nonneg_left (H.defect_le _ hz) (sq_nonneg D)
      fderiv_defect_le := fun z hz i j ↦ by
        change _ ≤ 4 * Cδ * (D * R.β (phx t C ℓ z)) * (D / ℓ * R.A)
        have hc : ContinuousAt (phx t C ℓ) z := hx.continuous.continuousAt
        have e1 : (fun x ↦ defect (phG γ t C ℓ D g) (phV γ t C ℓ D g v) x i j) =ᶠ[𝓝 z]
            fun x ↦ D ^ 2 * rotM t (defect g v (phx t C ℓ x)) i j := by
          filter_upwards [hc.eventually (ev z hz)] with x hx
          exact ph_defect hℓ (dg _ hx) (dv _ hx) i j
        have hβ := H.β_pos _ hz
        have hA := H.A_pos
        have d1 : ∀ k l, DifferentiableAt ℝ (fun x ↦ defect g v x k l) (phx t C ℓ z) := fun k l ↦ by
          have a1 : DifferentiableAt ℝ (fderiv ℝ g) (phx t C ℓ z) :=
            ((hg _ hz).fderiv_right (m := 1) (by simp)).differentiableAt (by simp)
          have a2 : DifferentiableAt ℝ (fderiv ℝ v) (phx t C ℓ z) :=
            ((hv _ hz).fderiv_right (m := 1) (by simp)).differentiableAt (by simp)
          have a3 : ∀ i j : Fin 2, DifferentiableAt ℝ (fun x ↦ fderiv ℝ v x (e i) j)
              (phx t C ℓ z) := fun i j ↦ (EuclideanSpace.proj j : ℝ² →L[ℝ] ℝ).differentiableAt.comp
              _ (a2.clm_apply (differentiableAt_const _))
          have a4 : ∀ i : Fin 2, DifferentiableAt ℝ (fun x ↦ fderiv ℝ g x (e i)) (phx t C ℓ z) :=
            fun i ↦ a1.clm_apply (differentiableAt_const _)
          have a5 : DifferentiableAt ℝ
              (fun x ↦ (fderiv ℝ v x (e k) l + fderiv ℝ v x (e l) k) / (2 : ℝ)) (phx t C ℓ z) := by
            simp only [div_eq_mul_inv]
            exact ((a3 k l).add (a3 l k)).mul_const _
          exact a5.sub ((a4 k).mul (a4 l))
        have d2 : ∀ k l, ‖fderiv ℝ (fun x ↦ rtm2 t k i * rtm2 t l j * defect g v (phx t C ℓ x) k l)
            z‖ ≤ ℓ⁻¹ * (Cδ * R.β (phx t C ℓ z) * R.A) := fun k l ↦ by
          have a1 :=
            ((d1 k l).hasFDerivAt.comp z (phx_deriv t C ℓ z)).const_mul (rtm2 t k i * rtm2 t l j)
          have a2 :
              HasFDerivAt (fun x ↦ rtm2 t k i * rtm2 t l j * defect g v (phx t C ℓ x) k l) _ z := a1
          have b1 := abs_rtm2 ht k i
          have b2 := abs_rtm2 ht l j
          rw [a2.fderiv, norm_smul, Real.norm_eq_abs, abs_mul]
          have b3 : |rtm2 t k i| * |rtm2 t l j| ≤ 1 :=
            (mul_le_mul b1 b2 (abs_nonneg _) zero_le_one).trans (mul_one _).le
          have b4 : ‖(fderiv ℝ (fun x ↦ defect g v x k l) (phx t C ℓ z)).comp (ℓ⁻¹ • Jn.frL t)‖ ≤
              ℓ⁻¹ * (Cδ * R.β (phx t C ℓ z) * R.A) := by
            refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun d ↦ ?_
            have c1 := (fderiv ℝ (fun x ↦ defect g v x k l) (phx t C ℓ z)).le_opNorm (ℓ⁻¹ • fr t d)
            rw [norm_smul, norm_fr ht, Real.norm_of_nonneg (inv_nonneg.2 hℓ.le)] at c1
            refine c1.trans ?_
            calc
              _ ≤ Cδ * R.β (phx t C ℓ z) * R.A * (ℓ⁻¹ * ‖d‖) := by
                gcongr; exact H.fderiv_defect_le _ hz k l
              _ = _ := by ring
          calc _ ≤ 1 * (ℓ⁻¹ * (Cδ * R.β (phx t C ℓ z) * R.A)) := by gcongr
            _ = _ := one_mul _
        have d3 : ∀ k l,
            DifferentiableAt ℝ (fun x ↦ rtm2 t k i * rtm2 t l j * defect g v (phx t C ℓ x) k l) z :=
          fun k l ↦ (((d1 k l).comp z (phx_deriv t C ℓ z).differentiableAt).const_mul _)
        rw [e1.fderiv_eq]
        simp only [rotM, Fin.sum_univ_two] at d2 d3 ⊢
        have s0 : HasFDerivAt (fun x ↦ D ^ 2 * (rtm2 t 0 i * rtm2 t 0 j * defect g v (phx t C ℓ x) 0
            0 + rtm2 t 0 i * rtm2 t 1 j * defect g v (phx t C ℓ x) 0 1 + (rtm2 t 1 i * rtm2 t 0 j *
            defect g v (phx t C ℓ x) 1 0 + rtm2 t 1 i * rtm2 t 1 j * defect g v (phx t C ℓ x) 1 1)))
            _ z := (((d3 0 0).hasFDerivAt.add (d3 0 1).hasFDerivAt).add
            ((d3 1 0).hasFDerivAt.add (d3 1 1).hasFDerivAt)).const_mul (D ^ 2)
        rw [s0.fderiv, norm_smul, Real.norm_of_nonneg (sq_nonneg D)]
        have s2 := (norm_add_le _ _).trans
            (add_le_add ((norm_add_le _ _).trans (add_le_add (d2 0 0) (d2 0 1)))
            ((norm_add_le _ _).trans (add_le_add (d2 1 0) (d2 1 1))))
        calc _ ≤ D ^ 2 * _ := mul_le_mul_of_nonneg_left s2 (sq_nonneg D)
          _ = _ := by field_simp; ring }

/-- **The area.** -/
theorem volume_ph (ht : ‖t‖ = 1) (hℓ : 0 < ℓ)
    (S : Set ℝ²) : volume (phx t C ℓ ⁻¹' S) = ENNReal.ofReal (ℓ ^ 2) * volume S := by
  let L : ℝ² ≃ₗᵢ[ℝ] ℝ² := {
      toFun := fr t, invFun := un t, map_add' := fr_add t, map_smul' := fr_smul t,
      left_inv := un_fr ht, right_inv := fr_un ht, norm_map' := norm_fr ht }
  have h1 : phx t C ℓ ⁻¹' S = (fun z ↦ z + -C) ⁻¹' (L ⁻¹' ((fun x ↦ ℓ⁻¹ • x) ⁻¹' S)) := by
    ext z
    change ℓ⁻¹ • fr t (z - C) ∈ S ↔ ℓ⁻¹ • fr t (z + -C) ∈ S
    rw [sub_eq_add_neg]
  have h2 : volume (L ⁻¹' ((fun x ↦ ℓ⁻¹ • x) ⁻¹' S)) = volume ((fun x ↦ ℓ⁻¹ • x) ⁻¹' S) :=
    MeasurePreserving.measure_preimage_equiv (f := L.toHomeomorph.toMeasurableEquiv)
      L.measurePreserving _
  rw [h1, measure_preimage_add_right, h2, Measure.addHaar_preimage_smul volume (inv_ne_zero hℓ.ne')]
  congr 2
  rw [finrank_euclideanSpace_fin, inv_pow, inv_inv, abs_of_pos (by positivity)]

end

end Confinement
