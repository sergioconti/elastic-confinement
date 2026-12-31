/-
Copyright (c) 2026 Sergio Conti, Francesco Maggi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sergio Conti, Francesco Maggi
-/
import Confinement.Iteration.Basic
import Sobolev.Scaling

/-!
# Scaling

The pair `(F, V)` can be replaced by `s⁻¹ F(s ·)`, `s⁻¹ V(s ·)`. The first derivatives do not
change, and `A` is multiplied by `s`. So a pair which is periodic with period `ℓ` can be reduced to
the period `1` (`StepResult.unscale`), which is used for the first step, [CM], Proposition 3.1.
-/

open Set MeasureTheory
open scoped ContDiff NNReal ENNReal

namespace Confinement

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)

/-- The scaled function. -/
noncomputable def resc {E : Type*} [AddCommGroup E] [Module ℝ E] (s : ℝ) (f : ℝ² → E)
    (x : ℝ²) : E := s⁻¹ • f (s • x)

/-- The scaled region. -/
def Region.sc (s : ℝ) (R : Region) : Region := ⟨{x | s • x ∈ R.Ω}, fun x ↦ R.β (s • x), s * R.A⟩

section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {s : ℝ} (hs : s ≠ 0)

include hs

lemma resc_inv (f : ℝ² → E) : resc s⁻¹ (resc s f) = f := by
  funext x
  rw [resc, resc, smul_smul, smul_smul, inv_inv, mul_inv_cancel₀ hs, one_smul, one_smul]

lemma fderiv_resc (f : ℝ² → E) (x : ℝ²) : fderiv ℝ (resc s f) x = fderiv ℝ f (s • x) := by
  have h1 : resc s f = fun x ↦ s⁻¹ • (fun x ↦ f (s • x)) x := rfl
  have h2 : (fderiv ℝ fun x ↦ s⁻¹ • (fun x ↦ f (s • x)) x) x =
      s⁻¹ • fderiv ℝ (fun x ↦ f (s • x)) x := congrFun (fderiv_const_smul_field s⁻¹) x
  rw [h1, h2, fderiv_comp_smul, smul_smul, inv_mul_cancel₀ hs, one_smul]

lemma hess_resc (f : ℝ² → ℝ) (x : ℝ²)
    (i j : Fin 2) : hess (resc s f) x i j = s * hess f (s • x) i j := by
  rw [hess, hess]
  have h1 : (fun x ↦ fderiv ℝ (resc s f) x (e i)) = fun x ↦ (fun y ↦ fderiv ℝ f y (e i)) (s • x) :=
    funext fun x ↦ by rw [fderiv_resc hs]
  rw [h1, fderiv_comp_smul (f := fun y ↦ fderiv ℝ f y (e i))]
  rfl

lemma defect_resc (f : ℝ² → ℝ) (v : ℝ² → ℝ²) (x : ℝ²)
    (i j : Fin 2) : defect (resc s f) (resc s v) x i j = defect f v (s • x) i j := by
  rw [defect, defect, fderiv_resc hs, fderiv_resc hs]

omit hs in
lemma frob_mul (hs : 0 ≤ s) (H : Fin 2 → Fin 2 → ℝ) : (frob fun i j ↦ s * H i j) = s * frob H := by
  rw [frob, frob]
  simp only [mul_pow, ← Finset.mul_sum]
  rw [Real.sqrt_mul (sq_nonneg s), Real.sqrt_sq hs]

lemma lip_resc {C : ℝ≥0} {f : ℝ² → E} (h : LipschitzWith C f) : LipschitzWith C (resc s f) := by
  refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
  have h1 := h.dist_le_mul (s • x) (s • y)
  have h0 : 0 < ‖s‖ := norm_pos_iff.2 hs
  rw [dist_smul₀] at h1
  rw [resc, resc, dist_smul₀, norm_inv, inv_mul_le_iff₀ h0]
  linarith

lemma volume_sc (S : Set ℝ²) : volume {x | s • x ∈ S} = ENNReal.ofReal ((s ^ 2)⁻¹) * volume S := by
  have h := Measure.addHaar_preimage_smul (volume : Measure ℝ²) hs S
  rw [finrank_euclideanSpace_fin, abs_of_nonneg (by positivity)] at h
  exact h

end

/-- **Admissible pairs can be scaled.** -/
theorem Admissible.sc {δ Cδ s : ℝ} {F : ℝ² → ℝ} {V : ℝ² → ℝ²} {R : Region} (hs : 0 < s)
    (H : Admissible δ Cδ F V R) : Admissible δ Cδ (resc s F) (resc s V) (R.sc s) := by
  have hc : Continuous fun x : ℝ² ↦ s • x := continuous_const_smul s
  have hd : ContDiff ℝ ∞ fun x : ℝ² ↦ s • x := contDiff_const_smul s
  have hm : MapsTo (fun x : ℝ² ↦ s • x) (R.sc s).Ω R.Ω := fun x hx ↦ hx
  exact
    { isOpen := H.isOpen.preimage hc
      smooth_F := (H.smooth_F.comp hd.contDiffOn hm).const_smul s⁻¹
      smooth_V := (H.smooth_V.comp hd.contDiffOn hm).const_smul s⁻¹
      A_pos := mul_pos hs H.A_pos
      β_pos := fun q hq ↦ H.β_pos _ hq
      β_zero := fun q hq ↦ H.β_zero _ hq
      β_lip := fun q q' ↦ (H.β_lip _ _).trans (by
        rw [← smul_sub, norm_smul, Real.norm_of_nonneg hs.le]
        change _ ≤ s * R.A * _
        exact le_of_eq (by ring))
      hess_le := fun q hq ↦ by
        have e : hess (resc s F) q = fun i j ↦ s * hess F (s • q) i j :=
          funext fun i ↦ funext fun j ↦ hess_resc hs.ne' F q i j
        rw [e, frob_mul hs.le]
        exact mul_le_mul_of_nonneg_left (H.hess_le _ hq) hs.le
      defect_le := fun q hq ↦ by
        simp only [defect_resc hs.ne']
        exact H.defect_le _ hq
      fderiv_defect_le := fun q hq i j ↦ by
        have e : (fun x ↦ defect (resc s F) (resc s V) x i j) = fun x ↦
            (fun y ↦ defect F V y i j) (s • x) := funext fun x ↦ defect_resc hs.ne' F V x i j
        rw [e, fderiv_comp_smul (f := fun y ↦ defect F V y i j), norm_smul,
            Real.norm_of_nonneg hs.le]
        change _ ≤ Cδ * R.β (s • q) * (s * R.A)
        calc
          _ ≤ s * (Cδ * R.β (s • q) * R.A) :=
            mul_le_mul_of_nonneg_left (H.fderiv_defect_le _ hq i j) hs.le
          _ = _ := by ring }

lemma lat_sc {ℓ : ℝ} (hℓ : ℓ ≠ 0) (k : ℤ × ℤ) : ℓ⁻¹ • lat ℓ k = lat 1 k := by
  ext i
  revert i
  exact Fin.forall_fin_two.2 ⟨by simp [lat, hℓ], by simp [lat, hℓ]⟩

lemma square_sc {ℓ : ℝ} (hℓ : 0 < ℓ) (q : ℝ²) : ℓ⁻¹ • q ∈ square 1 ↔ q ∈ square ℓ := by
  refine forall_congr' fun i ↦ ?_
  change 0 < ℓ⁻¹ * q i ∧ ℓ⁻¹ * q i < 1 ↔ 0 < q i ∧ q i < ℓ
  rw [inv_mul_lt_iff₀ hℓ, mul_one]
  exact and_congr_left fun _ ↦
    ⟨fun h ↦ (pos_iff_pos_of_mul_pos h).1 (inv_pos.2 hℓ), fun h ↦ by positivity⟩

/-- **The step with period `ℓ`**, from the one with period `1`. -/
theorem StepResult.unscale {δ Cδ C α α' Cρ M B ℓ A : ℝ} {β : ℝ² → ℝ} {F : ℝ² → ℝ} {V : ℝ² → ℝ²}
    {f₁ : ℝ² → ℝ} {v₁ : ℝ² → ℝ²} {h : Fin 2 → Fin 2 → ℝ² → ℝ} {R' : ℕ → Region} (hℓ : 0 < ℓ)
    (H : StepResult δ Cδ C α α' Cρ M B (lat 1) (square 1) (resc ℓ F)
    (resc ℓ V) ⟨univ, fun x ↦ β (ℓ • x), ℓ * A⟩ f₁ v₁ h R') :
    StepResult δ Cδ C α α' Cρ M B (lat ℓ) (square ℓ) F V ⟨univ, β, A⟩ (resc ℓ⁻¹ f₁) (resc ℓ⁻¹ v₁)
    (fun i j q ↦ ℓ⁻¹ * h i j (ℓ⁻¹ • q)) fun n ↦ (R' n).sc ℓ⁻¹ := by
  have h0 := hℓ.ne'
  have i0 : ℓ⁻¹ ≠ 0 := inv_ne_zero h0
  have ip : 0 < ℓ⁻¹ := inv_pos.2 hℓ
  obtain ⟨f, hf⟩ : ∃ f, f = resc ℓ F := ⟨_, rfl⟩
  obtain ⟨v, hv⟩ : ∃ v, v = resc ℓ V := ⟨_, rfl⟩
  have eF : F = resc ℓ⁻¹ f := by rw [hf, resc_inv h0]
  have eV : V = resc ℓ⁻¹ v := by rw [hv, resc_inv h0]
  rw [← hf, ← hv] at H
  rw [eF, eV]
  have dF : (fun q ↦ resc ℓ⁻¹ f₁ q - resc ℓ⁻¹ f q) = resc ℓ⁻¹ fun x ↦ f₁ x - f x :=
    funext fun q ↦ (smul_sub _ _ _).symm
  have dV : (fun q ↦ resc ℓ⁻¹ v₁ q - resc ℓ⁻¹ v q) = resc ℓ⁻¹ fun x ↦ v₁ x - v x :=
    funext fun q ↦ (smul_sub _ _ _).symm
  have tr : ∀ q k, ℓ⁻¹ • (q - lat ℓ k) = ℓ⁻¹ • q - lat 1 k := fun q k ↦ by rw [smul_sub, lat_sc h0]
  have sq0 : volume (square ℓ) = ENNReal.ofReal (ℓ ^ 2) * volume (square 1) := by
    have := volume_sc i0 (square 1)
    rw [inv_pow, inv_inv] at this
    rw [← this]
    exact congrArg volume (Set.ext fun q ↦ (square_sc hℓ q).symm)
  have vol : ∀ S : Set ℝ², volume {q | ℓ⁻¹ • q ∈ S} = ENNReal.ofReal (ℓ ^ 2) * volume S :=
    fun S ↦ by
    rw [volume_sc i0, inv_pow, inv_inv]
  have hAs : ENNReal.ofReal ((ℓ * A) ^ 2) = ENNReal.ofReal (ℓ ^ 2) * ENNReal.ofReal (A ^ 2) := by
    rw [mul_pow, ENNReal.ofReal_mul (by positivity)]
  have hr : ∀ q i j, hess (resc ℓ⁻¹ f) q i j + ℓ⁻¹ * h i j (ℓ⁻¹ • q) =
      ℓ⁻¹ * (hess f (ℓ⁻¹ • q) i j + h i j (ℓ⁻¹ • q)) := fun q i j ↦ by rw [hess_resc i0, mul_add]
  exact
    { lip_F := by
        rw [dF]
        exact lip_resc i0 H.lip_F
      lip_V := by
        rw [dV]
        exact lip_resc i0 H.lip_V
      eq_off := fun q hq ↦ (hq (mem_univ q)).elim
      per := fun k q ↦ by
        obtain ⟨p1, p2, p3⟩ := H.per k (ℓ⁻¹ • q)
        have e : ℓ⁻¹ • (q + lat ℓ k) = ℓ⁻¹ • q + lat 1 k := by rw [smul_add, lat_sc h0]
        refine ⟨?_, ?_, fun i j ↦ ?_⟩
        · rw [congrFun dF, congrFun dF, resc, resc, e, p1]
        · rw [congrFun dV, congrFun dV, resc, resc, e, p2]
        · rw [e, p3]
      admissible := fun n ↦ (H.admissible n).sc ip
      bounded := fun n ↦ by
        obtain ⟨C, hC⟩ := isBounded_iff_forall_norm_le.1 (H.bounded n)
        refine isBounded_iff_forall_norm_le.2 ⟨ℓ * C, fun q hq ↦ ?_⟩
        have := hC _ hq
        rwa [norm_smul, Real.norm_of_nonneg ip.le, inv_mul_le_iff₀ hℓ] at this
      subset := fun n ↦ subset_univ _
      β_le := fun n q ↦ H.β_le n _
      disjoint := fun n k n' k' hn ↦ by
        refine Set.disjoint_left.2 fun q h1 h2 ↦ Set.disjoint_left.1 (H.disjoint n k n' k' hn)
          (show ℓ⁻¹ • q ∈ {q | q - lat 1 k ∈ (R' n).Ω} from ?_) ?_
        · change ℓ⁻¹ • (q - lat ℓ k) ∈ (R' n).Ω at h1
          rw [tr] at h1
          exact h1
        · change ℓ⁻¹ • (q - lat ℓ k') ∈ (R' n').Ω at h2
          rw [tr] at h2
          exact h2
      exact := by
        have h1 : ∀ᵐ q : ℝ², (fun x ↦ x ∈ (univ : Set ℝ²) → (∀ n k, x - lat 1 k ∉ (R' n).Ω) →
            ∀ i j, defect f₁ v₁ x i j = 0) (ℓ⁻¹ • q) := by
          have h2 := H.exact
          rw [ae_iff] at h2 ⊢
          exact (vol _).trans (by rw [h2, mul_zero])
        filter_upwards [h1] with q h1 _ hq i j
        rw [defect_resc i0]
        refine h1 (mem_univ _) (fun n k hk ↦ hq n k ?_) i j
        change ℓ⁻¹ • (q - lat ℓ k) ∈ (R' n).Ω
        rwa [tr]
      sum_P := by
        have e : ∀ n, ENNReal.ofReal (((R' n).sc ℓ⁻¹).A ^ 2) * volume ((R' n).sc ℓ⁻¹).Ω =
            ENNReal.ofReal ((R' n).A ^ 2) * volume (R' n).Ω := fun n ↦ by
          change ENNReal.ofReal ((ℓ⁻¹ * (R' n).A) ^ 2) * volume {q | ℓ⁻¹ • q ∈ (R' n).Ω} = _
          rw [vol, ← mul_assoc, ← ENNReal.ofReal_mul (by positivity)]
          congr 2
          field_simp
        simp only [e]
        refine H.sum_P.trans (le_of_eq ?_)
        change _ * (ENNReal.ofReal ((ℓ * A) ^ 2) * _) = _
        rw [hAs, sq0]
        ring
      sum_volume := by
        have e : ∀ n, volume ((R' n).sc ℓ⁻¹).Ω = ENNReal.ofReal (ℓ ^ 2) * volume (R' n).Ω :=
          fun n ↦ vol _
        simp only [e]
        rw [ENNReal.tsum_mul_left, sq0]
        calc
          _ ≤ ENNReal.ofReal (ℓ ^ 2) * (ENNReal.ofReal α' * volume (square 1)) :=
            mul_le_mul_right H.sum_volume _
          _ = _ := by ring
      h_int := fun i j ↦ by
        have h1 := (H.h_int i j)
        have h2 : LocallyIntegrable fun q ↦ h i j (ℓ⁻¹ • q) := by
          rw [locallyIntegrable_iff] at h1 ⊢
          intro K hK
          have h3 := h1 _ (hK.smul ℓ⁻¹)
          have h4 :=
            (integrableOn_image_iff_integrableOn_abs_det_fderiv_smul volume hK.measurableSet
              (f := fun q : ℝ² ↦ ℓ⁻¹ • q) (f' := fun _ ↦ ℓ⁻¹ • ContinuousLinearMap.id ℝ ℝ²)
              (fun x _ ↦ ((hasFDerivAt_id x).const_smul ℓ⁻¹).hasFDerivWithinAt)
              (fun x _ y _ hxy ↦ smul_right_injective _ i0 hxy) (h i j)).1 h3
          have h5 : ContinuousLinearMap.det (ℓ⁻¹ • ContinuousLinearMap.id ℝ ℝ²) ≠ 0 := by
            rw [ContinuousLinearMap.det, ContinuousLinearMap.toLinearMap_smul, LinearMap.det_smul]
            simp [h0]
          exact (integrable_smul_iff (abs_ne_zero.2 h5) _).1 h4
        exact h2.smul ℓ⁻¹
      h_off := fun q hq ↦ (hq (mem_univ q)).elim
      h_weak := fun i j ↦ by
        have h1 := Sobolev.HasWeakPartialDeriv.comp_affine (x₀ := 0) ip (H.h_weak i j)
        have e : ∀ q, fderiv ℝ (fun x ↦ resc ℓ⁻¹ f₁ x - resc ℓ⁻¹ f x) q (e i) =
            fderiv ℝ (fun x ↦ f₁ x - f x) (0 + ℓ⁻¹ • q) (Confinement.e i) := fun q ↦ by
          rw [dF, fderiv_resc i0, zero_add]
        simp only [e]
        simp only [zero_add, preimage_univ] at h1 ⊢
        exact h1
      h_eq := fun n q hq i j ↦ by
        rw [hr, hess_resc i0, H.h_eq n _ hq]
      weak := fun s hs ↦ by
        have e : {q | q ∈ square ℓ ∧ (∀ n k, q - lat ℓ k ∉ ((R' n).sc ℓ⁻¹).Ω) ∧ s < frob fun i j ↦
            hess (resc ℓ⁻¹ f) q i j + ℓ⁻¹ * h i j (ℓ⁻¹ • q)} = {q | ℓ⁻¹ • q ∈ {x | x ∈ square 1 ∧
            (∀ n k, x - lat 1 k ∉ (R' n).Ω) ∧ ℓ * s < frob fun i j ↦ hess f x i j + h i j x}} := by
          ext q
          refine and_congr (square_sc hℓ q).symm
            (and_congr (forall_congr' fun n ↦ forall_congr' fun k ↦ ?_) ?_)
          · change ℓ⁻¹ • (q - lat ℓ k) ∉ (R' n).Ω ↔ _
            rw [tr]
          · simp only [hr]
            rw [frob_mul ip.le, lt_inv_mul_iff₀ hℓ]
        rw [e, vol]
        have h1 := H.weak (ℓ * s) (by positivity)
        change _ ≤ _ * (ENNReal.ofReal ((ℓ * A) ^ 2) * _) at h1
        rw [hAs, mul_pow, ENNReal.ofReal_mul (by positivity)] at h1
        rw [sq0]
        calc
          _ = ENNReal.ofReal (ℓ ^ 2) * ENNReal.ofReal (s ^ 2) * volume {x | x ∈ square 1 ∧ (∀ n k,
              x - lat 1 k ∉ (R' n).Ω) ∧ ℓ * s < frob fun i j ↦ hess f x i j + h i j x} := by ring
          _ ≤ _ := h1
          _ = _ := by ring }

end Confinement
