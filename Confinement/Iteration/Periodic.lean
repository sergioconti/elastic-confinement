/-
Copyright (c) 2026 Sergio Conti, Francesco Maggi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sergio Conti, Francesco Maggi
-/
import Confinement.Iteration.Lattice
import Confinement.Iteration.Limit
import Confinement.Reduction.Periodic
import Confinement.Tools.Weak

/-!
# The periodic exact pair

[CM], Section 3.1. After the first step, which is periodic, we correct the pair on each of the
sets, and glue all lattice translates of the corrections.
-/

open MeasureTheory Set Filter Topology
open scoped ContDiff NNReal ENNReal

namespace Confinement

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)

private lemma locallyIntegrable_of_balls {g : ℝ² → ℝ} (hg : AEStronglyMeasurable g)
    (h : ∀ r : ℝ, ∫⁻ x in Metric.closedBall 0 r, ‖g x‖ₑ ≠ ⊤) : LocallyIntegrable g := by
  refine locallyIntegrable_iff.2 fun K hK ↦ ?_
  obtain ⟨r, hr⟩ := hK.isBounded.subset_closedBall (0 : ℝ²)
  exact IntegrableOn.mono_set ⟨hg.restrict, (h r).lt_top⟩ hr

private lemma lintegral_ball_ne_top {g : ℝ² → ℝ} (hg : LocallyIntegrable g) (r : ℝ) :
    ∫⁻ x in Metric.closedBall 0 r, ‖g x‖ₑ ≠ ⊤ :=
  (hg.integrableOn_isCompact (isCompact_closedBall (0 : ℝ²) r)).2.ne

/-- Weak derivatives of a sum of three functions. -/
private lemma weak_add_three {j : Fin 2} {g₁ g₂ g₃ f₁ f₂ f₃ f : ℝ² → ℝ}
    (h₁ : HasWeakPartialDeriv j g₁ f₁ univ) (h₂ : HasWeakPartialDeriv j g₂ f₂ univ)
    (h₃ : HasWeakPartialDeriv j g₃ f₃ univ) (hg₁ : LocallyIntegrable g₁)
    (hg₂ : LocallyIntegrable g₂) (hg₃ : LocallyIntegrable g₃) (hf₁ : LocallyIntegrable f₁)
    (hf₂ : LocallyIntegrable f₂) (hf₃ : LocallyIntegrable f₃)
    (hf : ∀ᵐ x, f x = f₁ x + f₂ x + f₃ x) :
    HasWeakPartialDeriv j (fun x ↦ g₁ x + g₂ x + g₃ x) f univ := by
  have key : ∀ u₁ u₂ u₃ : ℝ² → ℝ, LocallyIntegrable u₁ → LocallyIntegrable u₂ →
      LocallyIntegrable u₃ → (∀ n : Fin 3, LocallyIntegrable (![u₁, u₂, u₃] n)) := by
    intro u₁ u₂ u₃ a b c n
    fin_cases n <;> simpa
  have hg := key g₁ g₂ g₃ hg₁ hg₂ hg₃
  have hf' := key f₁ f₂ f₃ hf₁ hf₂ hf₃
  refine hasWeakPartialDeriv_tsum (g := ![g₁, g₂, g₃]) (f := ![f₁, f₂, f₃]) (fun n ↦ ?_)
    (fun n ↦ (hg n).aestronglyMeasurable) (fun n ↦ (hf' n).aestronglyMeasurable) (fun r ↦ ?_)
    (fun r ↦ ?_) (.of_forall fun x ↦ ?_) ?_
  · fin_cases n <;> simpa
  · rw [tsum_fintype]
    exact ENNReal.sum_ne_top.2 fun n _ ↦ lintegral_ball_ne_top (hg n) r
  · rw [tsum_fintype]
    exact ENNReal.sum_ne_top.2 fun n _ ↦ lintegral_ball_ne_top (hf' n) r
  · simp [tsum_fintype, Fin.sum_univ_three]
  · filter_upwards [hf] with x hx
    simp [tsum_fintype, Fin.sum_univ_three, hx]

private lemma locallyIntegrable_fderiv {f : ℝ² → ℝ} {K : ℝ≥0} (hf : LipschitzWith K f) (i : Fin 2) :
    LocallyIntegrable fun q ↦ fderiv ℝ f q (e i) := by
  refine (locallyIntegrable_const (K : ℝ)).mono
    (measurable_fderiv_apply_const ℝ _ _).aestronglyMeasurable (.of_forall fun q ↦ ?_)
  refine (ContinuousLinearMap.le_opNorm _ _).trans ?_
  simpa [e] using norm_fderiv_le_of_lipschitz ℝ hf (x₀ := q)

lemma contDiff_pd {F : ℝ² → ℝ} (hF : ContDiff ℝ ∞ F) (i : Fin 2) :
    ContDiff ℝ ∞ fun x ↦ fderiv ℝ F x (e i) :=
  (hF.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const

lemma continuous_hess {F : ℝ² → ℝ} (hF : ContDiff ℝ ∞ F) (i j : Fin 2) :
    Continuous fun q ↦ hess F q i j :=
  (contDiff_pd (contDiff_pd hF i) j).continuous

lemma hess_per {F : ℝ² → ℝ} {t : ℝ²} (h : ∀ q, F (q + t) = F q) (q : ℝ²) :
    hess F (q + t) = hess F q := by
  have h1 : ∀ x, fderiv ℝ F (x + t) = fderiv ℝ F x := fun x ↦ by
    rw [← fderiv_comp_add_right]
    exact congrArg (fun g ↦ fderiv ℝ g x) (funext h)
  ext i j
  rw [hess, ← fderiv_comp_add_right (f := fun x ↦ fderiv ℝ F x (e i)), hess]
  simp only [h1]

theorem exists_periodic {δ Cδ C α α' Cρ M B M' B' ℓ b A : ℝ} {K₁ : ℝ≥0∞} (hK₁ : K₁ ≠ ⊤)
    (hℓ : 0 < ℓ) {F₀ : ℝ² → ℝ} {V₀ : ℝ² → ℝ²} {T : ℤ × ℤ → ℝ²} (hF₀ : ContDiff ℝ ∞ F₀)
    {K₂ K₃ : ℝ≥0} (hlF : LipschitzWith K₂ F₀) (hlV : LipschitzWith K₃ V₀)
    (hpF : ∀ k q, F₀ (q + lat ℓ k) = F₀ q) (hpV : ∀ k q, V₀ (q + lat ℓ k) = V₀ q + T k)
    {F₁ : ℝ² → ℝ} {V₁ : ℝ² → ℝ²} {h₁ : Fin 2 → Fin 2 → ℝ² → ℝ} {R : ℕ → Region}
    (H : StepResult δ Cδ C α α' Cρ M B (lat ℓ) (square ℓ) F₀ V₀ ⟨univ, fun _ ↦ b, A⟩ F₁ V₁ h₁ R)
    {G : ℕ → ℝ² → ℝ} {W : ℕ → ℝ² → ℝ²} {g : ℕ → Fin 2 → Fin 2 → ℝ² → ℝ}
    (I : ∀ n, IsCorrection C Cρ M' B' K₁ F₁ V₁ (R n) (G n) (W n) (g n)) :
    ∃ (F : ℝ² → ℝ) (V : ℝ² → ℝ²),
      LipschitzWith (2 * (4 * C * B').toNNReal) (fun q ↦ F q - F₁ q) ∧
      LipschitzWith (2 * (4 * C * B' * (M' + 4 * C * B' + B')).toNNReal) (fun q ↦ V q - V₁ q) ∧
      (∀ᵐ q, ∀ i j, defect F V q i j = 0) ∧
      (∀ k q, F (q + lat ℓ k) = F q ∧ V (q + lat ℓ k) = V q + T k) ∧ HasWeakL2Hessian F ℓ := by
  have hD := volume_square_ne_top (ℓ := ℓ)
  set P₀ : ℝ≥0∞ := ENNReal.ofReal (A ^ 2) * volume (square ℓ) with hP₀
  have hP₀' : P₀ ≠ ⊤ := ENNReal.mul_ne_top ENNReal.ofReal_ne_top hD
  -- the first step is periodic
  have pF : ∀ k q, F₁ (q + lat ℓ k) = F₁ q := fun k q ↦ by
    have := (H.per k q).1
    rw [hpF] at this
    linarith
  have pV : ∀ k q, V₁ (q + lat ℓ k) = V₁ q + T k := fun k q ↦ by
    have := (H.per k q).2.1
    rw [hpV, sub_eq_iff_eq_add] at this
    rw [this]
    abel
  have ph : ∀ k q i j, h₁ i j (q + lat ℓ k) = h₁ i j q := fun k q ↦ (H.per k q).2.2
  -- the translates
  let U : ℕ × ℤ × ℤ → Set ℝ² := fun x ↦ {q | q - lat ℓ x.2 ∈ (R x.1).Ω}
  let g' : ℕ × ℤ × ℤ → Fin 2 → Fin 2 → ℝ² → ℝ := fun x i j q ↦ g x.1 i j (q - lat ℓ x.2)
  have hUo : ∀ x, IsOpen (U x) := fun x ↦
    (H.admissible x.1).isOpen.preimage (by fun_prop : Continuous fun q : ℝ² ↦ q - lat ℓ x.2)
  have hU : Pairwise fun x y ↦ Disjoint (U x) (U y) := fun x y hxy ↦
    H.disjoint x.1 x.2 y.1 y.2 hxy
  have hmg : ∀ x i j, AEStronglyMeasurable (g' x i j) := fun x i j ↦
    ((I x.1).meas i j).comp_quasiMeasurePreserving
      (measurePreserving_sub_right volume (lat ℓ x.2)).quasiMeasurePreserving
  have hsub : ∀ (Φ : ℝ² → ℝ) (t : ℝ²) (K : ℝ≥0), LipschitzWith K Φ →
      LipschitzWith K fun q ↦ Φ (q - t) := fun Φ t K hΦ ↦
    LipschitzWith.of_dist_le_mul fun q q' ↦ by simpa using hΦ.dist_le_mul (q - t) (q' - t)
  have hsub' : ∀ (Φ : ℝ² → ℝ²) (t : ℝ²) (K : ℝ≥0), LipschitzWith K Φ →
      LipschitzWith K fun q ↦ Φ (q - t) := fun Φ t K hΦ ↦
    LipschitzWith.of_dist_le_mul fun q q' ↦ by simpa using hΦ.dist_le_mul (q - t) (q' - t)
  -- the integrals on bounded sets
  have hgint : ∀ i j (r : ℝ), ∑' x, ∫⁻ q in Metric.closedBall 0 r, ‖g' x i j q‖ₑ ≠ ⊤ := by
    intro i j r
    obtain ⟨J, hJ⟩ := exists_finset_cover hℓ r
    have h1 : ∑' n, ∫⁻ q, ‖g n i j q‖ₑ ≠ ⊤ := by
      refine ne_top_of_le_ne_top ?_ (tsum_le_tsum fun n ↦ (I n).h_int i j)
      rw [ENNReal.tsum_mul_left, ENNReal.tsum_mul_left, tsum_add]
      refine ENNReal.mul_ne_top hK₁ (ENNReal.mul_ne_top (by simp) (ENNReal.add_ne_top.2
        ⟨ne_top_of_le_ne_top ?_ H.sum_P, ne_top_of_le_ne_top ?_ H.sum_volume⟩))
      · exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top hP₀'
      · exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top hD
    have h2 : ∀ x, ∫⁻ q in Metric.closedBall 0 r, ‖g' x i j q‖ₑ ≤
        ∑ a ∈ J, ∫⁻ q in {q | q - lat ℓ a ∈ squarec ℓ}, ‖g' x i j q‖ₑ := by
      intro x
      exact (lintegral_mono_set hJ).trans (setLIntegral_biUnion_le J _ _)
    refine ne_top_of_le_ne_top ?_ (tsum_le_tsum h2)
    rw [Summable.tsum_finsetSum fun _ _ ↦ CompleteLattice.summable]
    refine ENNReal.sum_ne_top.2 fun a _ ↦ ne_top_of_le_ne_top h1 ?_
    rw [tsum_prod (f := fun n k ↦ ∫⁻ q in {q | q - lat ℓ a ∈ squarec ℓ}, ‖g' (n, k) i j q‖ₑ)]
    exact tsum_le_tsum fun n ↦ tsum_lintegral_le hℓ (g := fun q ↦ ‖g n i j q‖ₑ)
      ((I n).meas i j).eNorm a
  obtain ⟨F, V, h', a1, a2, a3, a4, a5, a6⟩ := exists_glue hUo hU (F := F₁) (V := V₁)
    (Fn := fun x q ↦ F₁ q + (G x.1 (q - lat ℓ x.2) - F₁ (q - lat ℓ x.2)))
    (Vn := fun x q ↦ V₁ q + (W x.1 (q - lat ℓ x.2) - V₁ (q - lat ℓ x.2))) (hn := g')
    (fun x ↦ by simpa using hsub _ (lat ℓ x.2) _ (I x.1).lip_F)
    (fun x ↦ by simpa using hsub' _ (lat ℓ x.2) _ (I x.1).lip_V)
    (fun x q hq ↦ by
      obtain ⟨b1, b2, b3⟩ := (I x.1).off _ hq
      exact ⟨by simp only [b1, sub_self, add_zero], by simp only [b2, sub_self, add_zero], b3⟩)
    hmg hgint (fun x i j ↦ by
      have h1 := ((I x.1).h_weak i j).comp_sub (lat ℓ x.2)
      simp only [add_sub_cancel_left]
      convert h1 using 2 with q
      rw [fderiv_comp_sub (f := fun y ↦ G x.1 y - F₁ y)])
  have pF' : ∀ k q, F₁ (q - lat ℓ k) = F₁ q := fun k q ↦ by
    rw [← pF k (q - lat ℓ k), sub_add_cancel]
  have pV' : ∀ k q, V₁ (q - lat ℓ k) = V₁ q - T k := fun k q ↦ by
    rw [eq_sub_iff_add_eq, ← pV k (q - lat ℓ k), sub_add_cancel]
  -- the values in the translates
  have vF : ∀ x, ∀ q ∈ U x, F q = G x.1 (q - lat ℓ x.2) := fun x q hq ↦ by
    rw [(a3 x q hq).1, pF' x.2 q]
    ring
  have vV : ∀ x, ∀ q ∈ U x, V q = W x.1 (q - lat ℓ x.2) + T x.2 := fun x q hq ↦ by
    rw [(a3 x q hq).2.1, pV' x.2 q]
    abel
  have lF₁ : LipschitzWith (K₂ + (C * B).toNNReal) F₁ := by simpa using hlF.add H.lip_F
  have lV₁ : LipschitzWith (K₃ + (C * B * (M + B)).toNNReal) V₁ := by simpa using hlV.add H.lip_V
  have lF : LipschitzWith (K₂ + (C * B).toNNReal + 2 * (4 * C * B').toNNReal) F
     := by simpa using lF₁.add a1
  refine ⟨F, V, a1, a2, ?_, fun k q ↦ ?_, ?_⟩
  · -- exactness
    have h1 : ∀ᵐ q, ∀ x : ℕ × ℤ × ℤ, q - lat ℓ x.2 ∈ (R x.1).Ω →
        ∀ i j, defect (G x.1) (W x.1) (q - lat ℓ x.2) i j = 0 := ae_all_iff.2 fun x ↦
      (measurePreserving_sub_right volume (lat ℓ x.2)).quasiMeasurePreserving.ae
        (p := fun q ↦ q ∈ (R x.1).Ω → ∀ i j, defect (G x.1) (W x.1) q i j = 0) (I x.1).exact
    have h2 := ae_defect_congr lF₁ a1 lV₁ a2 (s := (⋃ x, U x)ᶜ)
      (MeasurableSet.iUnion fun x ↦ (hUo x).measurableSet).compl
      fun q hq ↦ ⟨(a4 q (by simpa using hq)).1, (a4 q (by simpa using hq)).2.1⟩
    filter_upwards [h1, h2, H.exact] with q e1 e2 e3 i j
    by_cases hc : ∃ x, q ∈ U x
    · obtain ⟨x, hx⟩ := hc
      rw [defect_congr (F := fun q ↦ G x.1 (q - lat ℓ x.2))
        (V := fun q ↦ W x.1 (q - lat ℓ x.2) + T x.2) (hUo x)
        (fun q hq ↦ ⟨vF x q hq, vV x q hq⟩) q hx, ← e1 x hx i j]
      simp only [defect, fderiv_add_const, fderiv_comp_sub]
    · push Not at hc
      rw [e2 (by simpa using hc)]
      exact e3 (mem_univ q) (fun n k ↦ hc (n, k)) i j
  · -- periodicity
    by_cases hc : ∃ x, q ∈ U x
    · obtain ⟨x, hx⟩ := hc
      have h1 : q + lat ℓ k - lat ℓ (x.2 + k) = q - lat ℓ x.2 := by rw [lat_add]; abel
      have hx' : q + lat ℓ k ∈ U (x.1, x.2 + k) := by
        change q + lat ℓ k - lat ℓ (x.2 + k) ∈ (R x.1).Ω
        rw [h1]
        exact hx
      have hT : T (x.2 + k) = T x.2 + T k := by
        have b1 := hpV (x.2 + k) 0
        rw [lat_add, ← add_assoc, hpV, hpV, add_assoc] at b1
        exact (add_left_cancel b1).symm
      rw [vF _ _ hx', vF _ _ hx, vV _ _ hx', vV _ _ hx]
      simp only [h1, hT, true_and]
      abel
    · push Not at hc
      have hc' : ∀ x, q + lat ℓ k ∉ U x := fun x hx ↦ hc (x.1, x.2 - k) (by
        change q - lat ℓ (x.2 - k) ∈ (R x.1).Ω
        have h1 : q - lat ℓ (x.2 - k) = q + lat ℓ k - lat ℓ x.2 := by rw [lat_sub]; abel
        rw [h1]
        exact hx)
      rw [(a4 _ hc').1, (a4 _ hc').2.1, (a4 _ hc).1, (a4 _ hc).2.1, pF, pV]
      exact ⟨rfl, rfl⟩
  · -- the Hessian
    have hh' : ∀ i j, LocallyIntegrable (h' i j) := by
      intro i j
      have hm : AEStronglyMeasurable (h' i j) := by
        rw [a6 i j]
        refine aestronglyMeasurable_of_tendsto_ae atTop
          (f := fun (I : Finset (ℕ × ℤ × ℤ)) q ↦ ∑ x ∈ I, g' x i j q) (fun I ↦ by
            have := I.aestronglyMeasurable_sum (f := fun x ↦ g' x i j) fun x _ ↦ hmg x i j
            convert this using 1
            ext q
            simp) (.of_forall fun q ↦ ?_)
        have hs : {x | g' x i j q ≠ 0}.Subsingleton := by
          intro x hx y hy
          by_contra hxy
          exact (hU hxy).le_bot ⟨by_contra fun h ↦ hx (((I x.1).off _ h).2.2 i j),
            by_contra fun h ↦ hy (((I y.1).off _ h).2.2 i j)⟩
        have hs' : Summable fun x ↦ g' x i j q := summable_of_hasFiniteSupport hs.finite
        exact hs'.hasSum
      refine locallyIntegrable_of_balls hm fun r ↦ ne_top_of_le_ne_top (hgint i j r) ?_
      rw [← lintegral_tsum fun x ↦ (hmg x i j).restrict.eNorm, a6 i j]
      exact lintegral_mono fun q ↦ eNorm_tsum_le_tsum_eNorm
    have hcH := fun i j ↦ (continuous_hess hF₀ i j).locallyIntegrable (μ := (volume : Measure ℝ²))
    refine ⟨fun i j q ↦ hess F₀ q i j + h₁ i j q + h' i j q,
      fun i j ↦ ((hcH i j).add (H.h_int i j)).add (hh' i j), fun i j ↦ ?_, ?_⟩
    · refine weak_add_three (hasWeakPartialDeriv_iff.2
        (DeGiorgi.HasWeakPartialDeriv.of_contDiff isOpen_univ
          ((contDiff_pd hF₀ i).of_le (by simp)))) (H.h_weak i j) (a5 i j) (hcH i j) (H.h_int i j)
        (hh' i j) (locallyIntegrable_fderiv hlF i) (locallyIntegrable_fderiv H.lip_F i)
        (locallyIntegrable_fderiv a1 i) ?_
      filter_upwards [hlF.ae_differentiableAt (μ := (volume : Measure ℝ²)),
        lF₁.ae_differentiableAt (μ := (volume : Measure ℝ²)),
        lF.ae_differentiableAt (μ := (volume : Measure ℝ²))] with q b1 b2 b3
      rw [fderiv_fun_sub b2 b1, fderiv_fun_sub b3 b2]
      simp
    · -- the weak estimate
      have key : ∀ σ : ℝ, 0 < σ → ENNReal.ofReal (σ ^ 2) * volume {q | q ∈ square ℓ ∧
          σ < frob fun i j ↦ hess F₀ q i j + h₁ i j q + h' i j q} ≤
          ENNReal.ofReal Cρ * P₀ + ENNReal.ofReal Cρ * (2 * (ENNReal.ofReal α * P₀)) := by
        intro σ hσ
        let E : ℕ → Set ℝ² := fun n ↦
          {q | q ∈ (R n).Ω ∧ σ < frob fun i j ↦ hess F₁ q i j + g n i j q}
        have h1 : {q | q ∈ square ℓ ∧ σ < frob fun i j ↦ hess F₀ q i j + h₁ i j q + h' i j q} ⊆
            {q | q ∈ square ℓ ∧ (∀ n k, q - lat ℓ k ∉ (R n).Ω) ∧
              σ < frob fun i j ↦ hess F₀ q i j + h₁ i j q} ∪
            ⋃ n, ⋃ k, {q | q ∈ square ℓ ∧ q - lat ℓ k ∈ E n} := by
          rintro q ⟨hq, hqσ⟩
          by_cases hc : ∃ x, q ∈ U x
          · obtain ⟨x, hx⟩ := hc
            refine Or.inr (mem_iUnion.2 ⟨x.1, mem_iUnion.2 ⟨x.2, hq, hx, ?_⟩⟩)
            refine hqσ.trans_le (le_of_eq (congrArg frob (funext fun i ↦ funext fun j ↦ ?_)))
            have b1 := (a3 x q hx).2.2 i j
            have b2 := H.h_eq x.1 _ hx i j
            have b3 := hess_per (hpF x.2) (q - lat ℓ x.2)
            have b4 := ph x.2 (q - lat ℓ x.2) i j
            rw [sub_add_cancel] at b3 b4
            rw [b1, ← b2, b3, b4]
          · push Not at hc
            refine Or.inl ⟨hq, fun n k ↦ hc (n, k), ?_⟩
            simpa [(a4 q hc).2.2] using hqσ
        calc _ ≤ ENNReal.ofReal (σ ^ 2) * (volume {q | q ∈ square ℓ ∧
              (∀ n k, q - lat ℓ k ∉ (R n).Ω) ∧ σ < frob fun i j ↦ hess F₀ q i j + h₁ i j q} +
              ∑' n, volume (E n)) := by
              gcongr
              refine (measure_mono h1).trans ((measure_union_le _ _).trans ?_)
              gcongr
              refine (measure_iUnion_le _).trans (tsum_le_tsum fun n ↦ ?_)
              exact (measure_iUnion_le _).trans (tsum_volume_le hℓ (E n))
          _ ≤ _ := by
              rw [mul_add, ← ENNReal.tsum_mul_left]
              refine add_le_add (H.weak σ hσ) ?_
              refine (tsum_le_tsum fun n ↦ (I n).weak σ hσ).trans ?_
              rw [ENNReal.tsum_mul_left, ENNReal.tsum_mul_left]
              gcongr
              exact H.sum_P
      refine ⟨(ENNReal.ofReal Cρ * P₀ +
        ENNReal.ofReal Cρ * (2 * (ENNReal.ofReal α * P₀))).toReal, fun σ hσ ↦ ?_⟩
      have h1 := ENNReal.toReal_mono (ENNReal.add_ne_top.2
        ⟨ENNReal.mul_ne_top ENNReal.ofReal_ne_top hP₀', ENNReal.mul_ne_top ENNReal.ofReal_ne_top
          (ENNReal.mul_ne_top (by simp) (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hP₀'))⟩)
        (key σ hσ)
      rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (sq_nonneg σ)] at h1
      exact h1

end Confinement
