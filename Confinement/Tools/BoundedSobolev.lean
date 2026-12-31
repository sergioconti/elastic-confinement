/-
Copyright (c) 2026 Sergio Conti, Francesco Maggi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sergio Conti, Francesco Maggi
-/
import Confinement.Statement
import Sobolev.LipschitzWeak
import Sobolev.SecondOrder

/-!
# Bounded functions with weak derivatives in `L¹_loc`

We fix a locally integrable function `N ≥ 0` on `ℝ²`, and consider the bounded functions `g` with
weak derivatives `|∂_l g| ≤ C N`. They form an algebra (`BdSob.mul`), and `1/g` is in the class if
`g` is bounded from below (`BdSob.inv`). All proofs are by mollification.
-/

open MeasureTheory Set Filter Topology
open scoped ENNReal ContDiff Convolution

namespace Confinement

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)

/-! ### Mollification at the scales `1 / (n + 1)` -/

/-- The mollification of `g` at the scale `1 / (n + 1)`. -/
noncomputable def mo (n : ℕ) (g : ℝ² → ℝ) : ℝ² → ℝ :=
  (DeGiorgi.shrinkingBump (d := 2) n).normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] g

variable {g g' : ℝ² → ℝ}

lemma contDiff_mo (hg : LocallyIntegrable g) (n : ℕ) : ContDiff ℝ ∞ (mo n g) :=
  Sobolev.contDiff_mollify hg n

/-- The mollification has values in the same interval. -/
lemma abs_mo_sub_le {n : ℕ} {z ε : ℝ} (hg : Measurable g) {x : ℝ²}
    (h : ∀ y, dist y x < ((n : ℝ) + 1)⁻¹ → |g y - z| ≤ ε) : |mo n g x - z| ≤ ε := by
  have hε : 0 ≤ ε := (abs_nonneg _).trans (h x (by rw [dist_self]; positivity))
  exact dist_convolution_le (R := ((n : ℝ) + 1)⁻¹) hε
    ((DeGiorgi.shrinkingBump (d := 2) n).support_normed_eq.le)
    (DeGiorgi.shrinkingBump (d := 2) n).nonneg_normed
    (DeGiorgi.shrinkingBump (d := 2) n).integral_normed hg.aestronglyMeasurable
    fun y hy ↦ h y hy

lemma abs_mo_le {n : ℕ} {K : ℝ} (hg : Measurable g) (h : ∀ x, |g x| ≤ K) (x : ℝ²) :
    |mo n g x| ≤ K := by
  simpa using abs_mo_sub_le (n := n) (z := 0) hg (x := x) fun y _ ↦ by simpa using h y

lemma pd_mo {h : ℝ² → ℝ} {l : Fin 2} (hg : LocallyIntegrable g)
    (hw : HasWeakPartialDeriv l h g univ) (n : ℕ) (x : ℝ²) :
    fderiv ℝ (mo n g) x (EuclideanSpace.single l 1) = mo n h x :=
  congrFun (Sobolev.pdC_convolution_eq_of_hasWeakPartialDeriv
    (DeGiorgi.shrinkingBump (d := 2) n).contDiff_normed
    (DeGiorgi.shrinkingBump (d := 2) n).hasCompactSupport_normed hg hw) x

lemma ae_tendsto_mo (hg : LocallyIntegrable g) :
    ∀ᵐ x, Tendsto (fun n ↦ mo n g x) atTop (𝓝 (g x)) :=
  ContDiffBump.ae_convolution_tendsto_right_of_locallyIntegrable (K := 2)
    DeGiorgi.tendsto_shrinkingBump_rOut (.of_forall fun n ↦ le_of_eq (by
      simp only [DeGiorgi.shrinkingBump]; ring)) hg

lemma tendsto_mo (hg : Continuous g) (x : ℝ²) : Tendsto (fun n ↦ mo n g x) atTop (𝓝 (g x)) :=
  ContDiffBump.convolution_tendsto_right_of_continuous DeGiorgi.tendsto_shrinkingBump_rOut hg x

/-! ### Limits of integrals -/

/-- Dominated convergence, for bounded functions which vanish outside a compact set. -/
lemma tendsto_integral_mul {a : ℝ² → ℝ} (ha : LocallyIntegrable a) {c : ℕ → ℝ² → ℝ}
    {c' : ℝ² → ℝ} {S : Set ℝ²} (hS : IsCompact S) {M : ℝ} (hc : ∀ n, Measurable (c n))
    (hM : ∀ n x, |c n x| ≤ M) (h0 : ∀ n, ∀ x ∉ S, c n x = 0)
    (hlim : ∀ᵐ x, Tendsto (fun n ↦ c n x) atTop (𝓝 (c' x))) :
    Tendsto (fun n ↦ ∫ x, a x * c n x) atTop (𝓝 (∫ x, a x * c' x)) := by
  refine tendsto_integral_of_dominated_convergence (S.indicator fun x ↦ |a x| * M)
    (fun n ↦ ha.aestronglyMeasurable.mul (hc n).aestronglyMeasurable) ?_ (fun n ↦ ?_) ?_
  · rw [integrable_indicator_iff hS.measurableSet]
    exact ((ha.integrableOn_isCompact hS).norm.mul_const M)
  · refine .of_forall fun x ↦ ?_
    by_cases hx : x ∈ S
    · rw [indicator_of_mem hx, norm_mul, Real.norm_eq_abs, Real.norm_eq_abs]
      gcongr
      exact hM n x
    · rw [indicator_of_notMem hx, h0 n x hx, mul_zero, norm_zero]
  · filter_upwards [hlim] with x hx
    exact hx.const_mul _

/-- The same if also `a` is mollified. -/
lemma tendsto_integral_mo_mul {a : ℝ² → ℝ} (ha : LocallyIntegrable a) {c : ℕ → ℝ² → ℝ}
    {c' : ℝ² → ℝ} {S : Set ℝ²} (hS : IsCompact S) {M : ℝ} (hc : ∀ n, Measurable (c n))
    (hM : ∀ n x, |c n x| ≤ M) (h0 : ∀ n, ∀ x ∉ S, c n x = 0)
    (hlim : ∀ᵐ x, Tendsto (fun n ↦ c n x) atTop (𝓝 (c' x))) :
    Tendsto (fun n ↦ ∫ x, mo n a x * c n x) atTop (𝓝 (∫ x, a x * c' x)) := by
  have hM0 : 0 ≤ M := (abs_nonneg _).trans (hM 0 0)
  have hi : ∀ b : ℝ² → ℝ, LocallyIntegrable b → ∀ n, Integrable fun x ↦ b x * c n x := by
    intro b hb n
    have h1 : (fun x ↦ b x * c n x) = S.indicator fun x ↦ b x * c n x := by
      ext x
      by_cases hx : x ∈ S
      · rw [indicator_of_mem hx]
      · rw [indicator_of_notMem hx, h0 n x hx, mul_zero]
    rw [h1, integrable_indicator_iff hS.measurableSet]
    exact (hb.integrableOn_isCompact hS).mul_bdd (c := M) (hc n).aestronglyMeasurable
      (.of_forall (hM n))
  have hma : ∀ n, LocallyIntegrable (mo n a) := fun n ↦
    (contDiff_mo ha n).continuous.locallyIntegrable
  have h1 : Tendsto (fun n ↦ eLpNorm (fun x ↦ mo n a x - a x) (ENNReal.ofReal 1)
      (volume.restrict S)) atTop (𝓝 0) :=
    Sobolev.tendsto_eLpNorm_mollify_sub_restrict (d := 2) (p := 1) le_rfl (F := a)
    (fun K hK ↦ by simpa using memLp_one_iff_integrable.2 (ha.integrableOn_isCompact hK)) hS
  have h2 : Tendsto (fun n ↦ ∫ x, (mo n a x - a x) * c n x) atTop (𝓝 0) := by
    have h3 : Tendsto (fun n ↦ ∫ x in S, ‖mo n a x - a x‖) atTop (𝓝 0) := by
      have h4 := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp h1
      refine h4.congr fun n ↦ ?_
      simp only [Function.comp_apply, ENNReal.ofReal_one]
      rw [eLpNorm_one_eq_lintegral_eNorm (f := fun x ↦ mo n a x - a x)
          ((hma n).sub ha).aestronglyMeasurable.restrict,
        integral_norm_eq_lintegral_eNorm (f := fun x ↦ mo n a x - a x)
        ((hma n).sub ha).aestronglyMeasurable.restrict]
    refine squeeze_zero_norm (fun n ↦ ?_) (by simpa using h3.const_mul M)
    have h5 : ∫ x, (mo n a x - a x) * c n x = ∫ x in S, (mo n a x - a x) * c n x :=
      (setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx ↦ by
        rw [h0 n x hx, mul_zero]).symm
    rw [h5, ← integral_const_mul]
    refine norm_integral_le_of_norm_le
      ((((hma n).sub ha).integrableOn_isCompact hS).norm.const_mul M) (.of_forall fun x ↦ ?_)
    rw [norm_mul, mul_comm]
    exact mul_le_mul_of_nonneg_right (hM n x) (norm_nonneg _)
  have h6 := h2.add (tendsto_integral_mul ha hS hc hM h0 hlim)
  rw [zero_add] at h6
  refine h6.congr fun n ↦ ?_
  have i0 : Integrable fun x ↦ (mo n a x - a x) * c n x := hi _ ((hma n).sub ha) n
  rw [← integral_add i0 (hi a ha n)]
  exact integral_congr_ae (.of_forall fun x ↦ by ring)

/-! ### The algebra of bounded functions -/

/-- `g` is bounded, with weak derivatives `h l = ∂_l g` bounded by a multiple of `N`. -/
structure BdSob (N g : ℝ² → ℝ) (h : Fin 2 → ℝ² → ℝ) : Prop where
  meas : Measurable g
  bdd : ∃ K, ∀ x, |g x| ≤ K
  meas' : ∀ l, Measurable (h l)
  bdd' : ∃ C, 0 ≤ C ∧ ∀ l x, |h l x| ≤ C * N x
  weak : ∀ l, HasWeakPartialDeriv l (h l) g univ

namespace BdSob

variable {N : ℝ² → ℝ} {h h' : Fin 2 → ℝ² → ℝ}

lemma locInt (H : BdSob N g h) : LocallyIntegrable g := by
  obtain ⟨K, hK⟩ := H.bdd
  exact (locallyIntegrable_const K).mono H.meas.aestronglyMeasurable
    (.of_forall fun x ↦ (hK x).trans (le_abs_self K))

lemma locInt' (H : BdSob N g h) (hN : LocallyIntegrable N) (l : Fin 2) :
    LocallyIntegrable (h l) := by
  obtain ⟨C, hC, hb⟩ := H.bdd'
  refine (hN.smul C).mono (H.meas' l).aestronglyMeasurable (.of_forall fun x ↦ ?_)
  exact (hb l x).trans (le_abs_self _)

lemma congr (H : BdSob N g h) (hm : Measurable g') (hb : ∃ K, ∀ x, |g' x| ≤ K)
    (he : g' =ᵐ[volume] g) : BdSob N g' h where
  meas := hm
  bdd := hb
  meas' := H.meas'
  bdd' := H.bdd'
  weak l φ h1 h2 h3 := by
    refine Eq.trans ?_ (H.weak l φ h1 h2 h3)
    refine integral_congr_ae (ae_restrict_of_ae ?_)
    filter_upwards [he] with x hx
    rw [hx]

lemma const (c : ℝ) : BdSob N (fun _ ↦ c) fun _ _ ↦ 0 where
  meas := measurable_const
  bdd := ⟨|c|, fun _ ↦ le_rfl⟩
  meas' _ := measurable_const
  bdd' := ⟨0, le_rfl, fun _ x ↦ by simp⟩
  weak l := by
    have h := DeGiorgi.HasWeakPartialDeriv.of_contDiff (d := 2) isOpen_univ (i := l)
      (contDiff_const (c := c))
    intro φ h1 h2 h3
    refine (h φ h1 h2 h3).trans ?_
    simp

/-- A test function and its derivatives are bounded, and vanish outside a compact set. -/
lemma _root_.Confinement.exists_test_bound {φ : ℝ² → ℝ} (h1 : ContDiff ℝ (⊤ : ℕ∞) φ)
    (h2 : HasCompactSupport φ) : ∃ M, ∀ x, |φ x| ≤ M ∧
      ∀ l : Fin 2, |fderiv ℝ φ x (EuclideanSpace.single l 1)| ≤ M := by
  obtain ⟨M, hM⟩ := h2.exists_bound_of_continuous h1.continuous
  obtain ⟨M', hM'⟩ := (h2.fderiv (𝕜 := ℝ)).exists_bound_of_continuous
    (h1.continuous_fderiv (by simp))
  refine ⟨max M M', fun x ↦ ⟨(hM x).trans (le_max_left _ _), fun l ↦ ?_⟩⟩
  refine ((fderiv ℝ φ x).le_opNorm _).trans ?_
  simpa using (hM' x).trans (le_max_right _ _)

lemma _root_.Confinement.fderiv_eq_zero_off {φ : ℝ² → ℝ} {x : ℝ²} (hx : x ∉ tsupport φ) :
    fderiv ℝ φ x = 0 := by
  by_contra h
  exact hx (support_fderiv_subset ℝ h)

lemma mono (H : BdSob N g h) {N' : ℝ² → ℝ} (hN : ∀ x, N x ≤ N' x) : BdSob N' g h where
  meas := H.meas
  bdd := H.bdd
  meas' := H.meas'
  bdd' := by
    obtain ⟨C, hC, hb⟩ := H.bdd'
    exact ⟨C, hC, fun l x ↦ (hb l x).trans (mul_le_mul_of_nonneg_left (hN x) hC)⟩
  weak := H.weak

/-- The product rule. -/
theorem mul (hN : LocallyIntegrable N) (H : BdSob N g h) (H' : BdSob N g' h') :
    BdSob N (fun x ↦ g x * g' x) fun l x ↦ h l x * g' x + h' l x * g x := by
  obtain ⟨K, hK⟩ := H.bdd
  obtain ⟨K', hK'⟩ := H'.bdd
  have hK0 : 0 ≤ K := (abs_nonneg _).trans (hK 0)
  have hK0' : 0 ≤ K' := (abs_nonneg _).trans (hK' 0)
  refine ⟨H.meas.mul H'.meas, ⟨K * K', fun x ↦ ?_⟩,
    fun l ↦ ((H.meas' l).mul H'.meas).add ((H'.meas' l).mul H.meas), ?_, fun l φ h1 h2 h3 ↦ ?_⟩
  · rw [abs_mul]
    exact mul_le_mul (hK x) (hK' x) (abs_nonneg _) hK0
  · obtain ⟨C, hC, hb⟩ := H.bdd'
    obtain ⟨C', hC', hb'⟩ := H'.bdd'
    refine ⟨C * K' + C' * K, by positivity, fun l x ↦ ?_⟩
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul]
    have e1 := mul_le_mul (hb l x) (hK' x) (abs_nonneg _) ((abs_nonneg _).trans (hb l x))
    have e2 := mul_le_mul (hb' l x) (hK x) (abs_nonneg _) ((abs_nonneg _).trans (hb' l x))
    linarith
  · obtain ⟨M, hM⟩ := exists_test_bound h1 h2
    have hM0 : 0 ≤ M := (abs_nonneg _).trans (hM 0).1
    have cφ := h1.continuous.measurable
    have cφ' : Measurable fun x ↦ fderiv ℝ φ x (EuclideanSpace.single l 1) :=
      ((h1.continuous_fderiv (by simp)).clm_apply continuous_const).measurable
    have hm : ∀ n, Measurable (mo n g') := fun n ↦ (contDiff_mo H'.locInt n).continuous.measurable
    have hz : ∀ x ∉ tsupport φ, φ x = 0 := fun x hx ↦ image_eq_zero_of_notMem_tsupport hx
    have hz' : ∀ x ∉ tsupport φ, fderiv ℝ φ x (EuclideanSpace.single l 1) = 0 := fun x hx ↦ by
      rw [fderiv_eq_zero_off hx]; rfl
    -- the equation for the mollification of the second factor
    have e1 : ∀ n, ∫ x, g x * (mo n g' x * fderiv ℝ φ x (EuclideanSpace.single l 1)) =
        -((∫ x, h l x * (mo n g' x * φ x)) + ∫ x, mo n (h' l) x * (g x * φ x)) := fun n ↦ by
      have h4 := DeGiorgi.HasWeakPartialDeriv.mul_smooth (d := 2) isOpen_univ (H.weak l)
        (contDiff_mo H'.locInt n) (by simpa using H.locInt) (by simpa using H.locInt' hN l)
        φ h1 h2 h3
      simp only [setIntegral_univ] at h4
      have i1 : Integrable fun x ↦ h l x * (mo n g' x * φ x) := by
        have := (H.locInt' hN l).integrable_smul_right_of_hasCompactSupport
          (((contDiff_mo H'.locInt n).continuous).mul h1.continuous) h2.mul_left
        refine this.congr (.of_forall fun x ↦ ?_)
        simp only [smul_eq_mul, Pi.mul_apply]
      have i2 : Integrable fun x ↦ mo n (h' l) x * (g x * φ x) := by
        have := H.locInt.integrable_smul_right_of_hasCompactSupport
          (((contDiff_mo (H'.locInt' hN l) n).continuous).mul h1.continuous) h2.mul_left
        refine this.congr (.of_forall fun x ↦ ?_)
        simp only [smul_eq_mul, Pi.mul_apply]
        ring
      rw [← integral_add i1 i2]
      calc _ = ∫ x, mo n g' x * g x * fderiv ℝ φ x (EuclideanSpace.single l 1) :=
            integral_congr_ae (.of_forall fun x ↦ by ring)
        _ = _ := h4
        _ = _ := by
          congr 1
          refine integral_congr_ae (.of_forall fun x ↦ ?_)
          simp only [pd_mo H'.locInt (H'.weak l)]
          ring
    have l1 := tendsto_integral_mul H.locInt h2
      (c := fun n x ↦ mo n g' x * fderiv ℝ φ x (EuclideanSpace.single l 1)) (M := K' * M)
      (fun n ↦ (hm n).mul cφ') (fun n x ↦ by
        rw [abs_mul]; exact mul_le_mul (abs_mo_le H'.meas hK' x) ((hM x).2 l) (abs_nonneg _) hK0')
      (fun n x hx ↦ by simp only [hz' x hx, mul_zero])
      (by filter_upwards [ae_tendsto_mo H'.locInt] with x hx using hx.mul_const _)
    have l2 := tendsto_integral_mul (H.locInt' hN l) h2
      (c := fun n x ↦ mo n g' x * φ x) (M := K' * M)
      (fun n ↦ (hm n).mul cφ) (fun n x ↦ by
        rw [abs_mul]; exact mul_le_mul (abs_mo_le H'.meas hK' x) (hM x).1 (abs_nonneg _) hK0')
      (fun n x hx ↦ by simp only [hz x hx, mul_zero])
      (by filter_upwards [ae_tendsto_mo H'.locInt] with x hx using hx.mul_const _)
    have l3 := tendsto_integral_mo_mul (H'.locInt' hN l) h2
      (c := fun _ x ↦ g x * φ x) (M := K * M)
      (fun _ ↦ H.meas.mul cφ) (fun n x ↦ by
        rw [abs_mul]; exact mul_le_mul (hK x) (hM x).1 (abs_nonneg _) hK0)
      (fun n x hx ↦ by simp only [hz x hx, mul_zero]) (.of_forall fun x ↦ tendsto_const_nhds)
    have h5 := tendsto_nhds_unique l1 ((l2.add l3).neg.congr fun n ↦ (e1 n).symm)
    simp only [setIntegral_univ]
    have i1 : Integrable fun x ↦ h l x * (g' x * φ x) := by
      have := (H.locInt' hN l).integrable_smul_right_of_hasCompactSupport h1.continuous h2
      refine (this.bdd_mul (c := K') H'.meas.aestronglyMeasurable (.of_forall hK')).congr
        (.of_forall fun x ↦ ?_)
      simp only [smul_eq_mul]
      ring
    have i2 : Integrable fun x ↦ h' l x * (g x * φ x) := by
      have := (H'.locInt' hN l).integrable_smul_right_of_hasCompactSupport h1.continuous h2
      refine (this.bdd_mul (c := K) H.meas.aestronglyMeasurable (.of_forall hK)).congr
        (.of_forall fun x ↦ ?_)
      simp only [smul_eq_mul]
      ring
    calc _ = ∫ x, g x * (g' x * fderiv ℝ φ x (EuclideanSpace.single l 1)) :=
          integral_congr_ae (.of_forall fun x ↦ by ring)
      _ = _ := h5
      _ = _ := by
        rw [← integral_add i1 i2]
        congr 1
        exact integral_congr_ae (.of_forall fun x ↦ by ring)

theorem add (hN : LocallyIntegrable N) (H : BdSob N g h) (H' : BdSob N g' h') (a b : ℝ) :
    BdSob N (fun x ↦ a * g x + b * g' x) fun l x ↦ a * h l x + b * h' l x := by
  obtain ⟨K, hK⟩ := H.bdd
  obtain ⟨K', hK'⟩ := H'.bdd
  obtain ⟨C, hC, hb⟩ := H.bdd'
  obtain ⟨C', hC', hb'⟩ := H'.bdd'
  refine ⟨(H.meas.const_mul a).add (H'.meas.const_mul b), ⟨|a| * K + |b| * K', fun x ↦ ?_⟩,
    fun l ↦ ((H.meas' l).const_mul a).add ((H'.meas' l).const_mul b),
    ⟨|a| * C + |b| * C', by positivity, fun l x ↦ ?_⟩, fun l φ h1 h2 h3 ↦ ?_⟩
  · refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul]
    gcongr
    exacts [hK x, hK' x]
  · refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul]
    have := mul_le_mul_of_nonneg_left (hb l x) (abs_nonneg a)
    have := mul_le_mul_of_nonneg_left (hb' l x) (abs_nonneg b)
    linarith
  · have e1 := H.weak l φ h1 h2 h3
    have e2 := H'.weak l φ h1 h2 h3
    simp only [setIntegral_univ] at e1 e2 ⊢
    have c2 : Continuous fun x ↦ fderiv ℝ φ x (EuclideanSpace.single l 1) :=
      (h1.continuous_fderiv (by simp)).clm_apply continuous_const
    have s2 : HasCompactSupport fun x ↦ fderiv ℝ φ x (EuclideanSpace.single l 1) :=
      h2.fderiv_apply (𝕜 := ℝ) _
    have i : ∀ {u ψ : ℝ² → ℝ}, LocallyIntegrable u → Continuous ψ → HasCompactSupport ψ →
        Integrable fun x ↦ u x * ψ x := fun hu hψ hs ↦ by
      simpa only [smul_eq_mul, mul_comm] using hu.integrable_smul_left_of_hasCompactSupport hψ hs
    simp only [add_mul, mul_assoc]
    rw [integral_add ((i H.locInt c2 s2).const_mul a) ((i H'.locInt c2 s2).const_mul b),
      integral_add ((i (H.locInt' hN l) h1.continuous h2).const_mul a)
        ((i (H'.locInt' hN l) h1.continuous h2).const_mul b),
      integral_const_mul, integral_const_mul, integral_const_mul, integral_const_mul, e1, e2]
    ring

/-- The reciprocal of a function which is bounded from below. -/
theorem inv (hN : LocallyIntegrable N) (H : BdSob N g h) {c : ℝ} (hc : 0 < c)
    (hg : ∀ x, c ≤ g x) : BdSob N (fun x ↦ (g x)⁻¹) fun l x ↦ -(h l x * ((g x) ^ 2)⁻¹) := by
  obtain ⟨K, hK⟩ := H.bdd
  obtain ⟨C, hC, hb⟩ := H.bdd'
  have hlow : ∀ n x, c ≤ mo n g x := fun n x ↦ by
    have h1 := abs_mo_sub_le (n := n) (z := (c + K) / 2) (ε := (K - c) / 2) H.meas (x := x)
      fun y _ ↦ abs_le.2 ⟨by linarith [hg y], by linarith [(abs_le.1 (hK y)).2]⟩
    linarith [(abs_le.1 h1).1]
  have hi : ∀ t, c ≤ t → |t⁻¹| ≤ c⁻¹ ∧ |(t ^ 2)⁻¹| ≤ (c ^ 2)⁻¹ := fun t ht ↦ by
    have : 0 < t := hc.trans_le ht
    rw [abs_of_pos (by positivity), abs_of_pos (by positivity)]
    constructor <;> gcongr
  refine ⟨H.meas.inv, ⟨c⁻¹, fun x ↦ (hi _ (hg x)).1⟩,
    fun l ↦ ((H.meas' l).mul (H.meas.pow_const 2).inv).neg,
    ⟨C * (c ^ 2)⁻¹, by positivity, fun l x ↦ ?_⟩, fun l φ h1 h2 h3 ↦ ?_⟩
  · rw [abs_neg, abs_mul]
    have := mul_le_mul (hb l x) (hi _ (hg x)).2 (abs_nonneg _) ((abs_nonneg _).trans (hb l x))
    linarith
  · obtain ⟨M, hM⟩ := exists_test_bound h1 h2
    have cφ := h1.continuous.measurable
    have cφ' : Measurable fun x ↦ fderiv ℝ φ x (EuclideanSpace.single l 1) :=
      ((h1.continuous_fderiv (by simp)).clm_apply continuous_const).measurable
    have hm : ∀ n, Measurable (mo n g) := fun n ↦ (contDiff_mo H.locInt n).continuous.measurable
    have hz : ∀ x ∉ tsupport φ, φ x = 0 := fun x hx ↦ image_eq_zero_of_notMem_tsupport hx
    have hz' : ∀ x ∉ tsupport φ, fderiv ℝ φ x (EuclideanSpace.single l 1) = 0 := fun x hx ↦ by
      rw [fderiv_eq_zero_off hx]; rfl
    have e1 : ∀ n, ∫ x, 1 * ((mo n g x)⁻¹ * fderiv ℝ φ x (EuclideanSpace.single l 1)) =
        ∫ x, mo n (h l) x * ((mo n g x ^ 2)⁻¹ * φ x) := fun n ↦ by
      have hne : ∀ x, mo n g x ≠ 0 := fun x ↦ (hc.trans_le (hlow n x)).ne'
      have hs := contDiff_mo H.locInt n
      have h4 := DeGiorgi.HasWeakPartialDeriv.of_contDiff (d := 2) isOpen_univ (i := l)
        (f := fun x ↦ (mo n g x)⁻¹) ((hs.inv hne).of_le (by simp)) φ h1 h2 h3
      simp only [setIntegral_univ] at h4
      calc _ = ∫ x, (mo n g x)⁻¹ * fderiv ℝ φ x (EuclideanSpace.single l 1) := by simp
        _ = _ := h4
        _ = _ := by
          rw [← integral_neg]
          refine integral_congr_ae (.of_forall fun x ↦ ?_)
          have h5 := ((hasDerivAt_inv (hne x)).comp_hasFDerivAt x
            (hs.differentiable (by simp) x).hasFDerivAt).fderiv
          have h6 := congrArg (fun L ↦ L (EuclideanSpace.single l 1)) h5
          have h7 : fderiv ℝ (fun x ↦ (mo n g x)⁻¹) x (EuclideanSpace.single l 1) =
              -(mo n g x ^ 2)⁻¹ * mo n (h l) x := by
            rw [← pd_mo H.locInt (H.weak l)]
            exact h6
          simp only [h7]
          ring
    have l1 := tendsto_integral_mul (locallyIntegrable_const (1 : ℝ)) h2
      (c := fun n x ↦ (mo n g x)⁻¹ * fderiv ℝ φ x (EuclideanSpace.single l 1)) (M := c⁻¹ * M)
      (fun n ↦ (hm n).inv.mul cφ') (fun n x ↦ by
        rw [abs_mul]
        exact mul_le_mul (hi _ (hlow n x)).1 ((hM x).2 l) (abs_nonneg _) (by positivity))
      (fun n x hx ↦ by simp only [hz' x hx, mul_zero])
      (by filter_upwards [ae_tendsto_mo H.locInt] with x hx using
        (hx.inv₀ (hc.trans_le (hg x)).ne').mul_const _)
    have l2 := tendsto_integral_mo_mul (H.locInt' hN l) h2
      (c := fun n x ↦ (mo n g x ^ 2)⁻¹ * φ x) (M := (c ^ 2)⁻¹ * M)
      (fun n ↦ ((hm n).pow_const 2).inv.mul cφ) (fun n x ↦ by
        rw [abs_mul]
        exact mul_le_mul (hi _ (hlow n x)).2 (hM x).1 (abs_nonneg _) (by positivity))
      (fun n x hx ↦ by simp only [hz x hx, mul_zero])
      (by filter_upwards [ae_tendsto_mo H.locInt] with x hx using
        ((hx.pow 2).inv₀ (pow_ne_zero 2 (hc.trans_le (hg x)).ne')).mul_const _)
    have h5 := tendsto_nhds_unique l1 (l2.congr fun n ↦ (e1 n).symm)
    simp only [one_mul] at h5
    simp only [setIntegral_univ]
    rw [h5, ← integral_neg]
    exact integral_congr_ae (.of_forall fun x ↦ by ring)

/-- Integration by parts against a Lipschitz function with compact support. -/
theorem integral_lipschitz (hN : LocallyIntegrable N) (hN0 : ∀ x, 0 ≤ N x) (H : BdSob N g h)
    {ψ : ℝ² → ℝ} {L : NNReal} (hψ : LipschitzWith L ψ) (hψc : HasCompactSupport ψ) (l : Fin 2) :
    Integrable (fun x ↦ g x * fderiv ℝ ψ x (EuclideanSpace.single l 1)) ∧
      Integrable (fun x ↦ h l x * ψ x) ∧
    ∫ x, g x * fderiv ℝ ψ x (EuclideanSpace.single l 1) = -∫ x, h l x * ψ x := by
  have hN1 : LocallyIntegrable fun x ↦ N x + 1 := hN.add (locallyIntegrable_const 1)
  obtain ⟨M, hM⟩ := hψc.exists_bound_of_continuous hψ.continuous
  have H1 : BdSob (fun x ↦ N x + 1) ψ fun l x ↦ fderiv ℝ ψ x (EuclideanSpace.single l 1) :=
    ⟨hψ.continuous.measurable, ⟨M, hM⟩, fun l ↦ measurable_fderiv_apply_const ℝ _ _,
      ⟨L, L.2, fun l x ↦ (Sobolev.LipschitzWith.abs_fderiv_single_le hψ x l).trans
        (le_mul_of_one_le_right L.2 (by linarith [hN0 x]))⟩,
      fun l ↦ Sobolev.LipschitzWith.hasWeakPartialDeriv_fderiv hψ isOpen_univ l⟩
  have H2 := (H.mono fun x ↦ le_add_of_nonneg_right zero_le_one).mul hN1 H1
  obtain ⟨R, hR, hKR⟩ := hψc.isBounded.subset_closedBall_lt 0 (0 : ℝ²)
  let η : ContDiffBump (0 : ℝ²) := ⟨R + 1, R + 2, by linarith, by linarith⟩
  have hη : ∀ x ∈ tsupport ψ, η =ᶠ[𝓝 x] fun _ ↦ 1 := fun x hx ↦ by
    filter_upwards [Metric.isOpen_ball.mem_nhds (show x ∈ Metric.ball (0 : ℝ²) (R + 1) from
      Metric.closedBall_subset_ball (by linarith) (hKR hx))] with y hy
    exact η.one_of_mem_closedBall (Metric.ball_subset_closedBall hy)
  have h1 := H2.weak l η η.contDiff η.hasCompactSupport (subset_univ _)
  simp only [setIntegral_univ] at h1
  have e1 : ∀ x, g x * ψ x * fderiv ℝ η x (EuclideanSpace.single l 1) = 0 := fun x ↦ by
    by_cases hx : x ∈ tsupport ψ
    · rw [(hη x hx).fderiv_eq]
      simp
    · rw [image_eq_zero_of_notMem_tsupport hx]
      ring
  have e2 : ∀ x, (h l x * ψ x + fderiv ℝ ψ x (EuclideanSpace.single l 1) * g x) * η x =
      h l x * ψ x + g x * fderiv ℝ ψ x (EuclideanSpace.single l 1) := fun x ↦ by
    by_cases hx : x ∈ tsupport ψ
    · rw [(hη x hx).eq_of_nhds]
      ring
    · rw [image_eq_zero_of_notMem_tsupport hx, fderiv_eq_zero_off hx]
      simp
  simp only [e1, e2, integral_zero] at h1
  have i1 : Integrable fun x ↦ h l x * ψ x := by
    simpa only [smul_eq_mul, mul_comm] using
      (H.locInt' hN l).integrable_smul_left_of_hasCompactSupport hψ.continuous hψc
  have i2 : Integrable fun x ↦ g x * fderiv ℝ ψ x (EuclideanSpace.single l 1) := by
    obtain ⟨K, hK⟩ := H.bdd
    have i3 := H1.locInt' hN1 l
    have i4 : Integrable fun x ↦ fderiv ℝ ψ x (EuclideanSpace.single l 1) := by
      refine (integrableOn_iff_integrable_of_support_subset (s := tsupport ψ) fun x hx ↦ ?_).1
        (i3.integrableOn_isCompact hψc)
      by_contra h
      refine hx ?_
      change fderiv ℝ ψ x _ = 0
      rw [fderiv_eq_zero_off h]
      rfl
    exact i4.bdd_mul H.meas.aestronglyMeasurable (.of_forall hK)
  rw [integral_add i1 i2] at h1
  exact ⟨i2, i1, by linarith⟩

end BdSob

end Confinement
