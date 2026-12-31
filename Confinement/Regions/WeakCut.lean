/-
Copyright (c) 2026 Sergio Conti, Francesco Maggi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sergio Conti, Francesco Maggi
-/
import Confinement.Filling.Germ
import Confinement.Statement
import Mathlib.Analysis.Calculus.Rademacher

/-!
# Integration by parts with cutoffs

Tools for [CM], Section 3.2, the distributional Hessian. The integration by parts holds for
functions which are locally Lipschitz in a neighborhood of the support of the test function
(`ibp_local`). A closed set `{ρ = 0}`, where `ρ` is Lipschitz, can be removed, if the function is
small close to it, or the neighborhoods of the set are small (`ibp_cut`). This is used for the
sites, where `ρ` is the distance, and for the boundary of the domain, where `ρ = β`.
-/

open Set Metric Filter Topology MeasureTheory
open scoped NNReal ENNReal

namespace Confinement

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)

/-- The integration by parts in the direction `w`, for one test function. -/
def Ibp (v g φ : ℝ² → ℝ) (w : ℝ²) : Prop := ∫ x, v x * fderiv ℝ φ x w = -∫ x, g x * φ x

/-- A function which is locally Lipschitz at each point of a compact set is Lipschitz on it. -/
lemma lipschitzOn_of_lp {v : ℝ² → ℝ} {S : Set ℝ²} (hS : IsCompact S)
    (hl : ∀ z ∈ S, ∃ K, ∀ᶠ y in 𝓝 z, Lp K v y) : ∃ K, LipschitzOnWith K v S := by
  refine LocallyLipschitzOn.exists_lipschitzOnWith_of_compact hS fun z hz ↦ ?_
  obtain ⟨K, hK⟩ := hl z hz
  obtain ⟨ρ, hρ, h⟩ := Metric.eventually_nhds_iff_ball.1 hK
  refine ⟨K.toNNReal, ball z ρ, mem_nhdsWithin_of_mem_nhds (ball_mem_nhds z hρ),
    LipschitzOnWith.of_dist_le_mul fun y hy y' hy' ↦ ?_⟩
  rw [Real.dist_eq, dist_eq_norm, ← Real.norm_eq_abs]
  refine lp_segment fun x hx ↦ ?_
  exact (h x ((convex_ball z ρ).segment_subset hy' hy hx)).mono (Real.le_coe_toNNReal K)

lemma fderiv_zero_off {φ : ℝ² → ℝ} {x : ℝ²} (hx : x ∉ tsupport φ) : φ x = 0 ∧ fderiv ℝ φ x = 0 := by
  have h1 := notMem_tsupport_iff_eventuallyEq.1 hx
  refine ⟨h1.self_of_nhds, ?_⟩
  rw [h1.fderiv_eq]
  exact fderiv_const_apply 0

/-- **The integration by parts** for a function which is locally Lipschitz close to the support of
the test function. -/
theorem ibp_local {v φ : ℝ² → ℝ} {L : ℝ≥0} (hφ : LipschitzWith L φ)
    (hc : HasCompactSupport φ) {U : Set ℝ²} (hU : IsOpen U) (hsub : tsupport φ ⊆ U)
    (hl : ∀ z ∈ U, ∃ K, ∀ᶠ y in 𝓝 z, Lp K v y) (w : ℝ²) : Ibp v (fun x ↦ fderiv ℝ v x w) φ w := by
  obtain ⟨S, hS, h1, h2⟩ := exists_compact_between hc hU hsub
  obtain ⟨K, hK⟩ := lipschitzOn_of_lp hS fun z hz ↦ hl z (h2 hz)
  obtain ⟨v', hv', e⟩ := hK.extend_real
  have key := LipschitzWith.integral_lineDeriv_mul_eq (μ := (volume : Measure ℝ²)) hv' hφ hc w
  have e1 : ∫ x, lineDeriv ℝ v' x w * φ x = ∫ x, fderiv ℝ v x w * φ x := by
    refine integral_congr_ae ?_
    filter_upwards [hv'.ae_differentiableAt (μ := (volume : Measure ℝ²))] with x hx
    by_cases hs : x ∈ tsupport φ
    · have h3 : v =ᶠ[𝓝 x] v' := by
        filter_upwards [isOpen_interior.mem_nhds (h1 hs)] with y hy
        exact e (interior_subset hy)
      rw [hx.lineDeriv_eq_fderiv, h3.fderiv_eq]
    · rw [(fderiv_zero_off hs).1, mul_zero, mul_zero]
  have e2 : ∫ x, lineDeriv ℝ φ x (-w) * v' x = -∫ x, v x * fderiv ℝ φ x w := by
    rw [← integral_neg]
    refine integral_congr_ae ?_
    filter_upwards [hφ.ae_differentiableAt (μ := (volume : Measure ℝ²))] with x hx
    rw [hx.lineDeriv_eq_fderiv, map_neg]
    by_cases hs : x ∈ tsupport φ
    · rw [e (interior_subset (h1 hs))]
      ring
    · rw [(fderiv_zero_off hs).2]
      simp
  rw [Ibp, ← e1, key, e2, neg_neg]

/-- The cutoff: it vanishes for `s ≤ 1`, and it is `1` for `s ≥ 2`. -/
noncomputable def cutS (s : ℝ) : ℝ := min 1 (max 0 (s - 1))

lemma cutS_facts (s : ℝ) :
    0 ≤ cutS s ∧ cutS s ≤ 1 ∧ (s ≤ 1 → cutS s = 0) ∧ (2 ≤ s → cutS s = 1) := by
  refine ⟨le_min zero_le_one (le_max_left _ _), min_le_left _ _, fun h ↦ ?_, fun h ↦ ?_⟩
  · rw [cutS, max_eq_left (by linarith), min_eq_right zero_le_one]
  · rw [cutS, max_eq_right (by linarith), min_eq_left (by linarith)]

lemma cutS_lip : LipschitzWith 1 cutS := by
  have h1 : LipschitzWith 1 fun s : ℝ ↦ s - 1 := LipschitzWith.of_dist_le_mul fun a b ↦ by simp
  exact (h1.const_max 0).const_min 1

section

variable {ρ : ℝ² → ℝ} {A : ℝ≥0} (hρ : LipschitzWith A ρ)

include hρ

/-- The cutoff with the function `ρ`, at the scale `t`. -/
lemma cut_facts {t : ℝ} (ht : 0 < t) : LipschitzWith (A * t⁻¹.toNNReal) (fun x ↦ cutS (ρ x / t)) ∧
    (∀ x, ‖fderiv ℝ (fun x ↦ cutS (ρ x / t)) x‖ ≤ A / t) ∧
    (∀ x, ρ x < t ∨ 2 * t < ρ x → fderiv ℝ (fun x ↦ cutS (ρ x / t)) x = 0) := by
  have h1 : LipschitzWith (A * t⁻¹.toNNReal) (fun x ↦ cutS (ρ x / t)) := by
    refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
    have h2 := cutS_lip.dist_le_mul (ρ x / t) (ρ y / t)
    have h3 := hρ.dist_le_mul x y
    rw [Real.dist_eq] at h2 h3 ⊢
    rw [Real.dist_eq, ← sub_div, abs_div, abs_of_pos ht] at h2
    refine h2.trans ?_
    rw [NNReal.coe_mul, Real.coe_toNNReal _ (inv_nonneg.2 ht.le), NNReal.coe_one, one_mul,
      div_eq_mul_inv]
    calc _ ≤ A * dist x y * t⁻¹ := by gcongr
      _ = _ := by ring
  refine ⟨h1, fun x ↦ ?_, fun x hx ↦ ?_⟩
  · have := norm_fderiv_le_of_lipschitz ℝ h1 (x₀ := x)
    rwa [NNReal.coe_mul, Real.coe_toNNReal _ (inv_nonneg.2 ht.le), ← div_eq_mul_inv] at this
  · have hc := hρ.continuous
    rcases hx with h | h
    · have : (fun x ↦ cutS (ρ x / t)) =ᶠ[𝓝 x] fun _ ↦ 0 := by
        filter_upwards [(isOpen_lt hc continuous_const).mem_nhds h] with y hy
        exact (cutS_facts _).2.2.1 ((div_le_one ht).2 (le_of_lt hy))
      rw [this.fderiv_eq]
      exact fderiv_const_apply 0
    · have : (fun x ↦ cutS (ρ x / t)) =ᶠ[𝓝 x] fun _ ↦ 1 := by
        filter_upwards [(isOpen_lt continuous_const hc).mem_nhds h] with y hy
        exact (cutS_facts _).2.2.2 ((le_div_iff₀ ht).2 (le_of_lt hy))
      rw [this.fderiv_eq]
      exact fderiv_const_apply 1

/-- **The set `{ρ = 0}` can be removed.** -/
theorem ibp_cut (h0 : ∀ x, 0 ≤ ρ x) {v g φ : ℝ² → ℝ} {L : ℝ≥0} (hφ : LipschitzWith L φ)
    (hc : HasCompactSupport φ) (w : ℝ²) (hid : ∀ (φ' : ℝ² → ℝ) (L' : ℝ≥0), LipschitzWith L' φ' →
    HasCompactSupport φ' → tsupport φ' ⊆ tsupport φ → (∀ x ∈ tsupport φ', 0 < ρ x) → Ibp v g φ' w)
    (hz : ∀ᵐ x, x ∈ tsupport φ → ρ x = 0 → v x = 0 ∧ g x = 0) (hvm : AEStronglyMeasurable v volume)
    (hg : IntegrableOn g (tsupport φ)) {Mv : ℝ} (hv : ∀ x ∈ tsupport φ, |v x| ≤ Mv)
    {mt : ℝ → ℝ} (hm : ∀ t, 0 < t → ∀ x ∈ tsupport φ, 0 < ρ x → ρ x ≤ 2 * t → |v x| ≤ mt t)
    (hlim : Tendsto (fun t ↦ mt t / t * volume.real (tsupport φ ∩ {x | 0 < ρ x ∧ ρ x ≤ 2 * t}))
    (𝓝[>] 0) (𝓝 0)) : Ibp v g φ w := by
  classical
  obtain ⟨S, hS⟩ : ∃ S, S = tsupport φ := ⟨_, rfl⟩
  rw [← hS] at hz hg hv hm hlim hid
  have cS : IsCompact S := by rw [hS]; exact hc
  have mS : MeasurableSet S := cS.measurableSet
  have fS : volume S < ⊤ := cS.measure_lt_top
  have cφ := hφ.continuous
  obtain ⟨Φ, hΦ⟩ : ∃ Φ : ℝ, ∀ x, |φ x| ≤ Φ := by
    obtain ⟨Φ, h⟩ := hc.exists_bound_of_continuous cφ
    exact ⟨Φ, h⟩
  have Φ0 : 0 ≤ Φ := (abs_nonneg _).trans (hΦ 0)
  have hdφ : ∀ x, |fderiv ℝ φ x w| ≤ L * ‖w‖ := fun x ↦ ((fderiv ℝ φ x).le_opNorm w).trans (by
    gcongr
    exact norm_fderiv_le_of_lipschitz ℝ hφ)
  have off : ∀ x ∉ S, φ x = 0 ∧ fderiv ℝ φ x = 0 := fun x hx ↦ fderiv_zero_off (by rwa [← hS])
  -- the scales
  obtain ⟨τ, hτ⟩ : ∃ τ : ℕ → ℝ, τ = fun n : ℕ ↦ 1 / ((n : ℝ) + 1) := ⟨_, rfl⟩
  have t0 : ∀ n, 0 < τ n := fun n ↦ by rw [hτ]; positivity
  have tl : Tendsto τ atTop (𝓝 0) := by rw [hτ]; exact tendsto_one_div_add_atTop_nhds_zero_nat
  have tl' : Tendsto τ atTop (𝓝[>] 0) := tendsto_nhdsWithin_iff.2 ⟨tl, .of_forall t0⟩
  obtain ⟨ψ, hψ⟩ : ∃ ψ : ℕ → ℝ² → ℝ, ψ = fun n x ↦ cutS (ρ x / τ n) := ⟨_, rfl⟩
  have F := fun n ↦ cut_facts hρ (t0 n)
  have F1 : ∀ n, LipschitzWith (A * (τ n)⁻¹.toNNReal) (ψ n) := fun n ↦ by rw [hψ]; exact (F n).1
  have F2 : ∀ n x, ‖fderiv ℝ (ψ n) x‖ ≤ A / τ n := fun n ↦ by rw [hψ]; exact (F n).2.1
  have F3 : ∀ n x, ρ x < τ n ∨ 2 * τ n < ρ x → fderiv ℝ (ψ n) x = 0 :=
    fun n ↦ by rw [hψ]; exact (F n).2.2
  have F4 : ∀ n x, 0 ≤ ψ n x ∧ ψ n x ≤ 1 :=
    fun n x ↦ by rw [hψ]; exact ⟨(cutS_facts _).1, (cutS_facts _).2.1⟩
  have F5 : ∀ x, 0 < ρ x → Tendsto (fun n ↦ ψ n x) atTop (𝓝 1) := fun x hx ↦ by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [tl.eventually (gt_mem_nhds (half_pos hx))] with n hn
    rw [hψ]
    refine ((cutS_facts _).2.2.2 ?_).symm
    rw [le_div_iff₀ (t0 n)]
    linarith
  -- the products are test functions
  have P1 : ∀ n, ∃ L', LipschitzWith L' fun x ↦ ψ n x * φ x := fun n ↦ by
    refine ⟨L + A * (τ n)⁻¹.toNNReal * Φ.toNNReal, LipschitzWith.of_dist_le_mul fun x y ↦ ?_⟩
    have h1 := hφ.dist_le_mul x y
    have h2 := (F1 n).dist_le_mul x y
    rw [Real.dist_eq] at h1 h2 ⊢
    have e : ψ n x * φ x - ψ n y * φ y = ψ n x * (φ x - φ y) + (ψ n x - ψ n y) * φ y := by ring
    rw [e]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul, abs_of_nonneg (F4 n x).1]
    have h3 : ψ n x * |φ x - φ y| ≤ 1 * (L * dist x y) :=
      mul_le_mul (F4 n x).2 h1 (abs_nonneg _) zero_le_one
    have h4 : |ψ n x - ψ n y| * |φ y| ≤ (A * (τ n)⁻¹.toNNReal : ℝ≥0) * dist x y * Φ :=
      mul_le_mul h2 (hΦ y) (abs_nonneg _) (by positivity)
    rw [NNReal.coe_add, NNReal.coe_mul _ Φ.toNNReal, Real.coe_toNNReal _ Φ0]
    linarith
  have P2 : ∀ n, tsupport (fun x ↦ ψ n x * φ x) ⊆ S :=
    fun n ↦ by rw [hS]; exact tsupport_mul_subset_right
  have P3 : ∀ n, ∀ x ∈ tsupport (fun x ↦ ψ n x * φ x), 0 < ρ x := fun n x hx ↦ by
    have h1 : tsupport (fun x ↦ ψ n x * φ x) ⊆ {x | τ n ≤ ρ x} := by
      refine closure_minimal (fun y hy ↦ ?_) (isClosed_le continuous_const hρ.continuous)
      by_contra h
      refine hy ?_
      have : ψ n y = 0 := by
        rw [hψ]
        exact (cutS_facts _).2.2.1 ((div_le_one (t0 n)).2 (not_le.1 h).le)
      beta_reduce
      rw [this, zero_mul]
    exact (t0 n).trans_le (h1 hx)
  have I : ∀ n, Ibp v g (fun x ↦ ψ n x * φ x) w := fun n ↦ by
    obtain ⟨L', hL'⟩ := P1 n
    exact hid _ L' hL' (cS.of_isClosed_subset (isClosed_tsupport _) (P2 n)) (P2 n) (P3 n)
  have dm : ∀ f : ℝ² → ℝ, AEStronglyMeasurable (fun x ↦ fderiv ℝ f x w) volume :=
    fun f ↦ (measurable_fderiv_apply_const ℝ f w).aestronglyMeasurable
  have ψm : ∀ n, AEStronglyMeasurable (ψ n) volume := fun n ↦ (F1 n).continuous.aestronglyMeasurable
  -- the dominating functions
  have J : ∀ c : ℝ, Integrable (S.indicator fun _ ↦ c) volume :=
    fun c ↦ (integrable_indicator_iff mS).2 (integrableOn_const fS.ne)
  have B1 : ∀ n x, ‖v x * (ψ n x * fderiv ℝ φ x w)‖ ≤ S.indicator (fun _ ↦ Mv * (L * ‖w‖)) x :=
    fun n x ↦ by
    by_cases hx : x ∈ S
    · rw [indicator_of_mem hx, norm_mul, norm_mul]
      have h1 : ‖ψ n x‖ ≤ 1 := by rw [Real.norm_of_nonneg (F4 n x).1]; exact (F4 n x).2
      have h2 : ‖ψ n x‖ * ‖fderiv ℝ φ x w‖ ≤ 1 * (L * ‖w‖) :=
        mul_le_mul h1 (hdφ x) (norm_nonneg _) zero_le_one
      rw [one_mul] at h2
      exact mul_le_mul (hv x hx) h2 (by positivity) ((abs_nonneg _).trans (hv x hx))
    · rw [indicator_of_notMem hx, (off x hx).2]
      simp
  have B2 : ∀ n x, ‖v x * (fderiv ℝ (ψ n) x w * φ x)‖ ≤
      (S ∩ {x | 0 < ρ x ∧ ρ x ≤ 2 * τ n}).indicator (fun _ ↦ mt (τ n) / τ n * (A * ‖w‖ * Φ)) x :=
    fun n x ↦ by
    by_cases hx : x ∈ S ∩ {x | 0 < ρ x ∧ ρ x ≤ 2 * τ n}
    · rw [indicator_of_mem hx, norm_mul, norm_mul]
      have h1 := hm (τ n) (t0 n) x hx.1 hx.2.1 hx.2.2
      have h2 : ‖fderiv ℝ (ψ n) x w‖ ≤ A / τ n * ‖w‖ :=
        ((fderiv ℝ (ψ n) x).le_opNorm w).trans (by gcongr; exact F2 n x)
      have h3 := t0 n
      have h4 : 0 ≤ mt (τ n) := (abs_nonneg _).trans h1
      calc _ ≤ mt (τ n) * (A / τ n * ‖w‖ * Φ) := by
            refine mul_le_mul h1 (mul_le_mul h2 (hΦ x) (norm_nonneg _) (by positivity))
              (by positivity) h4
        _ = _ := by ring
    · rw [indicator_of_notMem hx]
      by_cases hs : x ∈ S
      · have : ρ x < τ n ∨ 2 * τ n < ρ x := by
          by_contra! h
          exact hx ⟨hs, (t0 n).trans_le h.1, h.2⟩
        rw [F3 n x this]
        simp
      · rw [(off x hs).1]
        simp
  have B3 : ∀ n x, ‖g x * (ψ n x * φ x)‖ ≤ S.indicator (fun x ↦ Φ * ‖g x‖) x := fun n x ↦ by
    by_cases hx : x ∈ S
    · rw [indicator_of_mem hx, norm_mul, norm_mul]
      have h1 : ‖ψ n x‖ ≤ 1 := by rw [Real.norm_of_nonneg (F4 n x).1]; exact (F4 n x).2
      have h2 : ‖ψ n x‖ * ‖φ x‖ ≤ 1 * Φ := mul_le_mul h1 (hΦ x) (norm_nonneg _) zero_le_one
      rw [one_mul] at h2
      rw [mul_comm Φ]
      gcongr
    · rw [indicator_of_notMem hx, (off x hx).1]
      simp
  have mE : ∀ n, MeasurableSet (S ∩ {x | 0 < ρ x ∧ ρ x ≤ 2 * τ n}) := fun n ↦ by
    have m1 : MeasurableSet {x | 0 < ρ x} :=
      (isOpen_lt continuous_const hρ.continuous).measurableSet
    have m2 : MeasurableSet {x | ρ x ≤ 2 * τ n} :=
      (isClosed_le hρ.continuous continuous_const).measurableSet
    exact mS.inter (m1.inter m2)
  have fE : ∀ n, volume (S ∩ {x | 0 < ρ x ∧ ρ x ≤ 2 * τ n}) ≠ ⊤ :=
    fun n ↦ ((measure_mono inter_subset_left).trans_lt fS).ne
  -- integration by parts for the products, with the derivative of the product
  have E : ∀ n, (∫ x, v x * (ψ n x * fderiv ℝ φ x w)) + ∫ x, v x * (fderiv ℝ (ψ n) x w * φ x) =
      -∫ x, g x * (ψ n x * φ x) := fun n ↦ by
    have i1 : Integrable (fun x ↦ v x * (ψ n x * fderiv ℝ φ x w)) volume :=
      (J _).mono' (hvm.mul ((ψm n).mul (dm φ))) (.of_forall (B1 n))
    have i2 : Integrable (fun x ↦ v x * (fderiv ℝ (ψ n) x w * φ x)) volume :=
      ((integrable_indicator_iff (mE n)).2 (integrableOn_const (fE n))).mono'
        (hvm.mul ((dm (ψ n)).mul cφ.aestronglyMeasurable)) (.of_forall (B2 n))
    rw [← I n]
    refine (integral_add i1 i2).symm.trans (integral_congr_ae ?_)
    filter_upwards [hφ.ae_differentiableAt (μ := (volume : Measure ℝ²)),
        (F1 n).ae_differentiableAt (μ := (volume : Measure ℝ²))] with x h1 h2
    have h3 := (h2.hasFDerivAt.mul h1.hasFDerivAt).fderiv
    rw [show (fun x ↦ ψ n x * φ x) = ψ n * φ from rfl, h3]
    simp only [add_apply, smul_apply, smul_eq_mul]
    ring
  -- the limits
  have l1 : Tendsto (fun n ↦ ∫ x, v x * (ψ n x * fderiv ℝ φ x w)) atTop
      (𝓝 (∫ x, v x * fderiv ℝ φ x w)) := by
    refine tendsto_integral_of_dominated_convergence _ (fun n ↦ hvm.mul ((ψm n).mul (dm φ))) (J _)
      (fun n ↦ .of_forall (B1 n)) ?_
    filter_upwards [hz] with x hx
    by_cases hs : x ∈ S
    · rcases (h0 x).eq_or_lt with h | h
      · rw [(hx hs h.symm).1]
        simp
      · simpa using ((F5 x h).mul_const (fderiv ℝ φ x w)).const_mul (v x)
    · rw [(off x hs).2]
      simp
  have l2 : Tendsto (fun n ↦ ∫ x, v x * (fderiv ℝ (ψ n) x w * φ x)) atTop (𝓝 0) := by
    have h1 : Tendsto (fun n ↦ mt (τ n) / τ n * volume.real (S ∩ {x | 0 < ρ x ∧ ρ x ≤ 2 * τ n}) *
        (A * ‖w‖ * Φ)) atTop (𝓝 0) := by
      simpa using (hlim.comp tl').mul_const (A * ‖w‖ * Φ)
    refine squeeze_zero_norm (fun n ↦ ?_) h1
    refine (norm_integral_le_of_norm_le ((integrable_indicator_iff (mE n)).2
      (integrableOn_const (fE n))) (.of_forall (B2 n))).trans (le_of_eq ?_)
    rw [integral_indicator (mE n), setIntegral_const, smul_eq_mul]
    ring
  have l3 : Tendsto (fun n ↦ ∫ x, g x * (ψ n x * φ x)) atTop (𝓝 (∫ x, g x * φ x)) := by
    have gm : ∀ {f : ℝ² → ℝ}, AEStronglyMeasurable f volume → (∀ x ∉ S, f x = 0) →
        AEStronglyMeasurable (fun x ↦ g x * f x) volume := fun {f} hf h ↦ by
      have : (fun x ↦ g x * f x) = fun x ↦ S.indicator g x * f x := by
        funext x
        by_cases hx : x ∈ S
        · rw [indicator_of_mem hx]
        · rw [h x hx, mul_zero, mul_zero]
      rw [this]
      exact ((aestronglyMeasurable_indicator_iff mS).2 hg.aestronglyMeasurable).mul hf
    refine tendsto_integral_of_dominated_convergence _
      (fun n ↦ gm ((ψm n).mul cφ.aestronglyMeasurable) fun x hx ↦ ?_)
      ((integrable_indicator_iff mS).2 (hg.norm.const_mul Φ)) (fun n ↦ .of_forall (B3 n)) ?_
    · rw [(off x hx).1, mul_zero]
    filter_upwards [hz] with x hx
    by_cases hs : x ∈ S
    · rcases (h0 x).eq_or_lt with h | h
      · rw [(hx hs h.symm).2]
        simp
      · simpa using ((F5 x h).mul_const (φ x)).const_mul (g x)
    · rw [(off x hs).1]
      simp
  have l4 := l1.add l2
  rw [add_zero] at l4
  exact tendsto_nhds_unique (l4.congr E) l3.neg

end

/-- The neighborhoods of a finite set. -/
lemma volume_near {P : Set ℝ²} (hP : P.Finite) (hne : P.Nonempty) {t : ℝ} (ht : 0 ≤ t)
    (S : Set ℝ²) : volume.real (S ∩ {x | 0 < infDist x P ∧ infDist x P ≤ 2 * t}) ≤
    P.ncard * (Real.pi * (2 * t) ^ 2) := by
  have h1 : S ∩ {x | 0 < infDist x P ∧ infDist x P ≤ 2 * t} ⊆
      ⋃ p ∈ hP.toFinset, closedBall p (2 * t) := fun x hx ↦ by
    obtain ⟨p, hp, e⟩ := hP.isCompact.exists_infDist_eq_dist hne x
    exact mem_iUnion₂.2 ⟨p, hP.mem_toFinset.2 hp, by rw [mem_closedBall, ← e]; exact hx.2.2⟩
  have h2 : volume (⋃ p ∈ hP.toFinset, closedBall p (2 * t)) ≤
      ∑ p ∈ hP.toFinset, volume (closedBall p (2 * t)) := measure_biUnion_finset_le _ _
  have h3 : ∀ p : ℝ², volume (closedBall p (2 * t)) = ENNReal.ofReal (Real.pi * (2 * t) ^ 2) :=
    fun p ↦ by
    rw [EuclideanSpace.volume_closedBall_fin_two, mul_comm, ENNReal.ofReal_mul Real.pi_pos.le,
      ENNReal.ofReal_pow (by positivity)]
  have h4 : volume (S ∩ {x | 0 < infDist x P ∧ infDist x P ≤ 2 * t}) ≤
      ENNReal.ofReal (P.ncard * (Real.pi * (2 * t) ^ 2)) := by
    refine (measure_mono h1).trans (h2.trans (le_of_eq ?_))
    rw [Finset.sum_congr rfl fun p _ ↦ h3 p, Finset.sum_const, ncard_eq_toFinset_card P hP,
      nsmul_eq_mul, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by positivity)]
  exact ENNReal.toReal_le_of_le_ofReal (by positivity) h4

/-- **The distributional derivative of a function which is locally Lipschitz in an open set `Ω`, up
to a locally finite set.** The function is bounded by a multiple of `β`, where `β` is a Lipschitz
function which is positive exactly in `Ω`. No regularity of the boundary is needed. -/
theorem weak_ext {Ω S : Set ℝ²} {β : ℝ² → ℝ} {A : ℝ≥0}
    (hβ : LipschitzWith A β) (hβΩ : ∀ x, 0 < β x ↔ x ∈ Ω) (hβ0 : ∀ x, 0 ≤ β x)
    (hU : IsOpen (Ω \ S)) (hS : ∀ K ⊆ Ω, IsCompact K → (S ∩ K).Finite)
    {v g : ℝ² → ℝ} {C : ℝ} (hC : 0 ≤ C) (hv : ∀ x, |v x| ≤ C * β x)
    (hvm : AEStronglyMeasurable v volume) (hl : ∀ z ∈ Ω \ S, ∃ K, ∀ᶠ y in 𝓝 z, Lp K v y) {j : Fin 2}
    (hd : ∀ᵐ z, z ∈ Ω → fderiv ℝ v z (e j) = g z) (hg0 : ∀ z ∉ Ω, g z = 0)
    (hg : LocallyIntegrable g volume) : HasWeakPartialDeriv j g v univ := by
  -- test functions with support in `Ω` without the points of `S`
  have s1 : ∀ (φ : ℝ² → ℝ) (L : ℝ≥0), LipschitzWith L φ → HasCompactSupport φ →
      tsupport φ ⊆ Ω \ S → Ibp v g φ (e j) := fun φ L hφ hc hs ↦ by
    rw [Ibp, ibp_local hφ hc hU hs hl (e j)]
    congr 1
    refine integral_congr_ae ?_
    filter_upwards [hd] with x hx
    by_cases h : x ∈ tsupport φ
    · rw [hx (hs h).1]
    · rw [(fderiv_zero_off h).1, mul_zero, mul_zero]
  have bd : ∀ {φ : ℝ² → ℝ}, HasCompactSupport φ → ∃ B : ℝ, 0 ≤ B ∧ ∀ x ∈ tsupport φ, β x ≤ B :=
    fun {φ} hc ↦ by
    obtain ⟨B, hB⟩ :=
      (hc : IsCompact (tsupport φ)).exists_bound_of_continuousOn hβ.continuous.continuousOn
    exact ⟨|B|, abs_nonneg _, fun x hx ↦ (le_abs_self _).trans ((hB x hx).trans (le_abs_self _))⟩
  -- test functions with support in `Ω`
  have s2 : ∀ (φ : ℝ² → ℝ) (L : ℝ≥0), LipschitzWith L φ → HasCompactSupport φ →
      tsupport φ ⊆ Ω → Ibp v g φ (e j) := fun φ L hφ hc hs ↦ by
    have hP := hS _ hs hc
    obtain ⟨P, hPe⟩ : ∃ P, P = S ∩ tsupport φ := ⟨_, rfl⟩
    rw [← hPe] at hP
    rcases P.eq_empty_or_nonempty with h | hne
    · refine s1 φ L hφ hc fun x hx ↦ ⟨hs hx, fun h' ↦ ?_⟩
      have : x ∈ P := by rw [hPe]; exact ⟨h', hx⟩
      rw [h] at this
      exact this
    · obtain ⟨B, hB0, hB⟩ := bd hc
      refine ibp_cut (ρ := fun x ↦ infDist x P) (A := 1) (lipschitz_infDist_pt P)
          (fun x ↦ infDist_nonneg) hφ hc (e j) (fun φ' L' h1 h2 h3 h4 ↦ ?_)
          ?_ hvm (hg.integrableOn_isCompact hc) (Mv := C * B)
          (fun x hx ↦ (hv x).trans (mul_le_mul_of_nonneg_left (hB x hx) hC)) (mt := fun _ ↦ C * B)
          (fun t _ x hx _ _ ↦ (hv x).trans (mul_le_mul_of_nonneg_left (hB x hx) hC)) ?_
      · refine s1 φ' L' h1
          h2 fun x hx ↦ ⟨hs (h3 hx), fun h ↦ (h4 x hx).ne' (infDist_zero_of_mem ?_)⟩
        rw [hPe]
        exact ⟨h, h3 hx⟩
      · filter_upwards [hP.countable.ae_notMem volume] with x hx _ h
        exact absurd ((hP.isClosed.mem_iff_infDist_zero hne).2 h) hx
      · have l0 : Tendsto (fun t : ℝ ↦ C * B * (P.ncard * (Real.pi * 4)) * t) (𝓝[>] 0) (𝓝 0) := by
          have : Tendsto (fun t : ℝ ↦ C * B * (P.ncard * (Real.pi * 4)) * t) (𝓝 0)
              (𝓝 (C * B * (P.ncard * (Real.pi * 4)) * 0)) := tendsto_id.const_mul _
          rw [mul_zero] at this
          exact this.mono_left nhdsWithin_le_nhds
        refine squeeze_zero' ?_ ?_ l0
        · filter_upwards [self_mem_nhdsWithin] with t ht
          have ht : 0 < t := ht
          positivity
        · filter_upwards [self_mem_nhdsWithin] with t ht
          have ht : 0 < t := ht
          calc
            _ ≤ C * B / t * (P.ncard * (Real.pi * (2 * t) ^ 2)) := by
              gcongr; exact volume_near hP hne ht.le _
            _ = _ := by
              field_simp
              ring
  intro φ h1 hc _
  rw [Measure.restrict_univ]
  obtain ⟨L, hφ⟩ :=
    (h1.of_le (by simp : (1 : WithTop ℕ∞) ≤ _)).lipschitzWith_of_hasCompactSupport hc one_ne_zero
  obtain ⟨B, hB0, hB⟩ := bd hc
  refine ibp_cut (ρ := β) hβ hβ0 hφ hc (e j)
      (fun φ' L' h1 h2 h3 h4 ↦ s2 φ' L' h1 h2 fun x hx ↦ (hβΩ x).1 (h4 x hx))
      (.of_forall fun x _ h ↦ ⟨?_, hg0 x fun hx ↦ ((hβΩ x).2 hx).ne' h⟩) hvm
      (hg.integrableOn_isCompact hc) (Mv := C * B)
      (fun x hx ↦ (hv x).trans (mul_le_mul_of_nonneg_left (hB x hx) hC)) (mt := fun t ↦ C * (2 * t))
      (fun t _ x _ _ h ↦ (hv x).trans (mul_le_mul_of_nonneg_left h hC)) ?_
  · have := hv x
    rw [h, mul_zero] at this
    exact abs_nonpos_iff.1 this
  · -- the volume of the neighborhoods of the boundary tends to zero
    have cφ : volume (tsupport φ) < ⊤ := (hc : IsCompact (tsupport φ)).measure_lt_top
    have m0 : MeasurableSet (tsupport φ) := (isClosed_tsupport φ).measurableSet
    have k1 : Tendsto (fun t : ℝ ↦ volume (tsupport φ ∩ {x | 0 < β x ∧ β x ≤ t})) (𝓝[>] 0)
        (𝓝 (volume (⋂ t > (0 : ℝ), tsupport φ ∩ {x | 0 < β x ∧ β x ≤ t}))) := by
      refine tendsto_measure_biInter_gt (fun t _ ↦ ?_)
        (fun a b _ hab x hx ↦ ⟨hx.1, hx.2.1, hx.2.2.trans hab⟩)
        ⟨1, one_pos, ((measure_mono inter_subset_left).trans_lt cφ).ne⟩
      have m1 : MeasurableSet {x | 0 < β x} :=
        (isOpen_lt continuous_const hβ.continuous).measurableSet
      have m2 : MeasurableSet {x | β x ≤ t} :=
        (isClosed_le hβ.continuous continuous_const).measurableSet
      exact (m0.inter (m1.inter m2)).nullMeasurableSet
    have k2 : (⋂ t > (0 : ℝ), tsupport φ ∩ {x | 0 < β x ∧ β x ≤ t}) = ∅ := by
      refine eq_empty_of_forall_notMem fun x hx ↦ ?_
      have h2 : 0 < β x := (mem_iInter₂.1 hx 1 one_pos).2.1
      have h3 := (mem_iInter₂.1 hx (β x / 2) (half_pos h2)).2.2
      linarith
    rw [k2, measure_empty] at k1
    have k3 : Tendsto (fun t : ℝ ↦ 2 * t) (𝓝[>] 0) (𝓝[>] 0) := by
      refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
      · have : Tendsto (fun t : ℝ ↦ 2 * t) (𝓝 0) (𝓝 (2 * 0)) := tendsto_id.const_mul 2
        rw [mul_zero] at this
        exact this.mono_left nhdsWithin_le_nhds
      · filter_upwards [self_mem_nhdsWithin] with t ht
        have ht : 0 < t := ht
        exact mul_pos two_pos ht
    have k4 := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp (k1.comp k3)
    have k5 := k4.const_mul (2 * C)
    rw [ENNReal.toReal_zero, mul_zero] at k5
    refine k5.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t ht
    have ht : t ≠ 0 := ne_of_gt ht
    change 2 * C * volume.real (tsupport φ ∩ {x | 0 < β x ∧ β x ≤ 2 * t}) = _
    congr 1
    field_simp

end Confinement
