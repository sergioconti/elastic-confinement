/-
Copyright (c) 2026 Sergio Conti, Francesco Maggi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sergio Conti, Francesco Maggi
-/
import Confinement.Regions.HessLocal
import Confinement.Regions.NewSum

/-!
# The distributional Hessian and (3.5)

[CM], Proposition 3.1, (3.5), and Section 3.2. Let `F₂` be a function on the domain, such that the
gradient has at `z` the local Lipschitz constant `C β / |z - s|`, where `s` is one of the sites of
an edge close to `z`, and `F₂ - F` is quadratically small close to the boundary. Then the classical
second derivatives of `F₂` are in weak `L²`, with the constant `C² A² / a₀²` (`hess_weak`), and the
ones of `F₂ - F`, extended by zero, are the distributional derivatives of the gradient of `F₂ - F`
on `ℝ²` (`hess_dist`).
-/

open Set Metric Filter Topology MeasureTheory
open scoped NNReal ENNReal

namespace Confinement

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)

namespace Dyadic.Dart

variable {a₀ κ K : ℝ} {F : ℝ² → ℝ} {V : ℝ² → ℝ²} {R : Region} {N : ℕ} {x : Key × ℕ → ℝ}
  {Y : Coord R.β R.A a₀} (M : MeshOK κ K N x Y)

/-- The bound for the second derivatives. -/
noncomputable def kap (C : ℝ) (h : Dart N x Y) (z : ℝ²) : ℝ :=
  C * R.β h.s₁ * max (1 / ‖z - h.s₁‖) (1 / ‖z - h.s₂‖)

/-- **The estimate for the second derivatives** in the domain without the sites. The square of the
edge is close to the point. -/
structure HessOK (F₂ : ℝ² → ℝ) (C L : ℝ) (N : ℕ) (x : Key × ℕ → ℝ)
    (Y : Coord R.β R.A a₀) : Prop where
  diff : ∀ z ∈ Parts.dom N x Y, DifferentiableAt ℝ F₂ z
  bound : ∀ z ∈ Parts.dom N x Y, ∃ h : Dart N x Y,
    z ≠ h.s₁ ∧ z ≠ h.s₂ ∧ (∀ w ∈ hsq h.q.1.1.1.1, ‖w - z‖ ≤ L) ∧ Lp (kap C h z) (fderiv ℝ F₂) z
  loc : ∀ z ∈ Parts.dom N x Y, ∃ K, ∀ᶠ y in 𝓝 z, Lp K (fderiv ℝ F₂) y

include M in
/-- The sites are locally finite. -/
lemma sites_near {S : Set ℝ²} (hS : ∀ z ∈ S, 0 < R.β z)
    (hc : IsCompact S) : ((⋃ q, sites N (Y.S q) (qt N x q)) ∩ S).Finite := by
  refine hc.induction_on (p := fun T ↦ ((⋃ q, sites N (Y.S q) (qt N x q)) ∩ T).Finite)
      (by simp) (fun s t hst ht ↦ ht.subset (inter_subset_inter_right _ hst))
      (fun s t hs ht ↦ by rw [inter_union_distrib_left]; exact hs.union ht) fun z hz ↦ ?_
  obtain ⟨U, hU, hf⟩ := Y.locallyFinite_S M.hA M.ha M.ha' M.hβ (hS z hz)
  refine ⟨U, mem_nhdsWithin_of_mem_nhds hU,
      (hf.biUnion fun q _ ↦ sites_finite (N := N) (P := Y.S q) (t := qt N x q)).subset ?_⟩
  rintro y ⟨h1, h2⟩
  obtain ⟨q, hq⟩ := mem_iUnion.1 h1
  exact mem_iUnion₂.2 ⟨q, ⟨y, sites_subset (M.sited q) hq, h2⟩, hq⟩

include M in
/-- The sites have measure zero. -/
lemma ae_dom : ∀ᵐ z, 0 < R.β z → z ∈ Parts.dom N x Y := by
  have hc : Countable (Dart N x Y) := countable_dart M
  have h1 : ∀ᵐ z : ℝ², ∀ h : Dart N x Y, z ≠ h.s₁ := ae_all_iff.2 fun h ↦ by simp [ae_iff]
  filter_upwards [h1] with z h1 hz
  refine ⟨hz, fun q hq ↦ ?_⟩
  obtain ⟨h, -, h2⟩ := site_dart M hq
  exact h1 h h2.symm

variable {F₂ : ℝ² → ℝ} {C L : ℝ} (H : HessOK F₂ C L N x Y)

include M H in
/-- **[CM], (3.5)**, with the classical second derivatives. -/
theorem hess_weak (hC : 0 ≤ C) (hβ0 : ∀ z, 0 ≤ R.β z) {D D' : Set ℝ²}
    (hD : ∀ z ∈ D, ∀ w, 0 < R.β w → ‖w - z‖ ≤ L → w ∈ D') {s : ℝ} (hs : 0 < s) :
    ENNReal.ofReal (s ^ 2) * volume {z | (z ∈ D ∧ 0 < R.β z) ∧ s < frob (hess F₂ z)} ≤
    ENNReal.ofReal (8 * Real.pi * C ^ 2) *
    (ENNReal.ofReal (1024 * (R.A ^ 2 / a₀ ^ 2)) * (nT N * (maxLen * volume D'))) := by
  have hc : Countable (Dart N x Y) := countable_dart M
  have hp := Real.pi_pos
  have e1 : volume {z | (z ∈ D ∧ 0 < R.β z) ∧ s < frob (hess F₂ z)} ≤
      volume {z | z ∈ D ∩ Parts.dom N x Y ∧ s < frob (hess F₂ z)} := by
    refine measure_mono_ae ?_
    filter_upwards [ae_dom M] with z hz h
    exact ⟨⟨h.1.1, hz h.1.2⟩, h.2⟩
  refine (mul_le_mul_right e1 _).trans ?_
  have e2 :=
    weak_of_points (ι := {h : Dart N x Y // hsq h.q.1.1.1.1 ⊆ D'}) (f := fun z ↦ frob (hess F₂ z))
      (E := D ∩ Parts.dom N x Y) (c := fun h ↦ 2 * (C * R.β h.1.s₁)) (p₁ := fun h ↦ h.1.s₁)
      (p₂ := fun h ↦ h.1.s₂) (fun h ↦ by have := hβ0 h.1.s₁; positivity) (fun z hz ↦ by
      obtain ⟨h, h1, h2, h3, h4⟩ := H.bound z hz.2
      refine ⟨⟨h, fun w hw ↦ hD z hz.1 w (hsq_subset M.hA M.ha _ hw) (h3 w hw)⟩, h1, h2, ?_⟩
      have h5 : 0 ≤ kap C h z :=
        mul_nonneg (mul_nonneg hC (hβ0 _)) (le_max_of_le_left (by positivity))
      refine (frob_le_of_lp h5 h4).trans (le_of_eq ?_)
      rw [kap]
      ring) hs
  refine e2.trans (tsum_dart_le M D' (fun h ↦
    ENNReal.ofReal (2 * Real.pi) * ENNReal.ofReal ((2 * (C * R.β h.s₁)) ^ 2)) _ fun h ↦ le_of_eq ?_)
  rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
  congr 1
  ring

/-- The second derivatives of `F₂ - F`, extended by zero. -/
noncomputable def hD (F F₂ : ℝ² → ℝ) (Ω : Set ℝ²) (i j : Fin 2) (q : ℝ²) : ℝ :=
  Ω.indicator (fun q ↦ hess F₂ q i j - hess F q i j) q

lemma measurable_hess (F : ℝ² → ℝ) (i j : Fin 2) : Measurable fun q ↦ hess F q i j :=
  measurable_fderiv_apply_const ℝ _ _

variable {δ Cδ : ℝ}

include M H in
/-- **The second derivatives are locally integrable.** -/
theorem hD_int (hadm : Admissible δ Cδ F V R) (hC : 0 ≤ C)
    (i j : Fin 2) : LocallyIntegrable (hD F F₂ R.Ω i j) := by
  have hβ0 : ∀ z, 0 ≤ R.β z := fun z ↦ by
    by_cases hz : z ∈ R.Ω
    · exact (hadm.β_pos z hz).le
    · rw [hadm.β_zero z hz]
  have hΩ := hadm.isOpen.measurableSet
  have hm : Measurable (hD F F₂ R.Ω i j) :=
    ((measurable_hess F₂ i j).sub (measurable_hess F i j)).indicator hΩ
  intro z
  refine ⟨closedBall z 1, closedBall_mem_nhds z one_pos, hm.aestronglyMeasurable, ?_⟩
  obtain ⟨μ, hμ⟩ : ∃ μ, μ = volume.restrict (closedBall z 1) := ⟨_, rfl⟩
  have μf : μ univ < ⊤ := by
    rw [hμ, Measure.restrict_apply_univ]
    exact measure_closedBall_lt_top
  obtain ⟨W, hW⟩ :
      ∃ W, W = ENNReal.ofReal (8 * Real.pi * C ^ 2) * (ENNReal.ofReal (1024 * (R.A ^ 2 / a₀ ^ 2)) *
      (nT N * (maxLen * volume (closedBall z (1 + L))))) := ⟨_, rfl⟩
  have Wf : W < ⊤ := by
    rw [hW, nT]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (ENNReal.mul_lt_top ENNReal.ofReal_lt_top
      (ENNReal.mul_lt_top (ENNReal.natCast_lt_top _) (ENNReal.mul_lt_top (ENNReal.natCast_lt_top _)
        measure_closedBall_lt_top)))
  obtain ⟨g, hg⟩ : ∃ g : ℝ² → ℝ, g = R.Ω.indicator fun q ↦ frob (hess F₂ q) := ⟨_, rfl⟩
  have g0 : ∀ q, 0 ≤ g q := fun q ↦ by rw [hg]; exact indicator_nonneg (fun q _ ↦ frob_nonneg _) q
  have gm : Measurable g := by
    rw [hg]
    refine Measurable.indicator ?_ hΩ
    have := measurable_hess F₂
    unfold frob
    fun_prop
  have key := lintegral_le_of_weak (μ := μ) (g := g) gm.aemeasurable g0 (W := W) fun s hs ↦ by
    have h1 :=
      hess_weak M H hC hβ0 (D := closedBall z 1) (D' := closedBall z (1 + L)) (fun q hq w _ hw ↦ by
      rw [mem_closedBall] at hq ⊢
      rw [← dist_eq_norm] at hw
      linarith [dist_triangle w q z]) hs
    rw [← hW] at h1
    refine le_trans ?_ h1
    rw [hμ, Measure.restrict_apply (measurableSet_lt measurable_const gm)]
    gcongr
    rintro q ⟨q1, q2⟩
    have q3 : q ∈ R.Ω := by
      by_contra h
      have q1 : s < g q := q1
      rw [hg, indicator_of_notMem h] at q1
      exact hs.not_gt q1
    refine ⟨⟨q2, hadm.β_pos q q3⟩, ?_⟩
    have q1 : s < g q := q1
    rwa [hg, indicator_of_mem q3] at q1
  rw [HasFiniteIntegral, ← hμ]
  have h2 : ∀ q, ‖hD F F₂ R.Ω i j q‖ₑ ≤ ENNReal.ofReal (g q) + ENNReal.ofReal R.A := fun q ↦ by
    rw [← ENNReal.ofReal_add (g0 q) hadm.A_pos.le, ← ofReal_norm, Real.norm_eq_abs]
    refine ENNReal.ofReal_le_ofReal ?_
    by_cases hq : q ∈ R.Ω
    · rw [hD, hg, indicator_of_mem hq, indicator_of_mem hq]
      exact (abs_sub _ _).trans
        (add_le_add (abs_le_frob _ i j) ((abs_le_frob _ i j).trans (hadm.hess_le q hq)))
    · rw [hD, hg, indicator_of_notMem hq, indicator_of_notMem hq, abs_zero, zero_add]
      exact hadm.A_pos.le
  calc _ ≤ ∫⁻ q, ENNReal.ofReal (g q) + ENNReal.ofReal R.A ∂μ := lintegral_mono h2
    _ = ∫⁻ q, ENNReal.ofReal (g q) ∂μ + ENNReal.ofReal R.A * μ univ := by
      rw [lintegral_add_right _ measurable_const, lintegral_const]
    _ < ⊤ := ENNReal.add_lt_top.2
        ⟨key.trans_lt (ENNReal.add_lt_top.2 ⟨μf, Wf⟩), ENNReal.mul_lt_top ENNReal.ofReal_lt_top μf⟩

include M H in
/-- **The distributional Hessian.** -/
theorem hess_dist (hadm : Admissible δ Cδ F V R) (hC : 0 ≤ C) {Cd : ℝ} (hCd : 0 ≤ Cd)
    (h0 : ∀ z ∉ R.Ω, F₂ z = F z) (h1 : ∀ z ∈ R.Ω, |F₂ z - F z| ≤ Cd * (R.β z ^ 2 / R.A))
    (h2 : ∀ z ∈ R.Ω, Lp (Cd * R.β z) (fun y ↦ F₂ y - F y) z) (i j : Fin 2) :
    HasWeakPartialDeriv j (hD F F₂ R.Ω i j) (fun q ↦ fderiv ℝ (fun x ↦ F₂ x - F x) q (e i))
    univ := by
  have hA := hadm.A_pos
  have hβ0 : ∀ z, 0 ≤ R.β z := fun z ↦ by
    by_cases hz : z ∈ R.Ω
    · exact (hadm.β_pos z hz).le
    · rw [hadm.β_zero z hz]
  have hβ : ∀ q, 0 < R.β q ↔ q ∈ R.Ω := fun q ↦ ⟨fun h ↦ by
    by_contra hq
    exact h.ne' (hadm.β_zero q hq), hadm.β_pos q⟩
  have hL : LipschitzWith R.A.toNNReal R.β := LipschitzWith.of_dist_le_mul fun z w ↦ by
    rw [Real.coe_toNNReal _ hA.le, Real.dist_eq, dist_eq_norm]
    exact hadm.β_lip z w
  have hdom : R.Ω \ (⋃ q, sites N (Y.S q) (qt N x q)) = Parts.dom N x Y := by
    ext z
    rw [Set.mem_sdiff, mem_iUnion, not_exists, ← hβ]
    rfl
  have hO := Parts.isOpen_dom M
  have ne : ‖(e i : ℝ²)‖ = 1 := by simp
  -- the function close to a point of the domain
  have ev : ∀ z ∈ Parts.dom N x Y, (fun q ↦ fderiv ℝ (fun x ↦ F₂ x - F x) q (e i)) =ᶠ[𝓝 z]
      fun q ↦ fderiv ℝ F₂ q (e i) - fderiv ℝ F q (e i) := fun z hz ↦ by
    filter_upwards [hO.mem_nhds hz] with y hy
    have d1 : DifferentiableAt ℝ F y :=
      (hadm.smooth_F.contDiffAt (hadm.isOpen.mem_nhds ((hβ y).1 hy.1))).differentiableAt (by simp)
    rw [fderiv_fun_sub (H.diff y hy) d1, sub_apply]
  have sm : ∀ z ∈ R.Ω, ContDiffAt ℝ 1 (fun q ↦ fderiv ℝ F q (e i)) z :=
    fun z hz ↦ ((hadm.smooth_F.contDiffAt (hadm.isOpen.mem_nhds hz)).fderiv_right
      (m := 1) (by norm_cast)).clm_apply contDiffAt_const
  have l1 : ∀ z ∈ Parts.dom N x Y, ∃ K, ∀ᶠ y in 𝓝 z, Lp K (fun q ↦ fderiv ℝ F₂ q (e i)) y :=
    fun z hz ↦ by
    obtain ⟨K, hK⟩ := H.loc z hz
    exact ⟨K, hK.mono fun y hy ↦ lp_apply hy i⟩
  refine weak_ext (S := ⋃ q, sites N (Y.S q) (qt N x q)) (C := Cd) hL hβ hβ0
      (by rw [hdom]; exact hO) (fun S hS hc ↦ sites_near M (fun z hz ↦ (hβ z).2 (hS hz)) hc) hCd
      (fun z ↦ ?_) (measurable_fderiv_apply_const ℝ _ _).aestronglyMeasurable (fun z hz ↦ ?_) ?_
      (fun z hz ↦ ?_) (hD_int M H hadm hC i j)
  · -- the bound for the gradient
    have h3 : ‖fderiv ℝ (fun x ↦ F₂ x - F x) z‖ ≤ Cd * R.β z := by
      by_cases hz : z ∈ R.Ω
      · exact fderiv_le_of_lp (mul_nonneg hCd (hβ0 z)) (h2 z hz)
      · rw [hadm.β_zero z hz, mul_zero]
        refine le_of_forall_pos_le_add fun ε hε ↦ ?_
        rw [zero_add]
        refine fderiv_le_of_lp hε.le ?_
        have h4 : 0 < ε / (Cd * R.A + 1) := by positivity
        filter_upwards [ball_mem_nhds z h4] with y hy
        rw [mem_ball, dist_eq_norm, lt_div_iff₀ (by positivity)] at hy
        rw [h0 z hz, sub_self, sub_zero, Real.norm_eq_abs]
        by_cases hy' : y ∈ R.Ω
        · refine (h1 y hy').trans ?_
          have h5 := (le_abs_self _).trans (hadm.β_lip y z)
          rw [hadm.β_zero z hz, sub_zero] at h5
          have h6 := pow_le_pow_left₀ (hβ0 y) h5 2
          calc _ ≤ Cd * ((R.A * ‖y - z‖) ^ 2 / R.A) := by gcongr
            _ = ‖y - z‖ * (Cd * R.A) * ‖y - z‖ := by field_simp
            _ ≤ ε * ‖y - z‖ := by
              gcongr
              nlinarith [norm_nonneg (y - z)]
        · rw [h0 y hy', sub_self, abs_zero]
          positivity
    have := (fderiv ℝ (fun x ↦ F₂ x - F x) z).le_of_opNorm_le h3 (e i)
    rwa [ne, mul_one] at this
  · -- the gradient is locally Lipschitz
    rw [hdom] at hz
    obtain ⟨K₁, hK₁⟩ := l1 z hz
    obtain ⟨K₂, T, hT, hK₂⟩ := (sm z ((hβ z).1 hz.1)).exists_lipschitzOnWith
    refine ⟨K₁ + K₂, ?_⟩
    filter_upwards [hK₁, eventually_mem_nhds_iff.2 hT, (ev z hz).eventually_nhds] with y y1 y2 y3
    filter_upwards [y1, y2, y3] with w w1 w2 w3
    have w4 := hK₂.dist_le_mul w w2 y (mem_of_mem_nhds y2)
    rw [dist_eq_norm, dist_eq_norm] at w4
    rw [w3, y3.self_of_nhds, sub_sub_sub_comm, add_mul]
    exact (norm_sub_le _ _).trans (add_le_add w1 w4)
  · -- the classical derivatives
    filter_upwards [ae_diff_of_locLp l1, ae_dom M] with z z1 z2 hz
    have hz' := z2 ((hβ z).2 hz)
    rw [(ev z hz').fderiv_eq, fderiv_fun_sub (z1 hz') ((sm z hz).differentiableAt (by simp)),
      sub_apply, hD, indicator_of_mem hz]
    rfl
  · rw [hD, indicator_of_notMem hz]

end Dyadic.Dart

end Confinement
