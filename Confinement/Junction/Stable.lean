/-
Copyright (c) 2026 Sergio Conti, Francesco Maggi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sergio Conti, Francesco Maggi
-/
import Confinement.Junction.Exact

/-!
# Exact pairs close to a reference pair

[CM], Lemma 7.1 (H1), and Remark 5.1. A family of exact pairs depends smoothly on a parameter `z`,
and for `z = z₀` the scalar is a quadratic polynomial in the first variable. Then the assumption
(H1) of the filling lemma holds for `z` close to `z₀`, with a constant which depends only on the
reference pair.
-/

open Set Metric Filter Topology
open scoped ContDiff

namespace Confinement

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)

namespace Stab

variable {Z W E : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z] [NormedAddCommGroup W]
  [NormedSpace ℝ W] [NormedAddCommGroup E] [NormedSpace ℝ E]

lemma two_le : (2 : WithTop ℕ∞) ≤ ∞ := WithTop.coe_le_coe.2 (le_top : (2 : ℕ∞) ≤ ⊤)
lemma three_le : (3 : WithTop ℕ∞) ≤ ∞ := WithTop.coe_le_coe.2 (le_top : (3 : ℕ∞) ≤ ⊤)

/-- The derivative with respect to the second variable. -/
noncomputable def pd (F : Z × W → E) (p : Z × W) : W →L[ℝ] E := (fderiv ℝ F p).comp (.inr ℝ Z W)

variable {F : Z × W → E} {U : Set (Z × W)} {z z₀ : Z} {q : W}

lemma pd_eq (h : DifferentiableAt ℝ F (z, q)) : fderiv ℝ (fun y ↦ F (z, y)) q = pd F (z, q) :=
  (h.hasFDerivAt.comp q (hasFDerivAt_prodMk_right z q)).fderiv

lemma pd_smooth (hU : IsOpen U) (h : ContDiffOn ℝ ∞ F U) : ContDiffOn ℝ ∞ (pd F) U :=
  (h.fderiv_of_isOpen hU (m := ∞) (by simp)).clm_comp contDiffOn_const

lemma diff (hU : IsOpen U) (h : ContDiffOn ℝ ∞ F U) (hq : (z, q) ∈ U) :
    DifferentiableAt ℝ F (z, q) := (h.contDiffAt (hU.mem_nhds hq)).differentiableAt (by simp)

omit [NormedSpace ℝ Z] [NormedSpace ℝ W] in
lemma ev (hU : IsOpen U) (hq : (z, q) ∈ U) : ∀ᶠ y in 𝓝 q, (z, y) ∈ U :=
  (Continuous.prodMk_right z).continuousAt.eventually (hU.mem_nhds hq)

lemma smooth_right (hU : IsOpen U) (h : ContDiffOn ℝ ∞ F U)
    (hq : (z, q) ∈ U) : ContDiffAt ℝ ∞ (fun y ↦ F (z, y)) q :=
  ContDiffAt.comp q (g := F) (h.contDiffAt (hU.mem_nhds hq)) (contDiff_prodMk_right z).contDiffAt

lemma pd_ev (hU : IsOpen U) (h : ContDiffOn ℝ ∞ F U)
    (hq : (z, q) ∈ U) : fderiv ℝ (fun y ↦ F (z, y)) =ᶠ[𝓝 q] fun y ↦ pd F (z, y) :=
  (ev hU hq).mono fun _ hy ↦ pd_eq (diff hU h hy)

lemma pd_two (hU : IsOpen U) (h : ContDiffOn ℝ ∞ F U) (hq : (z, q) ∈ U) :
    fderiv ℝ (fderiv ℝ fun y ↦ F (z, y)) q = pd (pd F) (z, q) := by
  rw [(pd_ev hU h hq).fderiv_eq, pd_eq (diff hU (pd_smooth hU h) hq)]

lemma pd_three (hU : IsOpen U) (h : ContDiffOn ℝ ∞ F U) (hq : (z, q) ∈ U) :
    fderiv ℝ (fderiv ℝ (fderiv ℝ fun y ↦ F (z, y))) q = pd (pd (pd F)) (z, q) := by
  have : fderiv ℝ (fderiv ℝ fun y ↦ F (z, y)) =ᶠ[𝓝 q] fun y ↦ pd (pd F) (z, y) :=
    (ev hU hq).mono fun _ hy ↦ pd_two hU h hy
  rw [this.fderiv_eq, pd_eq (diff hU (pd_smooth hU (pd_smooth hU h)) hq)]

omit [NormedSpace ℝ Z] [NormedSpace ℝ W] in
/-- Strict inequalities on a compact set are stable. -/
lemma tube (hU : IsOpen U) {K : Set W} (hK : IsCompact K)
    (hKU : ∀ q ∈ K, (z₀, q) ∈ U) {φ : Z × W → ℝ} (hφ : ContinuousOn φ U) {c : ℝ}
    (h : ∀ q ∈ K, φ (z₀, q) < c) : ∀ᶠ z in 𝓝 z₀, ∀ q ∈ K, (z, q) ∈ U ∧ φ (z, q) < c :=
  hK.eventually_forall_of_forall_eventually fun q hq ↦ (hU.eventually_mem (hKU q hq)).and
    ((hφ.continuousAt (hU.mem_nhds (hKU q hq))).eventually (eventually_lt_nhds (h q hq)))

/-- Functions of one variable which are close to a constant. -/
lemma flat {k : Z × ℝ → ℝ} {U : Set (Z × ℝ)} (hU : IsOpen U)
    (hk : ContDiffOn ℝ ∞ k U) {K : Set ℝ} (hK : IsCompact K)
    (hKU : ∀ q ∈ K, (z₀, q) ∈ U) {c : ℝ} (h : ∀ x ∈ K, ∀ᶠ y in 𝓝 x, k (z₀, y) = c)
    {ε : ℝ} (hε : 0 < ε) : ∀ᶠ z in 𝓝 z₀, ∀ x ∈ K, (z, x) ∈ U ∧ |k (z, x) - c| < ε ∧
    |deriv (fun y ↦ k (z, y)) x| < ε ∧ |deriv (deriv fun y ↦ k (z, y)) x| < ε := by
  obtain ⟨φ, hφ⟩ : ∃ φ : Z × ℝ → ℝ, φ = fun p ↦ pd k p 1 := ⟨_, rfl⟩
  obtain ⟨χ, hχ⟩ : ∃ χ : Z × ℝ → ℝ, χ = fun p ↦ pd φ p 1 := ⟨_, rfl⟩
  have s1 : ContDiffOn ℝ ∞ φ U := by rw [hφ]; exact (pd_smooth hU hk).clm_apply contDiffOn_const
  have s2 : ContDiffOn ℝ ∞ χ U := by rw [hχ]; exact (pd_smooth hU s1).clm_apply contDiffOn_const
  have d1 : ∀ z x, (z, x) ∈ U → deriv (fun y ↦ k (z, y)) x = φ (z, x) := fun z x hx ↦ by
    rw [hφ, ← fderiv_apply_one_eq_deriv, pd_eq (diff hU hk hx)]
  have d2 : ∀ z x, (z, x) ∈ U → deriv (deriv fun y ↦ k (z, y)) x = χ (z, x) := fun z x hx ↦ by
    have : (deriv fun y ↦ k (z, y)) =ᶠ[𝓝 x] fun y ↦ φ (z, y) := (ev hU hx).mono fun _ hy ↦ d1 _ _ hy
    rw [this.deriv_eq, hχ, ← fderiv_apply_one_eq_deriv, pd_eq (diff hU s1 hx)]
  have z1 : ∀ x ∈ K, ∀ᶠ y in 𝓝 x, φ (z₀, y) = 0 := fun x hx ↦ by
    filter_upwards [(h x hx).eventually_nhds, ev hU (hKU x hx)] with y hy hy'
    rw [← d1 _ _ hy', Filter.EventuallyEq.deriv_eq (f := fun _ ↦ c) hy, deriv_const]
  have z2 : ∀ x ∈ K, χ (z₀, x) = 0 := fun x hx ↦ by
    have : (deriv fun y ↦ k (z₀, y)) =ᶠ[𝓝 x] fun _ ↦ 0 := by
      filter_upwards [z1 x hx, ev hU (hKU x hx)] with y hy hy'
      rw [d1 _ _ hy', hy]
    rw [← d2 _ _ (hKU x hx), this.deriv_eq, deriv_const]
  have t1 := tube hU hK hKU (φ := fun p ↦ |k p - c|) ((hk.continuousOn.sub continuousOn_const).abs)
      (c := ε) fun q hq ↦ by
    simpa [(h q hq).self_of_nhds] using hε
  have t2 := tube hU hK hKU (φ := fun p ↦ |φ p|) s1.continuousOn.abs (c := ε) fun q hq ↦ by
    simpa [(z1 q hq).self_of_nhds] using hε
  have t3 := tube hU hK hKU (φ := fun p ↦ |χ p|) s2.continuousOn.abs
      (c := ε) fun q hq ↦ by simpa [z2 q hq] using hε
  filter_upwards [t1, t2, t3] with z h1 h2 h3 x hx
  have hm := (h1 x hx).1
  exact ⟨hm,
    (h1 x hx).2, by rw [d1 _ _ hm]; exact (h2 x hx).2, by rw [d2 _ _ hm]; exact (h3 x hx).2⟩

/-- The derivatives of the reference pair. -/
lemma ref_deriv {g : ℝ² → ℝ} {q : ℝ²} {α β c : ℝ}
    (h : ∀ᶠ y in 𝓝 q, g y = α + β * y 0 + c / 2 * y 0 ^ 2) :
    (∀ᶠ y in 𝓝 q, fderiv ℝ g y = (β + c * y 0) • co 0) ∧ (∀ᶠ y in 𝓝 q, fderiv ℝ (fderiv ℝ g) y =
    (c • co 0 : ℝ² →L[ℝ] ℝ).smulRight (co 0)) ∧ fderiv ℝ (fderiv ℝ (fderiv ℝ g)) q = 0 := by
  have h1 : ∀ᶠ y in 𝓝 q, fderiv ℝ g y = (β + c * y 0) • co 0 := by
    filter_upwards [h.eventually_nhds] with y hy
    have hx := hasFDerivAt_co 0 y
    have : HasFDerivAt (fun y : ℝ² ↦ α + β * y 0 + c / 2 * y 0 ^ 2)
        ((β + c * y 0) • co 0 : ℝ² →L[ℝ] ℝ) y := by
      refine (((hx.const_mul β).const_add α).add ((hx.pow 2).const_mul (c / 2))).congr_fderiv ?_
      ext d
      simp
      ring
    rw [Filter.EventuallyEq.fderiv_eq hy, this.fderiv]
  have h2 : ∀ᶠ y in 𝓝 q, fderiv ℝ (fderiv ℝ g) y = (c • co 0 : ℝ² →L[ℝ] ℝ).smulRight (co 0) := by
    filter_upwards [h1.eventually_nhds] with y hy
    have := (((hasFDerivAt_co 0 y).const_mul c).const_add β).smul_const (co 0 : ℝ² →L[ℝ] ℝ)
    rw [Filter.EventuallyEq.fderiv_eq hy, this.fderiv]
  refine ⟨h1, h2, ?_⟩
  rw [Filter.EventuallyEq.fderiv_eq h2]
  simp

variable {f : Z × ℝ² → ℝ} {v : Z × ℝ² → ℝ²} {U : Set (Z × ℝ²)}

lemma ax_eq (x : ℝ) : (!₂[x, 0] : ℝ²) = x • e 0 := by ext i; fin_cases i <;> simp [e]

/-- **[CM], Lemma 7.1 (H1).** -/
theorem side_stable (hU : IsOpen U) (sf : ContDiffOn ℝ ∞ f U)
    (sv : ContDiffOn ℝ ∞ v U) {r : ℝ} (hB : ∀ q ∈ closedBall (0 : ℝ²) r, (z₀, q) ∈ U)
    (hE : ∀ z q, (z, q) ∈ U → ∀ d, qs (fun y ↦ f (z, y)) (comps fun y ↦ v (z, y)) q d = 0)
    {α β c M : ℝ} (hM : 1 ≤ M)
    (hf : ∀ q ∈ closedBall (0 : ℝ²) r, ∀ᶠ y in 𝓝 q, f (z₀, y) = α + β * y 0 + c / 2 * y 0 ^ 2)
    (h1 : ∀ q ∈ closedBall (0 : ℝ²) r, |β + c * q 0| < M)
    (h2 : ∀ q ∈ closedBall (0 : ℝ²) r, ‖fderiv ℝ (fun y ↦ v (z₀, y)) q‖ < M)
    (h3 : |c| < M) (h4 : 1 / M < |c|) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ z in 𝓝 z₀, ∀ ℓ, sideN M ℓ ⊆ closedBall 0 r → ∃ κ m : ℝ → ℝ, Side M ℓ (fun y ↦ f (z, y))
    (fun y ↦ v (z, y)) κ m ∧ ∀ x ∈ Ioo (-(1 / M)) (ℓ + 1 / M), |κ x - c| ≤ ε ∧ |m x| ≤ ε := by
  have hM0 : 0 < 1 / M := by positivity
  obtain ⟨ε', hε', a1, a2, a3, a4⟩ :
      ∃ ε', 0 < ε' ∧ ε' ≤ ε ∧ ε' ≤ M - |c| ∧ ε' ≤ |c| - 1 / M ∧ ε' ≤ M :=
    ⟨min (min ε (M - |c|)) (min (|c| - 1 / M) M), by
      have : 0 < M - |c| := by linarith
      have : 0 < |c| - 1 / M := by linarith
      positivity, (min_le_left _ _).trans (min_le_left _ _),
        (min_le_left _ _).trans (min_le_right _ _),
        (min_le_right _ _).trans (min_le_left _ _), (min_le_right _ _).trans (min_le_right _ _)⟩
  have hc : c ≠ 0 := fun h ↦ by rw [h, abs_zero] at h4; linarith
  have hK := isCompact_closedBall (0 : ℝ²) r
  have p1 := pd_smooth hU sf
  have p2 := pd_smooth hU p1
  have p3 := pd_smooth hU p2
  have refd := fun q hq ↦ ref_deriv (hf q hq)
  -- the bounds on the ball
  have t1 := tube hU hK hB (φ := fun p ↦ ‖pd f p‖) p1.continuousOn.norm (c := M) fun q hq ↦ by
    rw [← pd_eq (diff hU sf (hB q hq)), (refd q hq).1.self_of_nhds, norm_smul, Real.norm_eq_abs]
    exact (mul_le_of_le_one_right (abs_nonneg _) (norm_co_le 0)).trans_lt (h1 q hq)
  have t2 :=
    tube hU hK hB (φ := fun p ↦ ‖pd v p‖) (pd_smooth hU sv).continuousOn.norm (c := M) fun q hq ↦ by
    rw [← pd_eq (diff hU sv (hB q hq))]
    exact h2 q hq
  have t3 :=
    tube hU hK hB (φ := fun p ↦ ‖pd (pd (pd f)) p‖) p3.continuousOn.norm (c := M) fun q hq ↦ by
    rw [← pd_three hU sf (hB q hq), (refd q hq).2.2, norm_zero]
    linarith
  -- the curvature and the kernel
  obtain ⟨k, hk⟩ : ∃ k : Z × ℝ → ℝ, k = fun p ↦ pd (pd f) (p.1, p.2 • e 0) (e 0) (e 0) := ⟨_, rfl⟩
  obtain ⟨k', hk'⟩ :
      ∃ k' : Z × ℝ → ℝ, k' = fun p ↦ pd (pd f) (p.1, p.2 • e 0) (e 0) (e 1) := ⟨_, rfl⟩
  obtain ⟨j, hj⟩ : ∃ j : Z × ℝ → Z × ℝ², j = fun p ↦ (p.1, p.2 • e 0) := ⟨_, rfl⟩
  have cj : ContDiff ℝ ∞ j := by
    rw [hj]; exact contDiff_fst.prodMk (contDiff_snd.smul contDiff_const)
  have oU : IsOpen (j ⁻¹' U) := hU.preimage cj.continuous
  have sk0 : ContDiffOn ℝ ∞ (fun p ↦ pd (pd f) (j p)) (j ⁻¹' U) := p2.comp cj.contDiffOn fun _ h ↦ h
  have sk : ContDiffOn ℝ ∞ k (j ⁻¹' U) := by
    have : k = fun p ↦ pd (pd f) (j p) (e 0) (e 0) := by rw [hk, hj]
    rw [this]
    exact (sk0.clm_apply contDiffOn_const).clm_apply contDiffOn_const
  have sk' : ContDiffOn ℝ ∞ k' (j ⁻¹' U) := by
    have : k' = fun p ↦ pd (pd f) (j p) (e 0) (e 1) := by rw [hk', hj]
    rw [this]
    exact (sk0.clm_apply contDiffOn_const).clm_apply contDiffOn_const
  obtain ⟨U₁, hU₁⟩ : ∃ U₁, U₁ = j ⁻¹' U ∩ k ⁻¹' {0}ᶜ := ⟨_, rfl⟩
  have oU₁ : IsOpen U₁ := by
    rw [hU₁]; exact sk.continuousOn.isOpen_inter_preimage oU isOpen_compl_singleton
  have sm : ContDiffOn ℝ ∞ (fun p ↦ k' p / k p) U₁ := by
    refine (sk'.mono ?_).div (sk.mono ?_) ?_
    · rw [hU₁]; exact inter_subset_left
    · rw [hU₁]; exact inter_subset_left
    · rw [hU₁]; exact fun x hx ↦ hx.2
  have ball : ∀ x ∈ Icc (-r) r, x • (e 0 : ℝ²) ∈ closedBall 0 r := fun x hx ↦ by
    rw [mem_closedBall_zero_iff, norm_smul, show ‖(e 0 : ℝ²)‖ = 1 by simp [e], mul_one]
    exact abs_le.2 hx
  have ref0 : ∀ x ∈ Icc (-r) r, ∀ᶠ y in 𝓝 x, k (z₀, y) = c ∧ k' (z₀, y) = 0 := fun x hx ↦ by
    have hc0 : Tendsto (fun y : ℝ ↦ y • (e 0 : ℝ²)) (𝓝 x) (𝓝 (x • e 0)) :=
      (continuous_id.smul continuous_const).continuousAt
    filter_upwards [hc0.eventually (refd _ (ball x hx)).2.1,
      hc0.eventually (ev hU (hB _ (ball x hx)))] with y hy hy'
    rw [pd_two hU sf hy'] at hy
    rw [hk, hk']
    simp only [hy]
    simp
  have hKU : ∀ x ∈ Icc (-r) r, (z₀, x) ∈ U₁ := fun x hx ↦ by
    rw [hU₁, hj]
    refine ⟨hB _ (ball x hx), ?_⟩
    rw [mem_preimage, (ref0 x hx).self_of_nhds.1]
    exact hc
  have b1 := flat oU₁ (sk.mono (by rw [hU₁]; exact inter_subset_left)) isCompact_Icc hKU
      (fun x hx ↦ (ref0 x hx).mono fun _ h ↦ h.1) hε'
  have b2 := flat oU₁ sm isCompact_Icc hKU (c := 0)
      (fun x hx ↦ (ref0 x hx).mono fun _ h ↦ by rw [h.2, zero_div]) hε'
  filter_upwards [t1, t2, t3, b1, b2] with z t1 t2 t3 b1 b2 ℓ hℓ
  have mU : ∀ q ∈ sideN M ℓ, (z, q) ∈ U := fun q hq ↦ (t1 q (hℓ hq)).1
  have mx : ∀ x ∈ Ioo (-(1 / M)) (ℓ + 1 / M), x ∈ Icc (-r) r ∧ x • (e 0 : ℝ²) ∈ sideN M ℓ :=
    fun x hx ↦ by
    have h : x • (e 0 : ℝ²) ∈ sideN M ℓ := by
      rw [← ax_eq]
      exact ⟨by simpa using hx, by simpa using hM0⟩
    have h' := mem_closedBall_zero_iff.1 (hℓ h)
    rw [norm_smul, show ‖(e 0 : ℝ²)‖ = 1 by simp [e], mul_one] at h'
    exact ⟨abs_le.1 h', h⟩
  have le_of : ∀ {y c' : ℝ}, |y - c'| < ε' → |y| ≤ |c'| + ε' := fun {y c'} h ↦ by
    have := abs_sub_abs_le_abs_sub y c'
    linarith
  have sm' : ∀ {φ : Z × ℝ → ℝ} {U' : Set (Z × ℝ)},
      IsOpen U' → ContDiffOn ℝ ∞ φ U' → ∀ x, (z, x) ∈ U' → ContDiffAt ℝ 2 (fun y ↦ φ (z, y)) x :=
    fun hU' h x hx ↦ (smooth_right hU' h hx).of_le two_le
  refine ⟨fun x ↦ k (z, x), fun x ↦ k' (z, x) / k (z, x), ?_, fun x hx ↦ ?_⟩
  · refine
      { smooth_g := fun q hq ↦ (smooth_right hU sf (mU q hq)).of_le two_le
        smooth_V := fun q hq ↦ (smooth_right hU sv (mU q hq)).of_le two_le
        exact := fun q hq ↦ hE z q (mU q hq)
        grad_g := fun q hq ↦ ?_
        grad_V := fun q hq ↦ ?_
        hess_lip := fun q hq q' hq' ↦ ?_
        hess_side := fun x hx u v ↦ ?_
        smooth_κ := fun x hx ↦ sm' oU sk x (mU _ (mx x hx).2 |> fun h ↦ by rw [hj]; exact h)
        smooth_m := fun x hx ↦ sm' oU₁ sm x (b1 x (mx x hx).1).1
        bd_κ := fun x hx ↦ ?_
        bd_m := fun x hx ↦ ?_
        κ_ge := fun x hx ↦ ?_ }
    · rw [pd_eq (diff hU sf (mU q hq))]
      exact (t1 q (hℓ hq)).2.le
    · rw [pd_eq (diff hU sv (mU q hq))]
      exact (t2 q (hℓ hq)).2.le
    · have hd : ∀ y ∈ closedBall (0 : ℝ²) r, (z, y) ∈ U := fun y hy ↦ (t1 y hy).1
      refine (convex_closedBall (0 : ℝ²) r).norm_image_sub_le_of_norm_fderiv_le (𝕜 := ℝ) (f :=
          fderiv ℝ (fderiv ℝ fun y ↦ f (z, y))) (C := M)
          (fun y hy ↦ ?_) (fun y hy ↦ ?_) (hℓ hq') (hℓ hq)
      · have h := smooth_right hU p2 (hd y hy)
        have h' : fderiv ℝ (fderiv ℝ fun y ↦ f (z, y)) =ᶠ[𝓝 y] fun y ↦ pd (pd f) (z, y) :=
          (ev hU (hd y hy)).mono fun _ h ↦ pd_two hU sf h
        exact (h.differentiableAt (by simp)).congr_of_eventuallyEq h'
      · rw [pd_three hU sf (hd y hy)]
        exact (t3 y hy).2.le
    · have hU' := mU _ (mx x hx).2
      have h0 := (b1 x (mx x hx).1).1
      rw [hU₁] at h0
      have h0' : k (z, x) ≠ 0 := h0.2
      have h := exact_rank ((smooth_right hU sf hU').of_le three_le)
          ((smooth_right hU sv hU').of_le three_le) ((ev hU hU').mono fun y hy ↦ hE z y hy)
          (by rw [pd_two hU sf hU']; rw [hk] at h0'; exact h0') u v
      rw [ax_eq, h, pd_two hU sf hU', hk, hk']
    · obtain ⟨-, e1, e2, e3⟩ := b1 x (mx x hx).1
      exact ⟨(le_of e1).trans (by linarith), e2.le.trans a4, e3.le.trans a4⟩
    · obtain ⟨-, e1, e2, e3⟩ := b2 x (mx x hx).1
      rw [sub_zero] at e1
      exact ⟨e1.le.trans a4, e2.le.trans a4, e3.le.trans a4⟩
    · obtain ⟨-, e1, -, -⟩ := b1 x (mx x hx).1
      have h5 := abs_sub_abs_le_abs_sub c (k (z, x))
      rw [abs_sub_comm] at h5
      have h6 : 1 / M ≤ |k (z, x)| := by linarith
      rwa [div_le_iff₀' (by linarith)] at h6
  · obtain ⟨-, e1, -⟩ := b1 x (mx x hx).1
    obtain ⟨-, e2, -⟩ := b2 x (mx x hx).1
    rw [sub_zero] at e2
    exact ⟨e1.le.trans a1, e2.le.trans a1⟩

end Stab

end Confinement
