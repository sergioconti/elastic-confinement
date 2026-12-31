/-
Copyright (c) 2026 Sergio Conti, Francesco Maggi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sergio Conti, Francesco Maggi
-/
import Confinement.Filling.Germ

/-!
# Second-order expansions at each point

A function which has at each point `x` a second-order expansion
`|G z - G x - P (z - x)| ≤ A |z - x|²`, for `z` in a neighborhood of `x` which depends on `x`, has a
Lipschitz gradient, with a constant which depends only on `A`. A discrete set of points can be
excepted. We use this at the interfaces between the pieces of a tooth, where the corners are
excepted.
-/

open Set MeasureTheory Filter Topology Metric
open scoped NNReal

namespace Confinement

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)

/-- A function on an interval which lies locally above a line at each point lies above the line at
the left end. -/
lemma line_of_local {g : ℝ → ℝ} (hc : ContinuousOn g (Icc 0 1)) {m₀ : ℝ}
    (h0 : ∀ᶠ s in 𝓝 (0 : ℝ), s ∈ Icc (0 : ℝ) 1 → g 0 + m₀ * s ≤ g s) (h : ∀ t ∈ Ioo (0 : ℝ) 1,
    ∃ m, ∀ᶠ s in 𝓝 t, s ∈ Icc (0 : ℝ) 1 → g t + m * (s - t) ≤ g s) : g 0 + m₀ ≤ g 1 := by
  by_contra hlt
  push Not at hlt
  obtain ⟨k, hk⟩ : ∃ k : ℝ → ℝ, k = fun s ↦ g s - g 0 - s * (g 1 - g 0) := ⟨_, rfl⟩
  have k0 : k 0 = 0 := by rw [hk]; ring
  have k1 : k 1 = 0 := by rw [hk]; ring
  have kc : ContinuousOn k (Icc 0 1) := by
    rw [hk]
    exact (hc.sub continuousOn_const).sub (continuousOn_id.mul continuousOn_const)
  -- the function is positive somewhere
  obtain ⟨s₀, hs₀, hpos⟩ : ∃ s ∈ Icc (0 : ℝ) 1, 0 < k s := by
    have h1 : ∀ᶠ s in 𝓝[>] (0 : ℝ), (s ∈ Icc (0 : ℝ) 1 → g 0 + m₀ * s ≤ g s) ∧ s ∈ Ioo (0 : ℝ) 1 :=
      (h0.filter_mono nhdsWithin_le_nhds).and (Ioo_mem_nhdsGT one_pos)
    obtain ⟨s, hs, hs'⟩ := h1.exists
    refine ⟨s, Ioo_subset_Icc_self hs', ?_⟩
    have h2 := hs (Ioo_subset_Icc_self hs')
    have h3 : 0 < s * (g 0 + m₀ - g 1) := mul_pos hs'.1 (by linarith)
    rw [hk]
    change 0 < g s - g 0 - s * (g 1 - g 0)
    linarith
  obtain ⟨c, hcI, hmax⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.2 zero_le_one) kc
  have hM : 0 < k c := hpos.trans_le (hmax hs₀)
  -- the first point of maximum
  have hcl : IsCompact {s ∈ Icc (0 : ℝ) 1 | k s = k c} := by
    have := kc.preimage_isClosed_of_isClosed isClosed_Icc (isClosed_singleton (x := k c))
    exact isCompact_Icc.of_isClosed_subset this fun s hs ↦ hs.1
  obtain ⟨t, ⟨⟨htI, htk⟩, hleast⟩⟩ := hcl.exists_isLeast ⟨c, hcI, rfl⟩
  have ht0 : 0 < t := lt_of_le_of_ne htI.1 fun h ↦ by rw [← h, k0] at htk; linarith
  have ht1 : t < 1 := lt_of_le_of_ne htI.2 fun h ↦ by rw [h, k1] at htk; linarith
  obtain ⟨m, hm⟩ := h t ⟨ht0, ht1⟩
  obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff.1 hm
  obtain ⟨ρ, hρ⟩ : ∃ ρ, ρ = min (r / 2) (min t (1 - t)) := ⟨_, rfl⟩
  have hρ0 : 0 < ρ := by rw [hρ]; exact lt_min (by linarith) (lt_min ht0 (by linarith))
  have hρ1 : ρ ≤ r / 2 := by rw [hρ]; exact min_le_left _ _
  have hρ2 : ρ ≤ t := by rw [hρ]; exact (min_le_right _ _).trans (min_le_left _ _)
  have hρ3 : ρ ≤ 1 - t := by rw [hρ]; exact (min_le_right _ _).trans (min_le_right _ _)
  have a1 := hball (y := t - ρ)
      (by rw [Real.dist_eq, show t - ρ - t = -ρ by ring, abs_neg, abs_of_pos hρ0]; linarith)
      ⟨by linarith, by linarith⟩
  have a2 :=
    hball (y := t + ρ) (by rw [Real.dist_eq, show t + ρ - t = ρ by ring, abs_of_pos hρ0]; linarith)
      ⟨by linarith, by linarith⟩
  have b1 : k (t - ρ) ≤ k c := hmax ⟨by linarith, by linarith⟩
  have b2 : k (t + ρ) ≤ k c := hmax ⟨by linarith, by linarith⟩
  have b3 : k (t - ρ) = k c := by
    refine le_antisymm b1 ?_
    rw [← htk] at b2 ⊢
    rw [hk] at b2 ⊢
    dsimp only at b2 ⊢
    linarith
  have := hleast ⟨⟨by linarith, by linarith⟩, b3⟩
  linarith

/-- The expansion on a segment. -/
lemma expand_segment {G : ℝ² → ℝ} {A : ℝ} {x z : ℝ²} (hc : ContinuousOn G (segment ℝ x z))
    {P : ℝ² →L[ℝ] ℝ} (hP : ∀ᶠ y in 𝓝 x, |G y - G x - P (y - x)| ≤ A * ‖y - x‖ ^ 2) (h :
    ∀ w ∈ segment ℝ x z, ∃ Q : ℝ² →L[ℝ] ℝ, ∀ᶠ y in 𝓝 w, |G y - G w - Q (y - w)| ≤ A * ‖y - w‖ ^ 2) :
    |G z - G x - P (z - x)| ≤ A * ‖z - x‖ ^ 2 := by
  obtain ⟨γ, hγ⟩ : ∃ γ : ℝ → ℝ², γ = fun t ↦ x + t • (z - x) := ⟨_, rfl⟩
  have γc : Continuous γ := by rw [hγ]; fun_prop
  have γ0 : γ 0 = x := by rw [hγ]; simp
  have γ1 : γ 1 = z := by rw [hγ]; simp
  have γm : ∀ t ∈ Icc (0 : ℝ) 1, γ t ∈ segment ℝ x z := fun t ht ↦ by
    rw [segment_eq_image']
    exact ⟨t, ht, by rw [hγ]⟩
  have γs : ∀ s t, γ s - γ t = (s - t) • (z - x) := fun s t ↦ by rw [hγ]; module
  -- both signs together
  have key : ∀ σ : ℝ, σ ^ 2 = 1 → σ * (G z - G x - P (z - x)) ≤ A * ‖z - x‖ ^ 2 := fun σ hσ ↦ by
    have hσ1 : |σ| = 1 := by rwa [← sq_eq_sq₀ (abs_nonneg _) zero_le_one, sq_abs, one_pow]
    obtain ⟨g, hg⟩ : ∃ g : ℝ → ℝ, g = fun t ↦ A * ‖z - x‖ ^ 2 * t ^ 2 - σ * G (γ t) := ⟨_, rfl⟩
    have hgc : ContinuousOn g (Icc 0 1) := by
      rw [hg]
      exact (by fun_prop : Continuous fun t : ℝ ↦ A * ‖z - x‖ ^ 2 * t ^ 2).continuousOn.sub
        (continuousOn_const.mul (hc.comp γc.continuousOn γm))
    have loc : ∀ t, ∀ Q : ℝ² →L[ℝ] ℝ,
        (∀ᶠ y in 𝓝 (γ t), |G y - G (γ t) - Q (y - γ t)| ≤ A * ‖y - γ t‖ ^ 2) → ∀ᶠ s in 𝓝 t,
        g t + (2 * (A * ‖z - x‖ ^ 2) * t - σ * Q (z - x)) * (s - t) ≤ g s := fun t Q hQ ↦ by
      filter_upwards [γc.continuousAt.eventually hQ] with s hs
      rw [γs, map_smul, smul_eq_mul, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs] at hs
      have h1 :
          σ * (G (γ s) - G (γ t) - (s - t) * Q (z - x)) ≤ A * ((s - t) ^ 2 * ‖z - x‖ ^ 2) := by
        refine (le_abs_self _).trans ?_
        rwa [abs_mul, hσ1, one_mul]
      rw [hg]
      dsimp only
      linarith
    have := line_of_local hgc (m₀ := 2 * (A * ‖z - x‖ ^ 2) * 0 - σ * P (z - x)) (by
        filter_upwards [loc 0 P (by rwa [γ0])] with s hs _
        rwa [sub_zero] at hs) fun t ht ↦ by
      obtain ⟨Q, hQ⟩ := h (γ t) (γm t (Ioo_subset_Icc_self ht))
      exact ⟨_, (loc t Q hQ).mono fun s hs _ ↦ hs⟩
    rw [hg] at this
    dsimp only at this
    rw [γ0, γ1] at this
    linarith
  have h1 := key 1 (by norm_num)
  have h2 := key (-1) (by norm_num)
  exact abs_le.2 ⟨by linarith, by linarith⟩

/-- Expansions in a ball with the same radius give a Lipschitz gradient. -/
lemma grad_near {G : ℝ² → ℝ} {A ρ : ℝ} (hA : 0 ≤ A) {q x y : ℝ²}
    {P Q : ℝ² →L[ℝ] ℝ} (hx : ‖x - q‖ < ρ / 3) (hy : ‖y - q‖ < ρ / 3)
    (hP : ∀ z ∈ ball q ρ, |G z - G x - P (z - x)| ≤ A * ‖z - x‖ ^ 2)
    (hQ : ∀ z ∈ ball q ρ, |G z - G y - Q (z - y)| ≤ A * ‖z - y‖ ^ 2) :
    ‖P - Q‖ ≤ 6 * A * ‖x - y‖ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun d ↦ ?_
  rcases eq_or_ne d 0 with rfl | hd
  · simp
  have hd' : 0 < ‖d‖ := norm_pos_iff.2 hd
  rcases eq_or_ne x y with hxy | hxy
  · subst hxy
    -- the same point: the expansion determines the gradient
    have h1 : HasFDerivAt G P x := by
      have : HasFDerivAt (fun z ↦ G z - G x - P (z - x)) (0 : ℝ² →L[ℝ] ℝ) x := by
        refine Asymptotics.IsBigO.hasFDerivAt (n := 2) (Asymptotics.IsBigO.of_bound A ?_) one_lt_two
        filter_upwards [isOpen_ball.mem_nhds (by
            rw [mem_ball, dist_eq_norm]; linarith [norm_nonneg (x - q)] : x ∈ ball q ρ)] with z hz
        rw [norm_pow, norm_norm]
        exact hP z hz
      exact ((this.add ((P.hasFDerivAt (x := x)).sub_const (P x))).add_const (G x)).congr_fderiv
          (by simp) |>.congr_of_eventuallyEq (.of_forall fun z ↦ by simp)
    have h2 : HasFDerivAt G Q x := by
      have : HasFDerivAt (fun z ↦ G z - G x - Q (z - x)) (0 : ℝ² →L[ℝ] ℝ) x := by
        refine Asymptotics.IsBigO.hasFDerivAt (n := 2) (Asymptotics.IsBigO.of_bound A ?_) one_lt_two
        filter_upwards [isOpen_ball.mem_nhds (by
            rw [mem_ball, dist_eq_norm]; linarith [norm_nonneg (x - q)] : x ∈ ball q ρ)] with z hz
        rw [norm_pow, norm_norm]
        exact hQ z hz
      exact ((this.add ((Q.hasFDerivAt (x := x)).sub_const (Q x))).add_const (G x)).congr_fderiv
          (by simp) |>.congr_of_eventuallyEq (.of_forall fun z ↦ by simp)
    rw [h1.unique h2]
    simp
  obtain ⟨r, hr⟩ : ∃ r, r = ‖x - y‖ := ⟨_, rfl⟩
  have hr0 : 0 < r := by rw [hr]; exact norm_pos_iff.2 (sub_ne_zero.2 hxy)
  have hr1 : r < 2 * (ρ / 3) := by
    have := norm_sub_le (x - q) (y - q)
    rw [sub_sub_sub_cancel_right, ← hr] at this
    linarith
  obtain ⟨v, hv⟩ : ∃ v : ℝ², v = (r / ‖d‖) • d := ⟨_, rfl⟩
  have hvn : ‖v‖ = r := by
    rw [hv, norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity)]; field_simp
  have hz : y + v ∈ ball q ρ := by
    rw [mem_ball, dist_eq_norm, show y + v - q = (y - q) + v by abel]
    linarith [norm_add_le (y - q) v]
  have hyb : y ∈ ball q ρ := by
    rw [mem_ball, dist_eq_norm]
    linarith [norm_nonneg (y - q)]
  have a1 := hP _ hz
  have a2 := hQ _ hz
  have a3 := hP y hyb
  have n1 : ‖y + v - x‖ ≤ 2 * r := by
    rw [show y + v - x = v - (x - y) by abel]
    linarith [norm_sub_le v (x - y)]
  rw [show y + v - y = v by abel, hvn] at a2
  rw [norm_sub_rev, ← hr] at a3
  have a4 : A * ‖y + v - x‖ ^ 2 ≤ A * (2 * r) ^ 2 := by gcongr
  have e : (P - Q) v =
      (G (y + v) - G y - Q v) - (G (y + v) - G x - P (y + v - x)) + (G y - G x - P (y - x)) := by
    rw [sub_apply, show y + v - x = (y - x) + v by abel, map_add]
    ring
  have a5 : |(P - Q) v| ≤ 6 * A * r ^ 2 := by
    rw [e]
    have b1 := abs_le.1 a1
    have b2 := abs_le.1 a2
    have b3 := abs_le.1 a3
    rw [abs_le]
    constructor <;> linarith
  rw [hv, map_smul, smul_eq_mul, abs_mul, abs_of_pos (by positivity)] at a5
  rw [Real.norm_eq_abs, ← hr]
  have : |(P - Q) d| = r / ‖d‖ * |(P - Q) d| * (‖d‖ / r) := by field_simp
  rw [this]
  calc _ ≤ 6 * A * r ^ 2 * (‖d‖ / r) := by gcongr
    _ = _ := by field_simp

lemma jet_of_ball {G : ℝ² → ℝ} {A ρ : ℝ} (hA : 0 ≤ A) (hρ : 0 < ρ) {q : ℝ²} (h :
    ∀ x ∈ ball q ρ, ∃ P : ℝ² →L[ℝ] ℝ, ∀ z ∈ ball q ρ, |G z - G x - P (z - x)| ≤ A * ‖z - x‖ ^ 2) :
    (∀ᶠ z in 𝓝 q, DifferentiableAt ℝ G z) ∧ Lp (6 * A) (fderiv ℝ G) q := by
  choose! P hP using h
  have hd : ∀ x ∈ ball q ρ, HasFDerivAt G (P x) x := fun x hx ↦ by
    have : HasFDerivAt (fun z ↦ G z - G x - P x (z - x)) (0 : ℝ² →L[ℝ] ℝ) x := by
      refine Asymptotics.IsBigO.hasFDerivAt (n := 2) (Asymptotics.IsBigO.of_bound A ?_) one_lt_two
      filter_upwards [isOpen_ball.mem_nhds hx] with z hz
      rw [norm_pow, norm_norm]
      exact hP x hx z hz
    exact ((this.add (((P x).hasFDerivAt (x := x)).sub_const (P x x))).add_const (G x)).congr_fderiv
        (by simp) |>.congr_of_eventuallyEq (.of_forall fun z ↦ by simp)
  have hq : q ∈ ball q ρ := mem_ball_self hρ
  refine ⟨mem_of_superset (isOpen_ball.mem_nhds hq) fun z hz ↦ (hd z hz).differentiableAt, ?_⟩
  · filter_upwards [ball_mem_nhds q (by positivity : 0 < ρ / 3)] with z hz
    have hz' : z ∈ ball q ρ := ball_subset_ball (by linarith) hz
    rw [(hd z hz').fderiv, (hd q hq).fderiv]
    exact grad_near hA (by rwa [← dist_eq_norm]) (by rw [sub_self, norm_zero]; positivity)
      (hP z hz') (hP q hq)

/-- **Second-order expansions with a uniform constant** give a Lipschitz gradient. The point `q`
itself can be excepted. -/
theorem jet_of_expand {G : ℝ² → ℝ} {A : ℝ} (hA : 0 ≤ A)
    {q : ℝ²} (hc : ∀ᶠ z in 𝓝 q, ContinuousAt G z) (h :
    ∀ᶠ x in 𝓝 q, x ≠ q → ∃ P : ℝ² →L[ℝ] ℝ, ∀ᶠ z in 𝓝 x, |G z - G x - P (z - x)| ≤ A * ‖z - x‖ ^ 2) :
    (∀ᶠ z in 𝓝 q, DifferentiableAt ℝ G z) ∧ Lp (6 * A) (fderiv ℝ G) q := by
  obtain ⟨ρ, hρ, hball⟩ := Metric.eventually_nhds_iff_ball.1 (hc.and h)
  have hcv := convex_ball q ρ
  have hqb : q ∈ ball q ρ := mem_ball_self hρ
  have hcont : ContinuousOn G (ball q ρ) := fun z hz ↦ (hball z hz).1.continuousWithinAt
  -- the points different from `q`
  have h1 : ∀ x ∈ ball q ρ, x ≠ q → ∃ P : ℝ² →L[ℝ] ℝ,
      ∀ z ∈ ball q ρ, |G z - G x - P (z - x)| ≤ A * ‖z - x‖ ^ 2 := fun x hx hxq ↦ by
    obtain ⟨P, hP⟩ := (hball x hx).2 hxq
    refine ⟨P, fun z hz ↦ ?_⟩
    have main : ∀ z ∈ ball q ρ, q ∉ segment ℝ x z → |G z - G x - P (z - x)| ≤ A * ‖z - x‖ ^ 2 :=
      fun z hz hn ↦ expand_segment (hcont.mono (hcv.segment_subset hx hz))
        hP fun w hw ↦ (hball w (hcv.segment_subset hx hz hw)).2 fun e ↦ hn (e ▸ hw)
    by_cases hn : q ∈ segment ℝ x z
    · -- approximation by points on the side
      obtain ⟨s, -, hs⟩ : ∃ s ∈ Icc (0 : ℝ) 1, x + s • (z - x) = q := by
        rwa [segment_eq_image'] at hn
      obtain ⟨w, hw⟩ : ∃ w : ℝ², w = !₂[-(z - x) 1, (z - x) 0] := ⟨_, rfl⟩
      have w0 : w 0 = -(z - x) 1 := by rw [hw]; rfl
      have w1 : w 1 = (z - x) 0 := by rw [hw]; rfl
      have hne : ∀ t : ℝ, 0 < t → q ∉ segment ℝ x (z + t • w) := fun t ht hm ↦ by
        obtain ⟨s', -, hs'⟩ : ∃ s ∈ Icc (0 : ℝ) 1, x + s • (z + t • w - x) = q := by
          rwa [segment_eq_image'] at hm
        obtain ⟨u, hu⟩ : ∃ u, u = z - x := ⟨_, rfl⟩
        rw [← hu] at w0 w1 hs
        have e : s' • (u + t • w) = s • u := by
          have : x + s' • (z + t • w - x) = x + s • u := hs'.trans hs.symm
          rw [show z + t • w - x = u + t • w by rw [hu]; abel] at this
          exact add_left_cancel this
        have e0 := congrArg (fun v : ℝ² ↦ v 0) e
        have e1 := congrArg (fun v : ℝ² ↦ v 1) e
        simp only [PiLp.smul_apply, PiLp.add_apply, smul_eq_mul, w0, w1] at e0 e1
        have hu0 : u 0 ^ 2 + u 1 ^ 2 ≠ 0 := fun h0 ↦ by
          have : ‖u‖ ^ 2 = 0 := by rw [normSq]; exact h0
          have : u = 0 := norm_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 this)
          rw [this, smul_zero, add_zero] at hs
          exact hxq hs
        have hs0 : s' * t * (u 0 ^ 2 + u 1 ^ 2) = 0 := by linear_combination u 0 * e1 - u 1 * e0
        have hs1 : s' = 0 := by
          rcases mul_eq_zero.1 hs0 with h | h
          · exact (mul_eq_zero.1 h).resolve_right ht.ne'
          · exact absurd h hu0
        rw [hs1, zero_smul, add_zero] at hs'
        exact hxq hs'
      have hγ : Tendsto (fun t : ℝ ↦ z + t • w) (𝓝[>] 0) (𝓝 z) := by
        have : Continuous fun t : ℝ ↦ z + t • w := by fun_prop
        have := this.tendsto 0
        rw [zero_smul, add_zero] at this
        exact this.mono_left nhdsWithin_le_nhds
      have hG := ((hball z hz).1.tendsto.comp hγ)
      have t1 : Tendsto (fun t : ℝ ↦ |G (z + t • w) - G x - P (z + t • w - x)|)
          (𝓝[>] 0) (𝓝 |G z - G x - P (z - x)|) :=
        ((hG.sub_const _).sub ((P.continuous.tendsto _).comp (hγ.sub_const x))).abs
      have t2 : Tendsto (fun t : ℝ ↦ A * ‖z + t • w - x‖ ^ 2) (𝓝[>] 0) (𝓝 (A * ‖z - x‖ ^ 2)) :=
        (((hγ.sub_const x).norm).pow 2).const_mul A
      refine le_of_tendsto_of_tendsto t1 t2 ?_
      filter_upwards [self_mem_nhdsWithin, hγ.eventually (isOpen_ball.mem_nhds hz)] with t ht htb
        using main _ htb (hne t ht)
    · exact main z hz hn
  refine jet_of_ball hA hρ fun x hx ↦ ?_
  by_cases hxq : x = q
  swap
  · exact h1 x hx hxq
  subst hxq
  choose! P hP using h1
  -- a sequence of points
  obtain ⟨p, hp⟩ : ∃ p : ℕ → ℝ²,
      p = fun n : ℕ ↦ x + (ρ / 4 * (1 / ((n : ℝ) + 1))) • (EuclideanSpace.single 0 1 : ℝ²) :=
    ⟨fun n : ℕ ↦ x + (ρ / 4 * (1 / ((n : ℝ) + 1))) • (EuclideanSpace.single 0 1 : ℝ²), rfl⟩
  have hpn : ∀ n, ‖p n - x‖ = ρ / 4 * (1 / ((n : ℝ) + 1)) := fun n ↦ by
    rw [hp]
    change ‖x + _ - x‖ = _
    rw [add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity)]
    simp
  have hn1 : ∀ n : ℕ, 1 / ((n : ℝ) + 1) ≤ 1 := fun n ↦ by
    rw [div_le_one (by positivity)]
    have : (0 : ℝ) ≤ n := n.cast_nonneg
    linarith
  have hp3 : ∀ n, ‖p n - x‖ < ρ / 3 := fun n ↦ by
    rw [hpn]
    have := mul_le_mul_of_nonneg_left (hn1 n) (by positivity : 0 ≤ ρ / 4)
    linarith
  have hpb : ∀ n, p n ∈ ball x ρ := fun n ↦ by rw [mem_ball, dist_eq_norm]; linarith [hp3 n]
  have hpne : ∀ n, p n ≠ x := fun n h0 ↦ by
    have := hpn n
    rw [h0, sub_self, norm_zero] at this
    have h2 : 0 < ρ / 4 * (1 / ((n : ℝ) + 1)) := by positivity
    linarith
  have hpt : Tendsto p atTop (𝓝 x) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    simp only [hpn]
    have := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul (ρ / 4)
    rwa [mul_zero] at this
  have hcs : CauchySeq fun n ↦ P (p n) := by
    refine Metric.cauchySeq_iff.2 fun ε hε ↦ ?_
    obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.1 hpt.cauchySeq (ε / (6 * A + 1)) (by positivity)
    refine ⟨N, fun m hm n hn ↦ ?_⟩
    have h2 := hN m hm n hn
    rw [lt_div_iff₀ (by positivity)] at h2
    have h3 := grad_near hA (hp3 m) (hp3 n) (hP _ (hpb m) (hpne m)) (hP _ (hpb n) (hpne n))
    rw [← dist_eq_norm, ← dist_eq_norm] at h3
    have := dist_nonneg (x := p m) (y := p n)
    linarith
  obtain ⟨Q, hQ⟩ := cauchySeq_tendsto_of_complete hcs
  refine ⟨Q, fun z hz ↦ ?_⟩
  have hG : Tendsto (fun n ↦ G (p n)) atTop (𝓝 (G x)) := (hball x hqb).1.tendsto.comp hpt
  have t0 : Tendsto (fun n ↦ P (p n) (z - p n)) atTop (𝓝 (Q (z - x))) := by
    have h1 : Continuous fun a : (ℝ² →L[ℝ] ℝ) × ℝ² ↦ a.1 a.2 :=
      isBoundedBilinearMap_apply.continuous
    exact (h1.tendsto (Q, z - x)).comp (hQ.prodMk_nhds (tendsto_const_nhds.sub hpt))
  have t1 : Tendsto (fun n ↦ |G z - G (p n) - P (p n) (z - p n)|) atTop
      (𝓝 |G z - G x - Q (z - x)|) := ((tendsto_const_nhds.sub hG).sub t0).abs
  have t2 : Tendsto (fun n ↦ A * ‖z - p n‖ ^ 2) atTop (𝓝 (A * ‖z - x‖ ^ 2)) :=
    (((tendsto_const_nhds.sub hpt).norm).pow 2).const_mul A
  exact le_of_tendsto_of_tendsto' t1 t2 fun n ↦ hP _ (hpb n) (hpne n) z hz

/-- A Lipschitz gradient gives the expansion. -/
lemma expand_of_jet {G : ℝ² → ℝ} {A : ℝ} {q : ℝ²}
    (h1 : ∀ᶠ z in 𝓝 q, DifferentiableAt ℝ G z) (h2 : Lp A (fderiv ℝ G) q) :
    ∀ᶠ z in 𝓝 q, |G z - G q - fderiv ℝ G q (z - q)| ≤ A * ‖z - q‖ ^ 2 := by
  obtain ⟨ρ, hρ, hball⟩ := Metric.eventually_nhds_iff_ball.1 (h1.and h2)
  filter_upwards [ball_mem_nhds q hρ] with z hz
  have hs : ∀ y ∈ segment ℝ q z, y ∈ ball q ρ ∧ ‖y - q‖ ≤ ‖z - q‖ := fun y hy ↦
    ⟨(convex_ball q ρ).segment_subset (mem_ball_self hρ) hz hy, by
      have := (convex_closedBall q ‖z - q‖).segment_subset (mem_closedBall_self (norm_nonneg _))
          (by rw [mem_closedBall, dist_eq_norm]) hy
      rwa [mem_closedBall, dist_eq_norm] at this⟩
  have hA : 0 ≤ A * ‖z - q‖ := (norm_nonneg _).trans (hball z hz).2
  have := (convex_segment q z).norm_image_sub_le_of_norm_hasFDerivWithin_le' (f := G)
      (f' := fderiv ℝ G) (φ := fderiv ℝ G q) (C := A * ‖z - q‖)
      (fun y hy ↦ (hball y (hs y hy).1).1.hasFDerivAt.hasFDerivWithinAt) (fun y hy ↦ ?_)
      (left_mem_segment ℝ q z) (right_mem_segment ℝ q z)
  · rw [Real.norm_eq_abs] at this
    exact this.trans (le_of_eq (by ring))
  · refine (hball y (hs y hy).1).2.trans ?_
    rcases (norm_nonneg (z - q)).eq_or_lt with h0 | h0
    · rw [le_antisymm ((hs y hy).2.trans h0.ge) (norm_nonneg _), ← h0]
    · have : 0 ≤ A := nonneg_of_mul_nonneg_left hA h0
      have := (hs y hy).2
      gcongr

end Confinement
