/-
Copyright (c) 2026 Sergio Conti, Francesco Maggi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sergio Conti, Francesco Maggi
-/
import Confinement.Filling.Angle
import Confinement.Filling.Corner
import Confinement.Filling.Vertex

/-!
# The models at the vertices

[CM], proof of Lemma 5.1. The models have the form `G = r² g(φ)`, `V = r³ (m₁ e_r + m₂ e_φ)`. Here
we collect the properties which are used in the construction. The sector is `0 < φ < γ`; on its
first side `G = r²`, on the second one `G = ς r²`, with `ς = 1` except for a knot where the
curvature changes sign.
-/

open Set Metric Filter Topology
open scoped NNReal

namespace Confinement

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)

/-- The properties of a model. -/
structure Polar (S c₀ ω γ ς : ℝ) (g m₁ m₂ : ℝ → ℝ) : Prop where
  smooth : ContDiff ℝ 2 g
  d₁ : Differentiable ℝ m₁
  d₂ : Differentiable ℝ m₂
  bg : ∀ φ ∈ Ioo 0 Real.pi, |g φ| ≤ S ∧ |deriv g φ| ≤ S ∧ |deriv (deriv g) φ| ≤ S
  bm : ∀ φ ∈ Ioo 0 Real.pi, |m₁ φ| ≤ S ∧ |m₂ φ| ≤ S ∧ |deriv m₁ φ| ≤ S ∧ |deriv m₂ φ| ≤ S
  near₁ : ∀ φ, 0 < φ → φ ≤ ω → |g φ - 1| ≤ S * Real.sin φ ^ 4 ∧
    m₁ φ = 4 / 3 * (1 + Real.sin φ ^ 2) ∧ m₂ φ = -(4 / 3 * (Real.sin φ * Real.cos φ))
  near₂ : ∀ φ, 0 < φ → φ ≤ ω → |g (γ - φ) - ς| ≤ S * Real.sin φ ^ 4 ∧
    m₁ (γ - φ) = 4 / 3 * (1 + Real.sin φ ^ 2) ∧ m₂ (γ - φ) = 4 / 3 * (Real.sin φ * Real.cos φ)
  df₁ : ∀ q : ℝ², 0 < q 1 → ang q ≤ ω → ∀ d, c₀ * q 1 ^ 2 * ‖d‖ ^ 2 ≤
    qs (pG g) (comps (pV m₁ m₂)) q d ∧ qs (pG g) (comps (pV m₁ m₂)) q d ≤ S * q 1 ^ 2 * ‖d‖ ^ 2
  df₂ : ∀ q : ℝ², 0 < q 1 → ang q < γ → γ - ω ≤ ang q → ∀ d,
    c₀ * (‖q‖ * Real.sin (γ - ang q)) ^ 2 * ‖d‖ ^ 2 ≤ qs (pG g) (comps (pV m₁ m₂)) q d ∧
    qs (pG g) (comps (pV m₁ m₂)) q d ≤ S * (‖q‖ * Real.sin (γ - ang q)) ^ 2 * ‖d‖ ^ 2
  df₃ : ∀ q : ℝ², 0 < q 1 → ω ≤ ang q → ang q ≤ γ - ω → ∀ d, c₀ * ‖q‖ ^ 2 * ‖d‖ ^ 2 ≤
    qs (pG g) (comps (pV m₁ m₂)) q d ∧ qs (pG g) (comps (pV m₁ m₂)) q d ≤ S * ‖q‖ ^ 2 * ‖d‖ ^ 2

/-- The defect for the solutions of the three equations. -/
lemma qs_polar {g m₁ m₂ m₁' m₂' h : ℝ → ℝ} (hg : ContDiff ℝ 2 g)
    (d1 : ∀ φ, HasDerivAt m₁ (m₁' φ) φ) (d2 : ∀ φ, HasDerivAt m₂ (m₂' φ) φ)
    (e : ∀ φ, 3 * m₁ φ = 4 * g φ ^ 2 + h φ ∧ 2 * m₂ φ = 4 * g φ * deriv g φ - m₁' φ ∧
        m₂' φ + m₁ φ - deriv g φ ^ 2 = h φ) {q : ℝ²} (hq : 0 < q 1) (d : ℝ²) :
    qs (pG g) (comps (pV m₁ m₂)) q d = ‖q‖ ^ 2 * h (ang q) * ‖d‖ ^ 2 := by
  have h1 := qs_corner (q := q) (by positivity) (ang_deriv hq)
    ((hg.differentiable (by simp)) (ang q)).hasDerivAt (d1 _) (d2 _) (e _).1 (e _).2.1 (e _).2.2 d
  rw [normSq q, ← h1]
  rfl

/-- The model at a corner. -/
theorem exists_polar_corner {γ₀ : ℝ} (hγ₀ : 0 < γ₀) (hγ₁ : γ₀ ≤ 1) :
    ∃ S c₀ : ℝ, 1 ≤ S ∧ 0 < c₀ ∧ c₀ ≤ 1 ∧ ∀ γ, γ₀ ≤ γ → γ ≤ Real.pi - γ₀ →
      ∃ g m₁ m₂ : ℝ → ℝ, Polar S c₀ (γ₀ / 4) γ 1 g m₁ m₂ := by
  obtain ⟨S, c₀, hS, hc₀, H⟩ := exists_corner hγ₀
  refine ⟨max S 4, min c₀ 1, le_max_of_le_left hS, by positivity, min_le_right _ _,
    fun γ h1 h2 ↦ ?_⟩
  obtain ⟨g, m₁, m₂, m₁', m₂', h, hg, d1, d2, he, hb, n1, n2, hp⟩ := H γ h1 h2
  have hq := fun (q : ℝ²) (hq : 0 < q 1) d ↦ qs_polar hg d1 d2 he (q := q) hq d
  have b0 := le_max_left S 4
  have b1 := le_max_right S 4
  have b2 := min_le_left c₀ 1
  have b3 := min_le_right c₀ 1
  refine ⟨g, m₁, m₂, hg, fun φ ↦ (d1 φ).differentiableAt, fun φ ↦ (d2 φ).differentiableAt,
    fun φ _ ↦ ?_, fun φ _ ↦ ?_, fun φ h3 h4 ↦ ?_, fun φ h3 h4 ↦ ?_, fun q h3 h4 d ↦ ?_,
    fun q h3 h4 h5 d ↦ ?_, fun q h3 h4 h5 d ↦ ?_⟩
  · obtain ⟨c1, c2, c3, -⟩ := hb φ
    exact ⟨c1.trans b0, c2.trans b0, c3.trans b0⟩
  · obtain ⟨-, -, -, c1, c2, c3, c4, -⟩ := hb φ
    rw [(d1 φ).deriv, (d2 φ).deriv]
    exact ⟨c1.trans b0, c2.trans b0, c3.trans b0, c4.trans b0⟩
  · obtain ⟨c1, c2, c3⟩ := n1 φ h4
    refine ⟨by rw [c1, sub_self, abs_zero]; positivity, ?_, c3⟩
    have := (he φ).1
    rw [c1, c2] at this
    linarith
  · obtain ⟨c1, c2, c3⟩ := n2 (γ - φ) (by linarith)
    rw [sub_sub_cancel] at c2 c3
    refine ⟨by rw [c1, sub_self, abs_zero]; positivity, ?_, c3⟩
    have := (he (γ - φ)).1
    rw [c1, c2] at this
    linarith
  · have h6 := (ang_spec h3).2.2.2
    rw [hq q h3 d, (n1 _ h4).2.1]
    have e1 : ‖q‖ ^ 2 * (4 * Real.sin (ang q) ^ 2) * ‖d‖ ^ 2 = 4 * q 1 ^ 2 * ‖d‖ ^ 2 := by
      rw [show q 1 ^ 2 = (‖q‖ * Real.sin (ang q)) ^ 2 by rw [← h6]]
      ring
    rw [e1]
    constructor <;> gcongr
    linarith
  · rw [hq q h3 d, (n2 _ h5).2.1]
    have e1 : ‖q‖ ^ 2 * (4 * Real.sin (γ - ang q) ^ 2) * ‖d‖ ^ 2 =
      4 * (‖q‖ * Real.sin (γ - ang q)) ^ 2 * ‖d‖ ^ 2 := by ring
    rw [e1]
    constructor <;> gcongr
    linarith
  · rw [hq q h3 d, mul_comm (‖q‖ ^ 2)]
    have h6 := hp _ h4 h5
    have h7 := (abs_le.1 (hb (ang q)).2.2.2.2.2.2.2).2
    constructor <;> gcongr <;> linarith

lemma sin_ge' {ω x : ℝ} (hω : 0 < ω) (h1 : ω ≤ x) (h2 : x ≤ Real.pi - ω) :
    ω ^ 2 / 4 ≤ Real.sin x ^ 2 := by
  have h3 := sin_ge hω.le h1 h2
  have h4 : (ω / 2) ^ 2 ≤ Real.sin x ^ 2 := by gcongr
  linarith

lemma knot_bm (φ : ℝ) : HasDerivAt (fun φ ↦ 4 / 3 * (1 + Real.sin φ ^ 2))
      (8 / 3 * (Real.sin φ * Real.cos φ)) φ ∧
    HasDerivAt (fun φ ↦ -(4 / 3 * (Real.sin φ * Real.cos φ)))
      (-(4 / 3 * (Real.cos φ ^ 2 - Real.sin φ ^ 2))) φ := by
  constructor
  · refine ((((Real.hasDerivAt_sin φ).pow 2).const_add 1).const_mul (4 / 3)).congr_deriv ?_
    simp
    ring
  · refine (((Real.hasDerivAt_sin φ).mul (Real.hasDerivAt_cos φ)).const_mul (4 / 3)).neg.congr_deriv
      ?_
    ring

lemma knot_bm' (φ : ℝ) : |4 / 3 * (1 + Real.sin φ ^ 2)| ≤ 10 ∧
    |-(4 / 3 * (Real.sin φ * Real.cos φ))| ≤ 10 ∧ |8 / 3 * (Real.sin φ * Real.cos φ)| ≤ 10 ∧
    |-(4 / 3 * (Real.cos φ ^ 2 - Real.sin φ ^ 2))| ≤ 10 := by
  have h1 := Real.sin_sq_add_cos_sq φ
  have h2 : |Real.sin φ * Real.cos φ| ≤ 1 := by
    rw [abs_mul]
    exact (mul_le_of_le_one_left (abs_nonneg _) (Real.abs_sin_le_one _)).trans
      (Real.abs_cos_le_one _)
  rw [abs_le] at h2
  have h3 := sq_nonneg (Real.sin φ)
  have h4 := sq_nonneg (Real.cos φ)
  simp only [abs_le]
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;> linarith

/-- The vector field at a knot. -/
lemma pV_knot (q : ℝ²) (hq : 0 < q 1) (j : Fin 2) :
    pV (fun φ ↦ 4 / 3 * (1 + Real.sin φ ^ 2)) (fun φ ↦ -(4 / 3 * (Real.sin φ * Real.cos φ))) q j =
      knotV 1 j q := by
  obtain ⟨hn, -, h0, h1⟩ := ang_spec hq
  have h2 := Real.sin_sq_add_cos_sq (ang q)
  simp only [pV, knotV, ← normSq]
  set r := ‖q‖
  set s := Real.sin (ang q)
  set c := Real.cos (ang q)
  split_ifs
  · rw [h0, h1]
    linear_combination (-(4 / 3) * r ^ 3 * c) * h2
  · rw [h0, h1]
    linear_combination (-(4 / 3) * r ^ 3 * s) * h2

/-- The two models at a knot have the same vector field. -/
lemma polar_knot {S c₀ ω ς : ℝ} (hS : 10 ≤ S) (hω : 0 < ω) (hω1 : ω ≤ 1) (hc₀ : 0 < c₀)
    {g : ℝ → ℝ} (hg : ContDiff ℝ 2 g)
    (bg : ∀ φ ∈ Ioo 0 Real.pi, |g φ| ≤ S ∧ |deriv g φ| ≤ S ∧ |deriv (deriv g) φ| ≤ S)
    (n₁ : ∀ φ, 0 < φ → φ ≤ ω → |g φ - 1| ≤ S * Real.sin φ ^ 4)
    (n₂ : ∀ φ, 0 < φ → φ ≤ ω → |g (Real.pi - φ) - ς| ≤ S * Real.sin φ ^ 4)
    (df : ∀ q : ℝ², 0 < q 1 → ∀ d, c₀ * q 1 ^ 2 * ‖d‖ ^ 2 ≤ qs (pG g) (knotV 1) q d ∧
      qs (pG g) (knotV 1) q d ≤ S * q 1 ^ 2 * ‖d‖ ^ 2) :
    Polar S (c₀ * (ω ^ 2 / 4)) ω Real.pi ς g (fun φ ↦ 4 / 3 * (1 + Real.sin φ ^ 2))
      (fun φ ↦ -(4 / 3 * (Real.sin φ * Real.cos φ))) := by
  have key : ∀ q : ℝ², 0 < q 1 → ∀ d, c₀ * q 1 ^ 2 * ‖d‖ ^ 2 ≤
      qs (pG g) (comps (pV (fun φ ↦ 4 / 3 * (1 + Real.sin φ ^ 2))
        (fun φ ↦ -(4 / 3 * (Real.sin φ * Real.cos φ))))) q d ∧
      qs (pG g) (comps (pV (fun φ ↦ 4 / 3 * (1 + Real.sin φ ^ 2))
        (fun φ ↦ -(4 / 3 * (Real.sin φ * Real.cos φ))))) q d ≤ S * q 1 ^ 2 * ‖d‖ ^ 2 :=
    fun q hq d ↦ by
      have hev : ∀ᶠ z : ℝ² in 𝓝 q, 0 < z 1 :=
        continuousAt_const.eventually_lt (co 1).continuous.continuousAt hq
      have h1 := df q hq d
      have h2 : ∀ j, fderiv ℝ (comps (pV (fun φ ↦ 4 / 3 * (1 + Real.sin φ ^ 2))
          (fun φ ↦ -(4 / 3 * (Real.sin φ * Real.cos φ)))) j) q = fderiv ℝ (knotV 1 j) q :=
        fun j ↦ Filter.EventuallyEq.fderiv_eq (hev.mono fun z hz ↦ pV_knot z hz j)
      rwa [qs, h2, h2, ← qs]
  have hω2 : ω ^ 2 / 4 ≤ 1 := by nlinarith
  have hcω : c₀ * (ω ^ 2 / 4) ≤ c₀ := by nlinarith
  refine ⟨hg, fun φ ↦ (knot_bm φ).1.differentiableAt, fun φ ↦ (knot_bm φ).2.differentiableAt, bg,
    fun φ _ ↦ ?_, fun φ h3 h4 ↦ ⟨n₁ φ h3 h4, rfl, rfl⟩, fun φ h3 h4 ↦ ⟨n₂ φ h3 h4, ?_, ?_⟩,
    fun q h3 _ d ↦ ?_, fun q h3 _ _ d ↦ ?_, fun q h3 h4 h5 d ↦ ?_⟩
  · rw [(knot_bm φ).1.deriv, (knot_bm φ).2.deriv]
    obtain ⟨c1, c2, c3, c4⟩ := knot_bm' φ
    exact ⟨c1.trans hS, c2.trans hS, c3.trans hS, c4.trans hS⟩
  · simp only [Real.sin_pi_sub]
  · simp only [Real.sin_pi_sub, Real.cos_pi_sub]
    ring
  · obtain ⟨h6, h7⟩ := key q h3 d
    exact ⟨h6.trans' (by gcongr), h7⟩
  · obtain ⟨h6, h7⟩ := key q h3 d
    rw [Real.sin_pi_sub, ← (ang_spec h3).2.2.2]
    exact ⟨h6.trans' (by gcongr), h7⟩
  · obtain ⟨h6, h7⟩ := key q h3 d
    obtain ⟨-, -, -, h1⟩ := ang_spec h3
    have h8 := sin_ge' hω h4 h5
    have h9 : ω ^ 2 / 4 * ‖q‖ ^ 2 ≤ q 1 ^ 2 := by
      rw [h1, mul_pow, mul_comm]
      gcongr
    have h10 : q 1 ^ 2 ≤ ‖q‖ ^ 2 := by
      rw [normSq]
      nlinarith [sq_nonneg (q 0)]
    refine ⟨h6.trans' ?_, h7.trans (by gcongr)⟩
    calc _ = c₀ * (ω ^ 2 / 4 * ‖q‖ ^ 2) * ‖d‖ ^ 2 := by ring
      _ ≤ _ := by gcongr

/-- The model at a knot where the curvature changes sign. -/
theorem exists_polar_b : ∃ S : ℝ, 10 ≤ S ∧ ∀ ω, 0 < ω → ω ≤ 1 → ∃ g m₁ m₂ : ℝ → ℝ,
    Polar S (8 / 5 * (ω ^ 2 / 4)) ω Real.pi (-1) g m₁ m₂ := by
  set g : ℝ → ℝ := fun φ ↦ Real.cos φ * √(1 + Real.sin φ ^ 2) with hgd
  have hs : ContDiff ℝ 2 g := Real.contDiff_cos.mul
    ((contDiff_const.add (Real.contDiff_sin.pow 2)).sqrt fun φ ↦ by positivity)
  have h1 : ContDiff ℝ 1 (deriv g) := (contDiff_succ_iff_deriv.1 (by exact_mod_cast hs)).2.2
  have h2 : Continuous (deriv (deriv g)) := h1.continuous_deriv (by simp)
  obtain ⟨C₀, hC₀⟩ := isCompact_Icc.exists_bound_of_continuousOn (s := Icc 0 Real.pi)
    hs.continuous.continuousOn
  obtain ⟨C₁, hC₁⟩ := isCompact_Icc.exists_bound_of_continuousOn (s := Icc 0 Real.pi)
    h1.continuous.continuousOn
  obtain ⟨C₂, hC₂⟩ := isCompact_Icc.exists_bound_of_continuousOn (s := Icc 0 Real.pi)
    h2.continuousOn
  have m1 := le_max_left 10 (max C₀ (max C₁ C₂))
  refine ⟨max 10 (max C₀ (max C₁ C₂)), m1, fun ω hω hω1 ↦ ⟨g, fun φ ↦ 4 / 3 * (1 + Real.sin φ ^ 2),
    fun φ ↦ -(4 / 3 * (Real.sin φ * Real.cos φ)), ?_⟩⟩
  have near : ∀ φ, 0 < φ → φ ≤ ω → |g φ - 1| ≤ max 10 (max C₀ (max C₁ C₂)) * Real.sin φ ^ 4 :=
    fun φ h3 h4 ↦ by
      have hc : 0 ≤ Real.cos φ := Real.cos_nonneg_of_mem_Icc
        ⟨by linarith [Real.pi_pos], by linarith [Real.pi_gt_three]⟩
      have h5 := Real.sin_sq_add_cos_sq φ
      have h6 : g φ ^ 2 = 1 - Real.sin φ ^ 4 := by
        rw [hgd]
        simp only [mul_pow]
        rw [Real.sq_sqrt (by positivity)]
        linear_combination (1 + Real.sin φ ^ 2) * h5
      have h7 : 0 ≤ g φ := by positivity
      have h8 : 0 ≤ Real.sin φ ^ 4 := by positivity
      have h9 : g φ ≤ 1 := by nlinarith
      rw [abs_of_nonpos (by linarith)]
      have : 1 - g φ ≤ Real.sin φ ^ 4 := by nlinarith
      nlinarith
  refine polar_knot m1 hω hω1 (by norm_num) hs (fun φ hφ ↦ ?_) near (fun φ h3 h4 ↦ ?_)
    fun q hq d ↦ ?_
  · have h3 := Ioo_subset_Icc_self hφ
    exact ⟨(hC₀ φ h3).trans (le_max_of_le_right (le_max_left _ _)),
      (hC₁ φ h3).trans (le_max_of_le_right (le_max_of_le_right (le_max_left _ _))),
      (hC₂ φ h3).trans (le_max_of_le_right (le_max_of_le_right (le_max_right _ _)))⟩
  · have h5 : g (Real.pi - φ) = -g φ := by simp [hgd]
    rw [h5, show -g φ - -1 = -(g φ - 1) by ring, abs_neg]
    exact near φ h3 h4
  · have hev : ∀ᶠ z : ℝ² in 𝓝 q, 0 < z 1 :=
      continuousAt_const.eventually_lt (co 1).continuous.continuousAt hq
    have h3 : fderiv ℝ (pG g) q = fderiv ℝ (knotG 1) q := by
      refine Filter.EventuallyEq.fderiv_eq (hev.mono fun z hz ↦ ?_)
      obtain ⟨hn, -, h4, h5⟩ := ang_spec hz
      have h6 : √(z 0 ^ 2 + 2 * z 1 ^ 2) = ‖z‖ * √(1 + Real.sin (ang z) ^ 2) := by
        rw [show z 0 ^ 2 + 2 * z 1 ^ 2 = ‖z‖ ^ 2 * (1 + Real.sin (ang z) ^ 2) by
          have := normSq z
          have h7 : z 1 ^ 2 = ‖z‖ ^ 2 * Real.sin (ang z) ^ 2 := by
            rw [← mul_pow, ← h5]
          linear_combination h7 - this, Real.sqrt_mul (by positivity), Real.sqrt_sq hn.le]
      rw [pG, knotG, h6, ← normSq, hgd]
      linear_combination (-‖z‖ * √(1 + Real.sin (ang z) ^ 2)) * h4
    have h4 := qs_knot_b_bounds 1 (q := q) (by positivity) d
    have h5 : qs (pG g) (knotV 1) q d = qs (knotG 1) (knotV 1) q d := by rw [qs, qs, h3]
    rw [h5]
    simp only [one_pow, mul_one] at h4
    exact ⟨h4.1, h4.2.trans (by gcongr)⟩

end Confinement
