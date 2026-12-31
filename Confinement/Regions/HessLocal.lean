/-
Copyright (c) 2026 Sergio Conti, Francesco Maggi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sergio Conti, Francesco Maggi
-/
import Confinement.Regions.WeakCut
import Confinement.Regions.Glue
import Confinement.Strips.Adjust
import Confinement.Iteration.Basic

/-!
# Second derivatives of a function given in closed regions

Tools for [CM], Section 3.2, proof of (3.5). A function is given in closed regions, which are
locally finite, and in each region the gradient has the local Lipschitz constant `k i z`. Then the
Hessian is bounded by the constant of one of the regions which contain the point (`lp_of_regions'`,
`frob_le_of_lp`), the gradient is locally Lipschitz, and it is differentiable almost everywhere
(`ae_diff_of_locLp`). If `k i z` is bounded by `c i / |z - p|`, where `p` is one of two points, then
the Hessian is in weak `L²`, with the constant `Σ (c i)²` (`weak_of_points`).
-/

open Set Metric Filter Topology MeasureTheory
open scoped NNReal ENNReal

namespace Confinement

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)

section

variable {ι : Type*} {U : Set ℝ²} {S : ι → Set ℝ²} {F₂ : ℝ² → ℝ} {D : ι → ℝ² → ℝ² →L[ℝ] ℝ}
  {k : ι → ℝ² → ℝ}

/-- **The local Lipschitz constants of the gradient**, from the ones in the regions. -/
theorem lp_of_regions' (hU : IsOpen U) (hS : ∀ z ∈ U, ∃ W ∈ 𝓝 z, {i | (S i ∩ W).Nonempty}.Finite)
    (hc : ∀ i, IsClosed (S i)) (hcov : ∀ z ∈ U, ∃ i, z ∈ S i)
    (h1 : ∀ z ∈ U, ∀ i, z ∈ S i → HasFDerivAt F₂ (D i z) z)
    (h2 : ∀ z ∈ U, ∀ i, z ∈ S i → ∀ᶠ y in 𝓝 z, y ∈ S i → ‖D i y - D i z‖ ≤ k i z * ‖y - z‖)
    (k0 : ∀ i z, 0 ≤ k i z) (kc : ∀ z ∈ U, ∀ i, ContinuousAt (k i) z) {z : ℝ²} (hz : z ∈ U) :
    (∃ i, z ∈ S i ∧ Lp (k i z) (fderiv ℝ F₂) z) ∧ ∃ K, ∀ᶠ y in 𝓝 z, Lp K (fderiv ℝ F₂) y := by
  have key : ∀ z ∈ U, ∃ i, z ∈ S i ∧ Lp (k i z) (fderiv ℝ F₂) z := fun z hz ↦ by
    obtain ⟨I, a1, a2⟩ := near_of_finite hU hS hc hcov z hz
    have hI : I.Nonempty := by
      obtain ⟨i, hi, -⟩ := a2.self_of_nhds
      exact ⟨i, hi⟩
    obtain ⟨i, hi, hmax⟩ := I.exists_max_image (fun i ↦ k i z) hI
    refine ⟨i, a1 i hi, lp_of_pieces (g := D) a1 a2 (fun j hj ↦ ?_) fun j hj ↦ ?_⟩
    · filter_upwards [hU.mem_nhds hz] with y hy hyj
      exact (h1 y hy j hyj).fderiv
    · filter_upwards [h2 z hz j (a1 j hj)] with y hy hyj
      exact (hy hyj).trans (mul_le_mul_of_nonneg_right (hmax j hj) (norm_nonneg _))
  refine ⟨key z hz, ?_⟩
  obtain ⟨W, hW, hf⟩ := hS z hz
  refine ⟨∑ i ∈ hf.toFinset, (k i z + 1), ?_⟩
  have h3 : ∀ᶠ y in 𝓝 z, ∀ i ∈ hf.toFinset, k i y < k i z + 1 :=
    (Finset.eventually_all _).2 fun i _ ↦ (kc z hz i).eventually (gt_mem_nhds (lt_add_one _))
  filter_upwards [h3, hW, hU.mem_nhds hz] with y y1 y2 y3
  obtain ⟨i, hi, hL⟩ := key y y3
  have hi' : i ∈ hf.toFinset := hf.mem_toFinset.2 ⟨y, hi, y2⟩
  exact hL.mono ((y1 i hi').le.trans
      (Finset.single_le_sum (f := fun i ↦ k i z + 1) (fun j _ ↦ by linarith [k0 j z]) hi'))

end

private lemma norm_e' (j : Fin 2) : ‖(e j : ℝ²)‖ = 1 := by simp

/-- The gradient in a direction. -/
lemma lp_apply {f : ℝ² → ℝ² →L[ℝ] ℝ} {K : ℝ} {z : ℝ²} (h : Lp K f z)
    (i : Fin 2) : Lp K (fun y ↦ f y (e i)) z := by
  filter_upwards [h] with y hy
  rw [← sub_apply]
  refine ((f y - f z).le_opNorm (e i)).trans ?_
  rw [norm_e', mul_one]
  exact hy

/-- The Hessian is bounded by the local Lipschitz constant of the gradient. -/
lemma frob_le_of_lp {f : ℝ² → ℝ} {K : ℝ} (hK : 0 ≤ K) {z : ℝ²}
    (h : Lp K (fderiv ℝ f) z) : frob (hess f z) ≤ 2 * K := by
  have h1 : ∀ i j, |hess f z i j| ≤ K := fun i j ↦ by
    have h2 := (fderiv ℝ (fun x ↦ fderiv ℝ f x (e i)) z).le_of_opNorm_le
        (fderiv_le_of_lp hK (lp_apply h i)) (e j)
    rwa [norm_e', mul_one] at h2
  refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
  have h3 : ∀ i j, hess f z i j ^ 2 ≤ K ^ 2 :=
    fun i j ↦ sq_le_sq' (abs_le.1 (h1 i j)).1 (abs_le.1 (h1 i j)).2
  simp only [Fin.sum_univ_two]
  linarith [h3 0 0, h3 0 1, h3 1 0, h3 1 1]

/-- **Rademacher's theorem** for functions which are locally Lipschitz close to each point of a set.
-/
lemma ae_diff_of_locLp {v : ℝ² → ℝ} {U : Set ℝ²} (hl : ∀ z ∈ U, ∃ K, ∀ᶠ y in 𝓝 z, Lp K v y) :
    ∀ᵐ z, z ∈ U → DifferentiableAt ℝ v z := by
  have h2 : volume {z | z ∈ U ∧ ¬DifferentiableAt ℝ v z} = 0 := by
    refine measure_null_of_locally_null _ fun z hz ↦ ?_
    obtain ⟨K, hK⟩ := hl z hz.1
    obtain ⟨ρ, hρ, h⟩ := Metric.eventually_nhds_iff_ball.1 hK
    refine ⟨ball z ρ ∩ {z | z ∈ U ∧ ¬DifferentiableAt ℝ v z},
      inter_mem (mem_nhdsWithin_of_mem_nhds (ball_mem_nhds z hρ)) self_mem_nhdsWithin, ?_⟩
    refine measure_mono_null (fun y hy ↦ ?_)
      (ae_iff.1 (ae_diff_of_lp isOpen_ball (convex_ball z ρ) h))
    exact fun hc ↦ hy.2.2 (hc hy.1)
  rw [ae_iff]
  refine measure_mono_null (fun z hz ↦ ?_) h2
  simpa using hz

/-- **The weak estimate.** The function `f` is bounded by `c h / |z - p|`, where `p` is one of the
two points `p₁ h`, `p₂ h`. -/
theorem weak_of_points {ι : Type*} [Countable ι] {f : ℝ² → ℝ}
    {E : Set ℝ²} {c : ι → ℝ} {p₁ p₂ : ι → ℝ²} (hc : ∀ h, 0 ≤ c h)
    (hf : ∀ z ∈ E, ∃ h, z ≠ p₁ h ∧ z ≠ p₂ h ∧ f z ≤ c h * max (1 / ‖z - p₁ h‖) (1 / ‖z - p₂ h‖))
    {s : ℝ} (hs : 0 < s) : ENNReal.ofReal (s ^ 2) * volume {z | z ∈ E ∧ s < f z} ≤
    ∑' h, ENNReal.ofReal (2 * Real.pi) * ENNReal.ofReal (c h ^ 2) := by
  have h1 : {z | z ∈ E ∧ s < f z} ⊆
      ⋃ h, (closedBall (p₁ h) (c h / s) ∪ closedBall (p₂ h) (c h / s)) := fun z ⟨hz, h2⟩ ↦ by
    obtain ⟨h, n1, n2, h3⟩ := hf z hz
    refine mem_iUnion.2 ⟨h, ?_⟩
    have q : ∀ p, z ≠ p → s < c h * (1 / ‖z - p‖) → z ∈ closedBall p (c h / s) := fun p hp h4 ↦ by
      have : 0 < ‖z - p‖ := norm_pos_iff.2 (sub_ne_zero.2 hp)
      rw [mul_one_div, lt_div_iff₀ this] at h4
      rw [mem_closedBall, dist_eq_norm, le_div_iff₀ hs]
      linarith
    rcases max_choice (1 / ‖z - p₁ h‖) (1 / ‖z - p₂ h‖) with e | e <;> rw [e] at h3
    exacts [.inl (q _ n1 (h2.trans_le h3)), .inr (q _ n2 (h2.trans_le h3))]
  calc
    _ ≤ ENNReal.ofReal (s ^ 2) *
        ∑' h, volume (closedBall (p₁ h) (c h / s) ∪ closedBall (p₂ h) (c h / s)) := by
        gcongr
        exact (measure_mono h1).trans (measure_iUnion_le _)
    _ = ∑' h, ENNReal.ofReal (s ^ 2) *
        volume (closedBall (p₁ h) (c h / s) ∪ closedBall (p₂ h) (c h / s)) :=
      ENNReal.tsum_mul_left.symm
    _ ≤ _ := by
        refine tsum_le_tsum fun h ↦ ?_
        have e : ∀ p : ℝ²,
            volume (closedBall p (c h / s)) = ENNReal.ofReal (Real.pi * (c h / s) ^ 2) := fun p ↦ by
          rw [EuclideanSpace.volume_closedBall_fin_two, mul_comm, ENNReal.ofReal_mul Real.pi_pos.le,
            ENNReal.ofReal_pow (div_nonneg (hc h) hs.le)]
        calc
          _ ≤ ENNReal.ofReal (s ^ 2) * (ENNReal.ofReal (Real.pi * (c h / s) ^ 2) +
              ENNReal.ofReal (Real.pi * (c h / s) ^ 2)) := by
              gcongr
              exact (measure_union_le _ _).trans (by rw [e, e])
          _ = _ := by
              have := Real.pi_pos
              rw [← ENNReal.ofReal_add (by positivity) (by positivity),
                ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
              congr 1
              field_simp
              ring

end Confinement
