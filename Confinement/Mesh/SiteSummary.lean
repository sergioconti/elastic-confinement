/-
Copyright (c) 2026 Sergio Conti, Francesco Maggi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sergio Conti, Francesco Maggi
-/
import Confinement.Mesh.DualEdges
import Confinement.Mesh.SiteMain

/-!
# The sites and the second triangulation: summary

[CM], Section 4.3. `exists_second` collects the results on the sites, on the circumcenters and on
the dual edges, in all affine triangles, with constants which do not depend on the triangulation.
-/

open Set Metric
open scoped RealInnerProductSpace

namespace Confinement

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)

namespace Dyadic

/-- The sites on the sides of the affine triangle `q`. -/
noncomputable def qsites {β : ℝ² → ℝ} {A₀ a₀ : ℝ} (N : ℕ) (x : Key × ℕ → ℝ) (Y : Coord β A₀ a₀)
    (q : Fc β A₀ a₀) : Set ℝ² := sites N (Y.S q) (qt N x q)

/-- The size of the affine triangles. -/
lemma exists_diam : ∃ K : ℝ, 0 < K ∧ ∀ (β : ℝ² → ℝ) (A₀ a₀ : ℝ), 0 < A₀ → 0 < a₀ → a₀ < 1 / 2 →
    (∀ z w, |β z - β w| ≤ A₀ * ‖z - w‖) → ∀ (Y : Coord β A₀ a₀) (q : Fc β A₀ a₀),
      ∀ z ∈ tri (Y.S q), ∀ w ∈ tri (Y.S q), dist z w ≤ K * edgeH (eA q.1) (eB q.1) := by
  obtain ⟨M, hM⟩ := cots_finite.bddAbove
  obtain ⟨K, hK⟩ : ∃ K, K = 1 + |M| := ⟨_, rfl⟩
  have hK0 : 0 < K := by
    rw [hK]
    positivity
  refine ⟨2 * K, by positivity, fun β A₀ a₀ hA ha ha' hβ Y q z hz w hw ↦ ?_⟩
  have hl := edgeH_e_pos q.1
  obtain ⟨O, hO⟩ : ∃ O, O = epos (eA q.1) (eB q.1) 0 := ⟨_, rfl⟩
  have n2 : ∀ a b : ℝ, |a| + |b| ≤ K → ‖(!₂[a, b] : ℝ²)‖ ≤ K := fun a b h ↦ by
    rw [EuclideanSpace.norm_eq, Fin.sum_univ_two]
    refine Real.sqrt_le_iff.2 ⟨hK0.le, ?_⟩
    change ‖a‖ ^ 2 + ‖b‖ ^ 2 ≤ K ^ 2
    rw [Real.norm_eq_abs, Real.norm_eq_abs]
    nlinarith [abs_nonneg a, abs_nonneg b]
  have hball : tri (Y.S q) ⊆ closedBall O (K * edgeH (eA q.1) (eB q.1)) := by
    have key : ∀ y : ℝ², ‖y‖ ≤ K →
        epos (eA q.1) (eB q.1) y ∈ closedBall O (K * edgeH (eA q.1) (eB q.1)) := fun y hy ↦ by
      rw [mem_closedBall, dist_eq_norm, hO, epos, epos, norm_pos_sub hl, sub_zero, mul_comm]
      gcongr
    have hc : ∀ r ∈ cots, ∀ y, 0 < y → y ≤ r → ∀ σ, ‖(!₂[0, bs σ * y] : ℝ²)‖ ≤ K :=
      fun r hr y h1 h2 σ ↦ n2 _ _ (by
        have h3 := (hM hr).trans (le_abs_self M)
        rw [abs_mul, bs_abs, abs_zero, abs_of_pos h1, hK]
        linarith)
    refine convexHull_min ?_ (convex_closedBall _ _)
    rintro _ ⟨i, rfl⟩
    rw [Y.S_coord hA ha ha' hβ]
    refine key _ (face_rel (r := fun (x : ℝ²) (_ : ℝ) ↦ ‖x‖ ≤ K) (e' := 0) (m' := 0) (c' := 0)
      (fun s ↦ n2 _ _ ?_) (fun σ ↦ hc _ (eC_mem _) _ (Y.wh_lt q.1 σ).1 (Y.wh_lt q.1 σ).2.le σ)
      (fun σ ↦ hc _ (eC_mem _) _ (rh_pos q.1 σ) le_rfl σ) _ _ i)
    rw [bs_abs, abs_zero, hK]
    linarith [abs_nonneg M]
  have h1 := mem_closedBall.1 (hball hz)
  have h2 := mem_closedBall'.1 (hball hw)
  linarith [dist_triangle z O w]

/-- **[CM], Section 4.3.** There are relative positions `x`, `N` and a constant `c` with the
following properties. If the nodes are close to those of the reference pair, then in each affine
triangle
* the sites satisfy (a) and (b), with a margin (`Sited`);
* for two sites the set of the points for which both are closest is empty or a segment. Its length
  is at least `c` times the length of the edge, and each of its ends is a circumcenter or the
  midpoint of an interval. The sites on common sides coincide, up to the order, and they are
  periodic if the triangulation is periodic. -/
theorem exists_second : ∃ (N : ℕ) (x : Key × ℕ → ℝ) (c η : ℝ), 1 ≤ N ∧ 0 < c ∧ 0 < η ∧
    ∀ (β : ℝ² → ℝ) (A₀ a₀ : ℝ), 0 < A₀ → 0 < a₀ → a₀ < 1 / 2 → (∀ z w, |β z - β w| ≤ A₀ * ‖z - w‖) →
    ∀ (Y : Coord β A₀ a₀), (∀ p σ, |Y.wh p σ - uW (rh p) σ| < η) →
    (∀ q, Sited (c * edgeH (eA q.1) (eB q.1) ^ 2) N (Y.S q) (qt N x q)) ∧ (∀ q, ∀ s s', s ≠ s' →
    (Dual N (Y.S q) (qt N x q) s s').Nonempty → ∃ z₁ z₂, c * edgeH (eA q.1) (eB q.1) ≤ dist z₁ z₂ ∧
    Dual N (Y.S q) (qt N x q) s s' = segment ℝ z₁ z₂ ∧ IsEnd N (Y.S q) (qt N x q) s s' z₁ ∧
    IsEnd N (Y.S q) (qt N x q) s s' z₂) ∧
    (∀ q q' l m, SameEdge (Y.S q) (Y.S q') l m → ∀ i ≤ N, ∃ j ≤ N,
      (sp (Y.S q) (qt N x q) l i = sp (Y.S q') (qt N x q') m j ∧
        sp (Y.S q) (qt N x q) l (i + 1) = sp (Y.S q') (qt N x q') m (j + 1)) ∨
      (sp (Y.S q) (qt N x q) l i = sp (Y.S q') (qt N x q') m (j + 1) ∧
        sp (Y.S q) (qt N x q) l (i + 1) = sp (Y.S q') (qt N x q') m j)) ∧
    ∀ v : ℝ², (∀ t : Idx β A₀ a₀, ∃ t', Shift v t t') → (∀ t : Idx β A₀ a₀, ∃ t', Shift (-v) t t') →
    ∀ t t' : Idx β A₀ a₀, Shift v t t' → ∀ l s, qt N x ((t', l), s) = qt N x ((t, l), s) := by
  obtain ⟨N, x, c, η, hN, hc, hη, H⟩ := exists_sites
  obtain ⟨K, hK, HK⟩ := exists_diam
  obtain ⟨c', hc'⟩ : ∃ c', c' = min c (c / (2 * K)) := ⟨_, rfl⟩
  have hc0 : 0 < c' := by
    rw [hc']
    positivity
  refine ⟨N, x, c', η, hN, hc0, hη, fun β A₀ a₀ hA ha ha' hβ Y hY ↦ ?_⟩
  -- with the original constant
  have hS : ∀ c₁,
      0 < c₁ → c₁ ≤ c → ∀ q, Sited (c₁ * edgeH (eA q.1) (eB q.1) ^ 2) N (Y.S q) (qt N x q) := by
    intro c₁ h0 h1 q
    obtain ⟨h2, h3⟩ := H β A₀ a₀ hA ha ha' hβ Y q (hY q.1)
    have hl := edgeH_e_pos q.1
    have h4 : c₁ * edgeH (eA q.1) (eB q.1) ^ 2 ≤ edgeH (eA q.1) (eB q.1) ^ 2 * c := by
      rw [mul_comm]
      gcongr
    refine ⟨by positivity, Y.orient_S hA ha ha' hβ q, fun l ↦ rfl, fun l ↦ ?_,
      h2, fun l m i j hf ↦ h4.trans (h3.disk l m i j hf), fun j hj z hz ↦ ?_⟩
    · simp [qt, pr]
    · obtain ⟨a, ha⟩ := h3.four j hj z hz
      exact ⟨a, h4.trans ha⟩
  refine ⟨hS c' hc0 (hc' ▸ min_le_left _ _), fun q s s' hss hne ↦ ?_,
    fun q q' l m h i hi ↦ sites_common hA ha ha' hβ Y N x h hi, fun v hs hs' t t' h l s ↦ ?_⟩
  · have hl := edgeH_e_pos q.1
    have hs := hS c hc le_rfl q
    obtain ⟨z₁, z₂, hz, he, e₁, e₂⟩ := dual_segment hs hss hne
    refine ⟨z₁, z₂, ?_, he, e₁, e₂⟩
    have h1 := dual_length hs hss hz (he ▸ left_mem_segment ℝ _ _) e₁
        e₂ (HK β A₀ a₀ hA ha ha' hβ Y q)
    have h2 : c * edgeH (eA q.1) (eB q.1) ≤ 2 * K * dist z₁ z₂ := by
      refine le_of_mul_le_mul_right ?_ hl
      calc _ = c * edgeH (eA q.1) (eB q.1) ^ 2 := by ring
        _ ≤ _ := h1
        _ = _ := by ring
    calc c' * edgeH (eA q.1) (eB q.1) ≤ c / (2 * K) * edgeH (eA q.1) (eB q.1) := by
          gcongr
          exact hc' ▸ min_le_right _ _
      _ ≤ dist z₁ z₂ := by
          rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
          linarith
  · funext m i
    rw [qt, qt, qkey_shift hA ha ha' hβ hs hs' h l s]

end Dyadic

end Confinement
