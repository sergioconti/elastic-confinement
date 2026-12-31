/-
Copyright (c) 2026 Sergio Conti, Francesco Maggi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sergio Conti, Francesco Maggi
-/
import Mathlib

/-!
# The sites on the sides of an affine triangle

[CM], Section 4.3. The sites are a finite set of points on the sides of a triangle. We show the two
geometric facts used there. If the closed disk whose diameter is the segment between two adjacent
sites contains no other site, then a point of the segment is closer to its endpoints than to all
other sites. If this holds on all sides, then each point with three closest sites is in the interior
of the triangle. In particular the circumcenters of the Delaunay triangles are interior points. The
second fact holds for every closed convex set.
-/

open Set Metric
open scoped RealInnerProductSpace

namespace Confinement

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- `s` is one of the sites in `S` closest to `x`. -/
def Closest (S : Set E) (x s : E) : Prop := s ∈ S ∧ ∀ t ∈ S, dist x s ≤ dist x t

/-- Two adjacent sites at distances `a < b` from a corner, and a point at distance `s` from the
corner on the other side, which forms an angle `α`. The point is outside of the disk. -/
theorem outside_disk {a b s α : ℝ} (hab : a < b)
    (h : b - a < (a + b) * Real.sin α) : 0 < s ^ 2 - (a + b) * s * Real.cos α + a * b := by
  have h1 : (b - a) ^ 2 < ((a + b) * Real.sin α) ^ 2 := pow_lt_pow_left₀ h (by linarith) two_ne_zero
  have h2 : 4 * (s ^ 2 - (a + b) * s * Real.cos α + a * b) =
      (2 * s - (a + b) * Real.cos α) ^ 2 + (((a + b) * Real.sin α) ^ 2 - (b - a) ^ 2) := by
    linear_combination -(a + b) ^ 2 * Real.sin_sq_add_cos_sq α
  linarith [sq_nonneg (2 * s - (a + b) * Real.cos α)]

/-- The same if the first site is the corner. -/
theorem outside_disk_corner {b s α : ℝ} (hs : 0 < s) (h : b * Real.cos α < s) :
    0 < s ^ 2 - (0 + b) * s * Real.cos α + 0 * b := by
  nlinarith [mul_pos hs (sub_pos.2 h)]

/-- The left-hand side in `outside_disk` is the scalar product which describes the disk with
diameter `[a u, b u]`, for unit vectors `u`, `w` with `u · w = cos α`. -/
theorem inner_diameter {u w : E} (hu : ‖u‖ = 1) (hw : ‖w‖ = 1) (a b s : ℝ) :
    ⟪s • w - a • u, s • w - b • u⟫ = s ^ 2 - (a + b) * s * ⟪u, w⟫ + a * b := by
  have h1 : ⟪w, w⟫ = 1 := by rw [real_inner_self_eq_norm_sq, hw, one_pow]
  have h2 : ⟪u, u⟫ = 1 := by rw [real_inner_self_eq_norm_sq, hu, one_pow]
  rw [inner_sub_left, inner_sub_right, inner_sub_right]
  simp only [real_inner_smul_left, real_inner_smul_right, h1, h2, real_inner_comm u w]
  ring

/-- A point is in the closed ball with diameter `[p, q]` if and only if it sees the diameter under
an angle at least `π/2`. -/
theorem mem_ball_diameter {p q z : E} :
    dist z (midpoint ℝ p q) ≤ dist p q / 2 ↔ ⟪z - p, z - q⟫ ≤ 0 := by
  have h1 : z - midpoint ℝ p q = (1 / 2 : ℝ) • ((z - p) + (z - q)) := by
    rw [midpoint_eq_smul_add, invOf_eq_inv]
    module
  have h2 : p - q = (z - q) - (z - p) := by abel
  rw [dist_eq_norm, dist_eq_norm, ← sq_le_sq₀ (norm_nonneg _) (by positivity), h1, h2, norm_smul,
    mul_pow, div_pow, norm_add_sq_real (z - p), norm_sub_sq_real (z - q),
    real_inner_comm (z - p) (z - q)]
  norm_num
  constructor <;> intro h <;> linarith

/-- A point `b` between two adjacent sites `p`, `q` is closer to one of them than to a site outside
of the disk with diameter `[p, q]`. -/
theorem min_dist_lt {p q b z : E} (hb : b ∈ segment ℝ p q) (hz : 0 < ⟪z - p, z - q⟫) :
    min (dist b p) (dist b q) < dist b z := by
  by_contra hne
  obtain ⟨e1, e2⟩ := le_min_iff.1 (not_lt.1 hne)
  refine hz.not_ge (mem_ball_diameter.1 ?_)
  rw [segment_eq_image_lineMap] at hb
  obtain ⟨t, ⟨h0, h1⟩, rfl⟩ := hb
  rw [dist_lineMap_left, Real.norm_eq_abs, abs_of_nonneg h0] at e1
  rw [dist_lineMap_right, Real.norm_eq_abs, abs_of_nonneg (by linarith)] at e2
  have e3 : dist (AffineMap.lineMap p q t) (midpoint ℝ p q) = |t - 1 / 2| * dist p q := by
    rw [midpoint, dist_lineMap_lineMap, Real.dist_eq, invOf_eq_inv, one_div]
  have e4 := dist_triangle_left z (midpoint ℝ p q) (AffineMap.lineMap p q t)
  rw [e3] at e4
  rcases abs_cases (t - 1 / 2) with ⟨h, -⟩ | ⟨h, -⟩ <;> rw [h] at e4 <;> linarith

/-- **Points with three closest sites are interior.** `K` is closed and convex and contains the
sites. Every point of its boundary is on a segment between two sites, and the disk with this
diameter contains no other site. -/
theorem mem_interior_of_closest [CompleteSpace E] {K S : Set E} (hK : IsClosed K)
    (hc : Convex ℝ K) (hSK : S ⊆ K)
    (hb : ∀ b ∈ frontier K, ∃ p ∈ S, ∃ q ∈ S, b ∈ segment ℝ p q ∧
      ∀ z ∈ S, z ≠ p → z ≠ q → 0 < ⟪z - p, z - q⟫)
    {x s₁ s₂ s₃ : E} (h₁ : Closest S x s₁) (h₂ : Closest S x s₂) (h₃ : Closest S x s₃)
    (h₁₂ : s₁ ≠ s₂) (h₁₃ : s₁ ≠ s₃) (h₂₃ : s₂ ≠ s₃) : x ∈ interior K := by
  by_contra hx
  -- `b` is the projection of `x`, and `x - b` is an outer normal to `K` in `b`
  obtain ⟨b, hbf, hn⟩ : ∃ b ∈ frontier K, ∀ s ∈ K, ⟪x - b, s - b⟫ ≤ 0 := by
    by_cases hxK : x ∈ K
    · exact ⟨x, ⟨subset_closure hxK, hx⟩, fun s _ ↦ by simp⟩
    · obtain ⟨b, hbK, hmin⟩ := exists_norm_eq_iInf_of_complete_convex ⟨s₁, hSK h₁.1⟩
        hK.isComplete hc x
      have hn := (norm_eq_iInf_iff_real_inner_le_zero hc hbK).1 hmin
      refine ⟨b, ⟨subset_closure hbK, fun hbi ↦ hxK ?_⟩, hn⟩
      -- an interior point has no outer normal
      obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 isOpen_interior b hbi
      by_contra hxK'
      have hd : 0 < ‖x - b‖ := norm_pos_iff.2 (sub_ne_zero.2 fun h ↦ hxK' (h ▸ hbK))
      have hmem : b + (ε / 2 / ‖x - b‖) • (x - b) ∈ K := by
        refine interior_subset (hball ?_)
        rw [mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
          abs_of_pos (by positivity), div_mul_cancel₀ _ hd.ne']
        linarith
      have h4 := hn _ hmem
      rw [add_sub_cancel_left, real_inner_smul_right, real_inner_self_eq_norm_sq] at h4
      have : 0 < ε / 2 / ‖x - b‖ * ‖x - b‖ ^ 2 := by positivity
      linarith
  obtain ⟨p, hp, q, hq, hbs, hS⟩ := hb b hbf
  have e : ∀ r, dist x r ^ 2 = ‖x - b‖ ^ 2 - 2 * ⟪x - b, r - b⟫ + dist b r ^ 2 := fun r ↦ by
    rw [dist_eq_norm, dist_eq_norm, show x - r = (x - b) - (r - b) by abel, norm_sub_sq_real,
      norm_sub_rev r b]
  -- one of the points `p`, `q` is closest to `b`, and the segment to it is orthogonal to the normal
  obtain ⟨s₀, hs₀, h0, hmin⟩ : ∃ s₀ ∈ S, ⟪x - b, s₀ - b⟫ = 0 ∧
      ∀ z ∈ S, z ≠ p → z ≠ q → dist b s₀ < dist b z := by
    obtain ⟨u, v, hu, hv, huv, hbe⟩ := hbs
    have n1 := hn p (hSK hp)
    have n2 := hn q (hSK hq)
    have n3 : u * ⟪x - b, p - b⟫ + v * ⟪x - b, q - b⟫ = 0 := by
      rw [← real_inner_smul_right, ← real_inner_smul_right, ← inner_add_right,
        show u • (p - b) + v • (q - b) = (u • p + v • q) - (u + v) • b by module, hbe, huv,
        one_smul, sub_self, inner_zero_right]
    have hbs : b ∈ segment ℝ p q := ⟨u, v, hu, hv, huv, hbe⟩
    have far := fun z hz h1 h2 ↦ min_dist_lt hbs (hS z hz h1 h2)
    rcases eq_or_lt_of_le hu with hu0 | hu0
    · -- `b = q`
      have : b = q := by rw [← hbe, ← hu0, show v = 1 by linarith, zero_smul, one_smul, zero_add]
      refine ⟨q, hq, by rw [this, sub_self, inner_zero_right], fun z hz h1 h2 ↦ ?_⟩
      rw [this, dist_self]
      exact dist_pos.2 (Ne.symm h2)
    rcases eq_or_lt_of_le hv with hv0 | hv0
    · have : b = p := by rw [← hbe, ← hv0, show u = 1 by linarith, zero_smul, one_smul, add_zero]
      refine ⟨p, hp, by rw [this, sub_self, inner_zero_right], fun z hz h1 h2 ↦ ?_⟩
      rw [this, dist_self]
      exact dist_pos.2 (Ne.symm h1)
    rcases le_total (dist b p) (dist b q) with hle | hle
    · exact ⟨p, hp, by nlinarith, fun z hz h1 h2 ↦ (min_eq_left hle).symm.trans_lt (far z hz h1 h2)⟩
    · exact ⟨q, hq, by nlinarith,
        fun z hz h1 h2 ↦ (min_eq_right hle).symm.trans_lt (far z hz h1 h2)⟩
  -- so a site closest to `x` is `p` or `q`
  have key : ∀ s, Closest S x s → s = p ∨ s = q := fun s hs ↦ by
    by_contra hne
    push Not at hne
    have h4 := pow_le_pow_left₀ dist_nonneg (hs.2 s₀ hs₀) 2
    have h5 := pow_lt_pow_left₀ (hmin s hs.1 hne.1 hne.2) dist_nonneg two_ne_zero
    rw [e s, e s₀, h0] at h4
    linarith [hn s (hSK hs.1)]
  rcases key _ h₁ with a | a <;> rcases key _ h₂ with b | b <;> rcases key _ h₃ with c | c <;>
    simp_all

/-- **Generic positions.** Finitely many nonzero polynomials do not vanish at a common point, whose
coordinates can be chosen in given infinite sets, for example in intervals. This is used for the
condition that no four sites are on a circle. -/
theorem exists_generic {σ κ : Type*} [Finite κ] (P : κ → MvPolynomial σ ℝ)
    (hP : ∀ k, P k ≠ 0) (I : σ → Set ℝ) (hI : ∀ i, (I i).Infinite) :
    ∃ x : σ → ℝ, (∀ i, x i ∈ I i) ∧ ∀ k, MvPolynomial.eval x (P k) ≠ 0 := by
  have := Fintype.ofFinite κ
  by_contra! h
  refine Finset.prod_ne_zero_iff.2 (fun k _ ↦ hP k) (MvPolynomial.funext_set I hI
    (p := ∏ k, P k) (q := 0) fun x hx ↦ ?_)
  obtain ⟨k, hk⟩ := h x fun i ↦ hx i (mem_univ i)
  rw [map_prod, map_zero]
  exact Finset.prod_eq_zero (Finset.mem_univ k) hk

end Confinement
