/-
Copyright (c) 2026 Sergio Conti, Francesco Maggi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sergio Conti, Francesco Maggi
-/
import Confinement.Regions.Cone

/-!
# Points which are close to a dual edge

[CM], Section 7.2, "Outside the cuts". A point which is almost on the axis of an edge, and between
the two ends of the dual edge, is close to the dual edge. We state this in terms of the functions
`gap`: up to a small error the two sites of the edge are closest.
-/

open Set Metric
open scoped RealInnerProductSpace

namespace Confinement

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)

open GFrame (J inner_two)

lemma combo_ge {g g' θ E B : ℝ} (h1 : 0 ≤ g) (h2 : g ≤ B) (h3 : 0 ≤ g') (h4 : g' ≤ B) (hE : 0 ≤ E)
    (t0 : -E ≤ θ) (t1 : θ ≤ 1 + E) : -(E * B) ≤ (1 - θ) * g + θ * g' := by
  have hB := h1.trans h2
  rcases le_total θ 0 with g0 | g0
  · have a1 : 0 ≤ (1 - θ) * g := mul_nonneg (by linarith) h1
    have a2 : -θ * g' ≤ E * B := mul_le_mul (by linarith) h4 h3 hE
    linarith
  · rcases le_total θ 1 with g1 | g1
    · have a1 : 0 ≤ (1 - θ) * g := mul_nonneg (by linarith) h1
      linarith [mul_nonneg g0 h3, mul_nonneg hE hB]
    · have a1 : (θ - 1) * g ≤ E * B := mul_le_mul (by linarith) h2 h1 hE
      linarith [mul_nonneg g0 h3]

lemma strip_end {a b η c D E : ℝ} (b4 : a - b ≤ η * (D ^ 2 / c))
    (b5 : -(E * D ^ 2) ≤ a) (b6 : E * D ^ 2 = η * (2 * D ^ 4 / c ^ 2))
    (b7 : η * (D ^ 2 / c) ≤ η * (D ^ 4 / c ^ 2)) : -(η * (3 * D ^ 4 / c ^ 2)) ≤ b := by
  have b8 : η * (3 * D ^ 4 / c ^ 2) = η * (2 * D ^ 4 / c ^ 2) + η * (D ^ 4 / c ^ 2) := by ring
  linarith

variable {N : ℕ} {P : Fin 3 → ℝ²} {t : Fin 3 → ℕ → ℝ} {c D : ℝ}

/-- **The strips.** Let `x` be almost on the axis of an edge, between the two ends of the dual edge.
Then no other site is much closer to `x` than the two sites of the edge. -/
theorem gap_of_strip (h : Sited c N P t) (hD : ∀ x ∈ tri P, ∀ y ∈ tri P, dist x y ≤ D)
    (hD0 : 0 < D) {z s₁ s₂ s₃ x : ℝ²} (T : Tr N P t z s₁ s₂ s₃)
    (hx : x ∈ tri P) {η : ℝ} (hη : 0 ≤ η) (h1 : |gap s₁ s₂ x| ≤ η) (h2 : -η ≤ gap s₁ s₃ x)
    (h3 : ∀ z' s₄, Tr N P t z' s₂ s₁ s₄ → -η ≤ gap s₁ s₄ x) {v : ℝ²}
    (hv : v ∈ sites N P t) : -(η * (3 * D ^ 4 / c ^ 2)) ≤ gap s₁ v x := by
  have hcp := h.pos
  have hs1 := T.v.c₁.1
  have hs2 := T.v.c₂.1
  have hz : z ∈ Dual N P t s₁ s₂ := ⟨T.v.mem, T.v.c₁, T.v.c₂⟩
  obtain ⟨w₁, w₂, hw, hseg, E₁, E₂⟩ := dual_segment h T.v.n₁₂ ⟨z, hz⟩
  obtain ⟨z', e, he, hze, -, hend⟩ := T.other (dist_pos.2 hw) ⟨w₁, w₂, le_rfl, hseg, E₁, E₂⟩
  obtain ⟨d, hd⟩ : ∃ d, d = s₂ - s₁ := ⟨_, rfl⟩
  have hdn : 0 < ‖d‖ := by rw [hd, norm_pos_iff, sub_ne_zero]; exact T.v.n₁₂.symm
  have hJ : ⟪J d, d⟫ = 0 := by rw [hd]; exact inner_J_self _
  rw [← hd] at hze
  have hz' : z' ∈ Dual N P t s₁ s₂ := by
    rcases hend with ⟨s₄, T'⟩ | ⟨rfl, l, i, hi, ⟨a, b⟩ | ⟨a, b⟩⟩
    · exact ⟨T'.v.mem, T'.v.c₂, T'.v.c₁⟩
    · rw [a, b]
      exact dual_interval h hi
    · rw [a, b, midpoint_comm]
      obtain ⟨g1, g2, g3⟩ := dual_interval h (l := l) hi
      exact ⟨g1, g3, g2⟩
  have hbd : ∀ {u y}, u ∈ sites N P t → y ∈ Dual N P t s₁ s₂ →
      0 ≤ gap s₁ u y ∧ gap s₁ u y ≤ D ^ 2 := fun {u y} hu hy ↦ by
    refine ⟨(closest_iff hs1).1 hy.2.1 u hu, ?_⟩
    have a1 := hD _ hy.1 _ (sites_subset h hu)
    have a2 : dist y u ^ 2 ≤ D ^ 2 := by gcongr
    rw [gap]
    linarith [sq_nonneg (dist y s₁)]
  have hsm : ∀ {u}, u ∈ sites N P t → ‖u - s₁‖ ≤ D := fun {u} hu ↦ by
    rw [← dist_eq_norm]
    exact hD _ (sites_subset h hu) _ (sites_subset h hs1)
  -- the projection to the axis
  obtain ⟨m, hm⟩ : ∃ m, m = gap s₁ s₂ x / (2 * ‖d‖ ^ 2) := ⟨_, rfl⟩
  obtain ⟨x', hx'⟩ : ∃ x', x' = x + m • d := ⟨_, rfl⟩
  have g0 : gap s₁ s₂ x' = 0 := by
    rw [hx', gap_add, ← hd, real_inner_smul_left, real_inner_self_eq_norm_sq, hm]
    field_simp
    ring
  -- the cost of the projection
  have hcD : c / D ≤ ‖d‖ := by
    have := sites_sep h hD hs2 hs1 T.v.n₁₂.symm
    rw [div_le_iff₀ hD0, hd, ← dist_eq_norm]
    linarith
  have cost : ∀ {u}, u ∈ sites N P t → |gap s₁ u x' - gap s₁ u x| ≤ η * (D ^ 2 / c) :=
    fun {u} hu ↦ by
    have a1 : gap s₁ u x' - gap s₁ u x = -(gap s₁ s₂ x / ‖d‖ ^ 2 * ⟪d, u - s₁⟫) := by
      rw [hx', gap_add, real_inner_smul_left, hm]
      field_simp
      ring
    have a2 : |⟪d, u - s₁⟫| ≤ ‖d‖ * D :=
      (abs_real_inner_le_norm _ _).trans (by gcongr; exact hsm hu)
    rw [a1, abs_neg, abs_mul, abs_div, abs_of_pos (by positivity : 0 < ‖d‖ ^ 2)]
    calc |gap s₁ s₂ x| / ‖d‖ ^ 2 * |⟪d, u - s₁⟫| ≤ η / ‖d‖ ^ 2 * (‖d‖ * D) := by gcongr
      _ = η * (D / ‖d‖) := by field_simp
      _ ≤ η * (D / (c / D)) := by gcongr
      _ = _ := by field_simp
  have hcD2 : c ≤ D ^ 2 := by
    have := hsm hs2
    rw [← hd] at this
    have := hcD.trans this
    rw [div_le_iff₀ hD0] at this
    linarith
  have hone : 1 ≤ D ^ 2 / c := (one_le_div hcp).2 hcD2
  -- the position on the axis
  have hj2 : 0 < ⟪J d, J d⟫ := hd ▸ norm_J_pos T.v.n₁₂
  have hline := sub_of_gap T.v.n₁₂ (Dual.gap_eq hz') g0
  rw [← hd] at hline
  obtain ⟨θ, hθ⟩ : ∃ θ, θ = ⟪x' - z', J d⟫ / ⟪J d, J d⟫ / e := ⟨_, rfl⟩
  have hxθ : x' = z' + θ • (z - z') := by
    have a1 : z - z' = e • J d := by rw [hze]; abel
    rw [a1, smul_smul, hθ, div_mul_cancel₀ _ he.ne', ← hline]
    abel
  obtain ⟨E, hE⟩ : ∃ E, E = η * (2 * D ^ 2 / c ^ 2) := ⟨_, rfl⟩
  have hE0 : 0 ≤ E := by rw [hE]; positivity
  have hEc : η * (1 + D ^ 2 / c) ≤ E * c := by
    have : E * c = η * (D ^ 2 / c + D ^ 2 / c) := by rw [hE]; field_simp; ring
    rw [this]
    gcongr
  -- a site at one end is far away from the other end
  have far : ∀ {y y' u}, y ∈ Dual N P t s₁ s₂ → Vtx N P t y s₁ s₂ u → y' ∈ Dual N P t s₁ s₂ →
      (y' = z ∨ y' = z') → y ≠ y' → c ≤ gap s₁ u y' := fun {y y' u} hy V hy' hor hne ↦ by
      have hE' : IsEnd N P t s₁ s₂ y' := by
        rcases hor with rfl | rfl
        · exact .inl ⟨s₃, T.v⟩
        · rcases hend with ⟨s₄, T'⟩ | hend
          · exact .inl ⟨s₄, T'.v.swap⟩
          · exact .inr hend
      refine (Vtx.gap_or h hE' V.c₃.1 V.n₁₃.symm V.n₂₃.symm).resolve_left fun V' ↦ ?_
      have a1 := sub_of_gap T.v.n₁₂ (Dual.gap_eq hy) (Dual.gap_eq hy')
      have a2 := gap_add s₁ u y (y' - y)
      rw [add_sub_cancel, V.gap_eq.2, V'.gap_eq.2, a1, real_inner_smul_left] at a2
      have a3 := V.cr_ne
      rw [cr_eq] at a3
      have a4 : ⟪y' - y, J (s₂ - s₁)⟫ / ⟪J (s₂ - s₁), J (s₂ - s₁)⟫ ≠ 0 := fun e ↦ by
        rw [e, zero_smul] at a1
        exact hne (sub_eq_zero.1 a1).symm
      exact mul_ne_zero a4 a3 (by linarith)
  have hzz : z ≠ z' := fun e1 ↦ by
    rw [e1, left_eq_add, smul_eq_zero] at hze
    refine hze.elim he.ne' fun e2 ↦ ?_
    rw [e2, inner_zero_left] at hj2
    exact hj2.false
  -- `θ` is between `0` and `1`, up to `E`
  have t1 : θ ≤ 1 + E := by
    have a1 := far hz T.v hz' (.inr rfl) hzz
    have a2 := (abs_le.1 (cost T.v.c₃.1)).1
    have a3 := gap_combo s₁ s₃ z' z θ
    rw [← hxθ, T.v.gap_eq.2, mul_zero, add_zero] at a3
    have a4 : -(E * c) ≤ (1 - θ) * gap s₁ s₃ z' := by rw [← a3]; linarith
    by_contra! a5
    nlinarith
  have t0 : -E ≤ θ := by
    rcases hend with ⟨s₄, T'⟩ | ⟨hmid, l, i, hi, hs⟩
    · have a1 := far hz' T'.v.swap hz (.inl rfl) hzz.symm
      have a2 := (abs_le.1 (cost T'.v.c₃.1)).1
      have a3 := gap_combo s₁ s₄ z' z θ
      rw [← hxθ, T'.v.swap.gap_eq.2, mul_zero, zero_add] at a3
      have a4 : -(E * c) ≤ θ * gap s₁ s₄ z := by rw [← a3]; linarith [h3 _ _ T']
      by_contra! a5
      nlinarith
    · have a1 : lam P l s₁ = 0 ∧ lam P l s₂ = 0 := by
        rcases hs with ⟨a, b⟩ | ⟨a, b⟩ <;> rw [a, b] <;>
          exact ⟨sp_mem_side h l _, sp_mem_side h l _⟩
      have a2 : lam P l z' = 0 := by
        have := lam_line P l s₁ s₂ (1 / 2)
        rw [a1.1, a1.2] at this
        rw [hmid, midpoint_eq_smul_add, show (⅟2 : ℝ) • (s₁ + s₂) =
          s₁ + (1 / 2 : ℝ) • (s₂ - s₁) by rw [invOf_eq_inv]; module, this]
        ring
      have a3 := lam_line P l z' z θ
      rw [← hxθ, a2, sub_zero, zero_add] at a3
      have a4 : lam P l x' = lam P l x := by
        have a5 := lam_line P l x (x + d) m
        rw [add_sub_cancel_left, ← hx'] at a5
        have a6 : lam P l (x + d) = lam P l x + lam P l s₂ - lam P l s₁ := by
          rw [hd]
          simp only [lam, orient, PiLp.add_apply, PiLp.sub_apply]
          ring
        rw [a5, a6, a1.1, a1.2]
        ring
      have a5 := (mem_tri_iff h.orient).1 hx l
      have a6 := T.v.lam_pos h l
      rw [← a4, a3] at a5
      linarith [nonneg_of_mul_nonneg_left a5 a6]
  -- conclusion
  have b1 := hbd hv hz
  have b2 := hbd hv hz'
  have b3 := gap_combo s₁ v z' z θ
  rw [← hxθ] at b3
  have b4 := (abs_le.1 (cost hv)).2
  have b5 : -(E * D ^ 2) ≤ gap s₁ v x' := by
    rw [b3]
    exact combo_ge b2.1 b2.2 b1.1 b1.2 hE0 t0 t1
  have b6 : E * D ^ 2 = η * (2 * D ^ 4 / c ^ 2) := by rw [hE]; field_simp
  have b7 : η * (D ^ 2 / c) ≤ η * (D ^ 4 / c ^ 2) := by
    have : D ^ 4 / c ^ 2 = D ^ 2 / c * (D ^ 2 / c) := by field_simp
    rw [this]
    gcongr
    exact le_mul_of_one_le_left (by positivity) hone
  exact strip_end b4 b5 b6 b7

end Confinement
