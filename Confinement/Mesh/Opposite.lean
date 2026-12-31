/-
Copyright (c) 2026 Sergio Conti, Francesco Maggi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sergio Conti, Francesco Maggi
-/
import Confinement.Mesh.Cone
import Confinement.Mesh.DualEdges
import Confinement.Mesh.Edges

/-!
# The second triangulation in one affine triangle

[CM], Section 4.3. We describe the triangles of the second triangulation by their vertices, in
positive order. On the other side of an edge there is another triangle, or the edge is an interval
on a side of the affine triangle. Two triangles with a common vertex and overlapping sectors
coincide.
-/

open Set Metric
open scoped RealInnerProductSpace

namespace Confinement

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)

open GFrame (J inner_two)

section

variable {N : ℕ} {P : Fin 3 → ℝ²} {t : Fin 3 → ℕ → ℝ} {c : ℝ}

/-- A triangle of the second triangulation, with circumcenter `z` and vertices `s₁`, `s₂`, `s₃` in
positive order. -/
structure Tr (N : ℕ) (P : Fin 3 → ℝ²) (t : Fin 3 → ℕ → ℝ) (z s₁ s₂ s₃ : ℝ²) : Prop where
  v : Vtx N P t z s₁ s₂ s₃
  or : 0 < cr (s₂ - s₁) (s₃ - s₁)

lemma Vtx.rot {z s₁ s₂ s₃ : ℝ²} (h : Vtx N P t z s₁ s₂ s₃) : Vtx N P t z s₂ s₃ s₁ :=
  ⟨h.mem, h.c₂, h.c₃, h.c₁, h.n₂₃, h.n₁₂.symm, h.n₁₃.symm⟩

lemma Vtx.swap {z s₁ s₂ s₃ : ℝ²} (h : Vtx N P t z s₁ s₂ s₃) : Vtx N P t z s₂ s₁ s₃ :=
  ⟨h.mem, h.c₂, h.c₁, h.c₃, h.n₁₂.symm, h.n₂₃, h.n₁₃⟩

lemma cr_rot (s₁ s₂ s₃ : ℝ²) : cr (s₃ - s₂) (s₁ - s₂) = cr (s₂ - s₁) (s₃ - s₁) := by
  simp only [cr, PiLp.sub_apply]
  ring

lemma cr_flip (s₁ s₂ s₃ : ℝ²) : cr (s₁ - s₂) (s₃ - s₂) = -cr (s₂ - s₁) (s₃ - s₁) := by
  simp only [cr, PiLp.sub_apply]
  ring

lemma Tr.rot {z s₁ s₂ s₃ : ℝ²} (h : Tr N P t z s₁ s₂ s₃) : Tr N P t z s₂ s₃ s₁ :=
  ⟨h.v.rot, by rw [cr_rot]; exact h.or⟩

/-- Three points on a circle are not collinear. -/
lemma Vtx.cr_ne {z s₁ s₂ s₃ : ℝ²} (h : Vtx N P t z s₁ s₂ s₃) : cr (s₂ - s₁) (s₃ - s₁) ≠ 0 :=
  fun h0 ↦ by
  have a5 : ori (s₁ 0) (s₁ 1) (s₂ 0) (s₂ 1) (s₃ 0) (s₃ 1) = 0 := by
    rw [cr] at h0
    simp only [PiLp.sub_apply] at h0
    rw [ori]
    linarith
  have d1 : dist z s₂ = dist z s₁ := le_antisymm (h.c₂.2 _ h.c₁.1) (h.c₁.2 _ h.c₂.1)
  have d2 : dist z s₃ = dist z s₁ := le_antisymm (h.c₃.2 _ h.c₁.1) (h.c₁.2 _ h.c₃.1)
  rcases eq_of_collinear a5 d1 d2 with e | e | e
  exacts [h.n₁₂ e.symm, h.n₁₃ e.symm, h.n₂₃ e]

lemma gap_inner (s u z : ℝ²) : gap s u z = ⟪u - s, u - s⟫ - 2 * ⟪z - s, u - s⟫ := by
  simp only [gap, dist_sq_two, inner_two, PiLp.sub_apply]
  ring

/-- **Overlapping sectors**, in one affine triangle. -/
theorem Tr.overlap (h : Sited c N P t) {z s a b z' a' b' x : ℝ²}
    (T : Tr N P t z s a b) (T' : Tr N P t z' s a' b') (hx : x ∈ ocone (a - s) (b - s))
    (hx' : x ∈ ocone (a' - s) (b' - s)) : z = z' ∧ a = a' ∧ b = b' := by
  -- the circumcenter of the other triangle is at least as good
  have key : ∀ {z s a b z' a' b' x : ℝ²}, Tr N P t z s a b → Tr N P t z' s a' b' →
      x ∈ ocone (a - s) (b - s) → cr (a - s) (b - s) * (2 * ⟪z - s, x⟫) =
      cr x (b - s) * ⟪a - s, a - s⟫ + cr (a - s) x * ⟪b - s, b - s⟫ ∧ cr (a - s) (b - s) *
      (2 * ⟪z' - s, x⟫) + cr x (b - s) * gap s a z' + cr (a - s) x * gap s b z' =
      cr x (b - s) * ⟪a - s, a - s⟫ + cr (a - s) x * ⟪b - s, b - s⟫ := by
    intro z s a b z' a' b' x T T' hx
    have h1 := cr_basis (a - s) (b - s) x
    have e : ∀ w : ℝ², cr (a - s) (b - s) * ⟪w, x⟫ =
        cr x (b - s) * ⟪w, a - s⟫ + cr (a - s) x * ⟪w, b - s⟫ := fun w ↦ by
        rw [← real_inner_smul_right, h1, inner_add_right, real_inner_smul_right,
          real_inner_smul_right]
    obtain ⟨g1, g2⟩ := T.v.gap_eq
    rw [gap_inner] at g1 g2
    constructor
    · linear_combination 2 * e (z - s) - cr x (b - s) * g1 - cr (a - s) x * g2
    · rw [gap_inner, gap_inner]
      linear_combination 2 * e (z' - s)
  have g : ∀ {z s a b u : ℝ²}, Tr N P t z s a b → u ∈ sites N P t → 0 ≤ gap s u z := fun T hu ↦
    (closest_iff T.v.c₁.1).1 T.v.c₁ _ hu
  obtain ⟨k1, k2⟩ := key T T' hx
  obtain ⟨k3, k4⟩ := key T' T hx'
  have g1 := g T' T.v.c₂.1
  have g2 := g T' T.v.c₃.1
  have g3 := g T T'.v.c₂.1
  have g4 := g T T'.v.c₃.1
  have p1 := mul_nonneg hx.2.le g1
  have p2 := mul_nonneg hx.1.le g2
  have p3 := mul_nonneg hx'.2.le g3
  have p4 := mul_nonneg hx'.1.le g4
  have le1 : ⟪z' - s, x⟫ ≤ ⟪z - s, x⟫ := by
    refine le_of_mul_le_mul_left ?_ T.or
    linarith
  have le2 : ⟪z - s, x⟫ ≤ ⟪z' - s, x⟫ := by
    refine le_of_mul_le_mul_left ?_ T'.or
    linarith
  rw [le_antisymm le2 le1] at k1
  have z1 : gap s a z' = 0 := by
    have : cr x (b - s) * gap s a z' = 0 := by linarith
    exact (mul_eq_zero.1 this).resolve_left hx.2.ne'
  have z2 : gap s b z' = 0 := by
    have : cr (a - s) x * gap s b z' = 0 := by linarith
    exact (mul_eq_zero.1 this).resolve_left hx.1.ne'
  -- so `a`, `b` are vertices of the other triangle
  have hv : ∀ u ∈ sites N P t, gap s u z' = 0 → u ≠ s → u = a' ∨ u = b' := fun u hu h0 hus ↦ by
    by_contra! hne
    have := T'.v.gap_ge h hu hus hne.1 hne.2
    linarith [h.pos]
  have q1 := hv a T.v.c₂.1 z1 T.v.n₁₂.symm
  have q2 := hv b T.v.c₃.1 z2 T.v.n₁₃.symm
  have ho := T.or
  have ho' := T'.or
  have hab : a = a' ∧ b = b' := by
    rcases q1 with rfl | rfl <;> rcases q2 with rfl | rfl
    · exact absurd rfl T.v.n₂₃
    · exact ⟨rfl, rfl⟩
    · rw [cr_swap] at ho
      linarith
    · exact absurd rfl T.v.n₂₃
  refine ⟨?_, hab⟩
  obtain ⟨rfl, rfl⟩ := hab
  -- the circumcenter is determined
  have e1 := T.v.gap_eq
  have e2 := T'.v.gap_eq
  have f1 := sub_of_gap T.v.n₁₂ e1.1 e2.1
  obtain ⟨e, he⟩ : ∃ e, e = ⟪z' - z, J (a - s)⟫ / ⟪J (a - s), J (a - s)⟫ := ⟨_, rfl⟩
  rw [← he] at f1
  have f2 := gap_add s b z (z' - z)
  rw [add_sub_cancel, e1.2, e2.2, f1, real_inner_smul_left, ← cr_eq] at f2
  have f3 : e * cr (a - s) (b - s) = 0 := by linarith
  have f4 := (mul_eq_zero.1 f3).resolve_right T.or.ne'
  rw [f4, zero_smul] at f1
  exact (sub_eq_zero.1 f1).symm

/-- **The other side of an edge**, in one affine triangle. The dual edges have length at least `κ`.
-/
theorem Tr.other {κ : ℝ} (hκ : 0 < κ) {z s₁ s₂ s₃ : ℝ²} (H : ∃ z₁ z₂, κ ≤ dist z₁ z₂ ∧
    Dual N P t s₁ s₂ = segment ℝ z₁ z₂ ∧ IsEnd N P t s₁ s₂ z₁ ∧ IsEnd N P t s₁ s₂ z₂)
    (T : Tr N P t z s₁ s₂ s₃) : ∃ (z' : ℝ²) (e : ℝ), 0 < e ∧ z = z' + e • J (s₂ - s₁) ∧
    κ ≤ dist z z' ∧ ((∃ s₄, Tr N P t z' s₂ s₁ s₄) ∨ (z' = midpoint ℝ s₁ s₂ ∧ ∃ l, ∃ i ≤ N,
    (s₁ = sp P t l i ∧ s₂ = sp P t l (i + 1)) ∨ (s₁ = sp P t l (i + 1) ∧ s₂ = sp P t l i))) := by
  have hz : z ∈ Dual N P t s₁ s₂ := ⟨T.v.mem, T.v.c₁, T.v.c₂⟩
  obtain ⟨w₁, w₂, hwκ, hD, E₁, E₂⟩ := H
  have hw : w₁ ≠ w₂ := dist_pos.1 (hκ.trans_le hwκ)
  have hm : ∀ w ∈ Dual N P t s₁ s₂, ∃ e : ℝ, 0 ≤ e ∧ z = w + e • J (s₂ - s₁) := fun w hwD ↦ by
    have f1 := sub_of_gap T.v.n₁₂ (Dual.gap_eq hwD) (Dual.gap_eq hz)
    obtain ⟨e, he⟩ : ∃ e, e = ⟪z - w, J (s₂ - s₁)⟫ / ⟪J (s₂ - s₁), J (s₂ - s₁)⟫ := ⟨_, rfl⟩
    rw [← he] at f1
    refine ⟨e, ?_, by rw [← f1, add_sub_cancel]⟩
    have f2 := gap_add s₁ s₃ w (z - w)
    rw [add_sub_cancel, T.v.gap_eq.2, f1, real_inner_smul_left, ← cr_eq] at f2
    have f3 := (closest_iff hwD.2.1.1).1 hwD.2.1 _ T.v.c₃.1
    have f4 : 0 ≤ e * cr (s₂ - s₁) (s₃ - s₁) := by linarith
    exact nonneg_of_mul_nonneg_left f4 T.or
  have hw₁ : w₁ ∈ Dual N P t s₁ s₂ := hD ▸ left_mem_segment ℝ _ _
  have hw₂ : w₂ ∈ Dual N P t s₁ s₂ := hD ▸ right_mem_segment ℝ _ _
  obtain ⟨e₁, he₁, k₁⟩ := hm w₁ hw₁
  obtain ⟨e₂, he₂, k₂⟩ := hm w₂ hw₂
  -- one end is `z`
  have hj := norm_J_pos T.v.n₁₂
  have hone : e₁ = 0 ∨ e₂ = 0 := by
    have h1 : z ∈ segment ℝ w₁ w₂ := hD ▸ hz
    obtain ⟨α, γ, hα, hγ, hαγ, hs⟩ := h1
    have h2 : (α * e₁ + γ * e₂) • J (s₂ - s₁) = 0 := by
      have e1 : w₁ = z - e₁ • J (s₂ - s₁) := by rw [k₁]; abel
      have e2 : w₂ = z - e₂ • J (s₂ - s₁) := by rw [k₂]; abel
      have h3 : (α + γ) • z - (α * e₁ + γ * e₂) • J (s₂ - s₁) = z := by
        nth_rw 2 [← hs]
        rw [e1, e2]
        module
      rw [hαγ, one_smul, sub_eq_self] at h3
      exact h3
    have h3 : J (s₂ - s₁) ≠ 0 := fun h0 ↦ by
      rw [h0, inner_zero_left] at hj
      exact hj.false
    have h4 := (smul_eq_zero.1 h2).resolve_right h3
    have h5 := mul_nonneg hα he₁
    have h6 := mul_nonneg hγ he₂
    have h7 : α * e₁ = 0 := by linarith
    have h8 : γ * e₂ = 0 := by linarith
    rcases mul_eq_zero.1 h7 with h9 | h9
    · refine .inr ((mul_eq_zero.1 h8).resolve_left fun h0 ↦ ?_)
      rw [h9, h0, add_zero] at hαγ
      exact zero_ne_one hαγ
    · exact .inl h9
  have fin : ∀ (w : ℝ²) (e : ℝ), 0 ≤ e → z = w + e • J (s₂ - s₁) → w ≠ z → κ ≤ dist z w →
      IsEnd N P t s₁ s₂ w → ∃ (z' : ℝ²) (e : ℝ), 0 < e ∧ z = z' + e • J (s₂ - s₁) ∧ κ ≤ dist z z' ∧
      ((∃ s₄, Tr N P t z' s₂ s₁ s₄) ∨ (z' = midpoint ℝ s₁ s₂ ∧ ∃ l, ∃ i ≤ N,
      (s₁ = sp P t l i ∧ s₂ = sp P t l (i + 1)) ∨ (s₁ = sp P t l (i + 1) ∧ s₂ = sp P t l i))) := by
    intro w e he hk hne hwD hE
    have he0 : 0 < e := lt_of_le_of_ne he fun h0 ↦ hne (by rw [hk, ← h0, zero_smul, add_zero])
    refine ⟨w, e, he0, hk, hwD, ?_⟩
    rcases hE with ⟨u, hu⟩ | hE
    · refine .inl ⟨u, hu.swap, ?_⟩
      rw [cr_flip]
      have f1 := gap_add s₁ u w (e • J (s₂ - s₁))
      rw [← hk, hu.gap_eq.2, real_inner_smul_left, ← cr_eq] at f1
      have f2 := (closest_iff T.v.c₁.1).1 T.v.c₁ u hu.c₃.1
      have f3 : 0 ≤ e * -cr (s₂ - s₁) (u - s₁) := by linarith
      have f4 := (mul_nonneg_iff_of_pos_left he0).1 f3
      exact lt_of_le_of_ne f4 fun h0 ↦ hu.cr_ne (neg_eq_zero.1 h0.symm)
    · exact .inr hE
  rcases hone with h0 | h0
  · rw [h0, zero_smul, add_zero] at k₁
    exact fin w₂ e₂ he₂ k₂ (fun e ↦ hw (by rw [e, k₁])) (by rwa [k₁]) E₂
  · rw [h0, zero_smul, add_zero] at k₂
    exact fin w₁ e₁ he₁ k₁ (fun e ↦ hw (by rw [e, k₂])) (by rwa [k₂, dist_comm]) E₁

/-- The first points in the sector are interior points of the affine triangle. -/
lemma Tr.near (h : Sited c N P t) {z s a b x : ℝ²}
    (T : Tr N P t z s a b) (hx : x ∈ ocone (a - s) (b - s)) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ e : ℝ, 0 < e → e ≤ ε → ∀ l, 0 < lam P l (s + e • x) := by
  have hT := T.or
  obtain ⟨m, hm⟩ : ∃ m, m = cr x (b - s) + cr (a - s) x := ⟨_, rfl⟩
  have hm0 : 0 < m := by
    rw [hm]
    exact add_pos hx.2 hx.1
  refine ⟨cr (a - s) (b - s) / (2 * m), by positivity, fun e he hle l ↦ ?_⟩
  rw [le_div_iff₀ (by positivity)] at hle
  have hle' : e * m ≤ cr (a - s) (b - s) / 2 := by linarith
  have hb := cr_basis (a - s) (b - s) x
  -- the barycentric coordinates
  obtain ⟨u, hu⟩ : ∃ u, u = e * cr x (b - s) / cr (a - s) (b - s) := ⟨_, rfl⟩
  obtain ⟨v, hv⟩ : ∃ v, v = e * cr (a - s) x / cr (a - s) (b - s) := ⟨_, rfl⟩
  have hu0 : 0 < u := by
    rw [hu]
    exact div_pos (mul_pos he hx.2) hT
  have hv0 : 0 < v := by
    rw [hv]
    exact div_pos (mul_pos he hx.1) hT
  have huv : u + v < 1 := by
    rw [hu, hv, ← add_div, div_lt_one hT, ← mul_add, ← hm]
    linarith
  have hw : ∑ k, (![1 - u - v, u, v] : Fin 3 → ℝ) k = 1 := by
    rw [Fin.sum_univ_three]
    change 1 - u - v + u + v = 1
    ring
  have hpt : s + e • x = ∑ k, (![1 - u - v, u, v] : Fin 3 → ℝ) k • (![s, a, b] : Fin 3 → ℝ²) k := by
    rw [Fin.sum_univ_three]
    change _ = (1 - u - v) • s + u • a + v • b
    have h1 : e • x = u • (a - s) + v • (b - s) := by
      have h2 : x = (cr (a - s) (b - s))⁻¹ • (cr x (b - s) • (a - s) + cr (a - s) x • (b - s)) := by
        rw [← hb, smul_smul, inv_mul_cancel₀ hT.ne', one_smul]
      nth_rw 1 [h2]
      rw [hu, hv, smul_add, smul_add, smul_smul, smul_smul, smul_smul, smul_smul, div_eq_mul_inv,
        div_eq_mul_inv]
      congr 2 <;> ring
    rw [h1]
    module
  have hlin : lam P l (s + e • x) = (1 - u - v) * lam P l s + u * lam P l a + v * lam P l b := by
    have := orient_sum (P (l + 1)) (P (l + 2)) ![s, a, b] hw
    rw [← hpt, Fin.sum_univ_three] at this
    rw [lam, this]
    change ((1 - u - v) * orient (P (l + 1)) (P (l + 2)) s + u * orient (P (l + 1)) (P (l + 2)) a +
      v * orient (P (l + 1)) (P (l + 2)) b) / _ = _
    rw [lam, lam, lam]
    ring
  have hs := (mem_tri_iff h.orient).1 (sites_subset h T.v.c₁.1) l
  have ha := (mem_tri_iff h.orient).1 (sites_subset h T.v.c₂.1) l
  have hb' := (mem_tri_iff h.orient).1 (sites_subset h T.v.c₃.1) l
  have p1 := mul_nonneg (by linarith : 0 ≤ 1 - u - v) hs
  have p2 := mul_nonneg hu0.le ha
  have p3 := mul_nonneg hv0.le hb'
  rw [hlin]
  refine lt_of_le_of_ne (by linarith) fun h0 ↦ ?_
  -- otherwise the three sites are on one side
  have z1 := (mul_eq_zero.1 (by linarith : (1 - u - v) * lam P l s = 0)).resolve_left (by linarith)
  have z2 := (mul_eq_zero.1 (by linarith : u * lam P l a = 0)).resolve_left hu0.ne'
  have z3 := (mul_eq_zero.1 (by linarith : v * lam P l b = 0)).resolve_left hv0.ne'
  have y : ∀ w, lam P l w = 0 → orient (P (l + 1)) (P (l + 2)) w = 0 := fun w hw ↦ by
    rw [lam] at hw
    exact (div_eq_zero_iff.1 hw).resolve_right h.orient
  have hne : P (l + 1) ≠ P (l + 2) := fun e ↦ by
    have := injective_of_orient h.orient e
    exact absurd this ((by decide : ∀ l : Fin 3, l + 1 ≠ l + 2) l)
  have := orient_eq_zero_of_line hne (y _ z1) (y _ z2) (y _ z3)
  refine T.or.ne' ?_
  rw [orient] at this
  rw [cr]
  simp only [PiLp.sub_apply]
  linarith

end

end Confinement
