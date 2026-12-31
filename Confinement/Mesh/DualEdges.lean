/-
Copyright (c) 2026 Sergio Conti, Francesco Maggi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sergio Conti, Francesco Maggi
-/
import Confinement.Mesh.Edges
import Confinement.Mesh.Frame
import Confinement.Mesh.SiteGeneric
import Confinement.Mesh.Star

/-!
# The dual edges

[CM], Section 4.3, the second triangulation and its dual edges, in one affine triangle `P`. We use
only the dual form. The triangles of the Delaunay triangulation correspond to the points with three
closest sites, the circumcenters. There are never four closest sites, and the circumcenters are
interior points of `P`. For two sites `s`, `s'` let `Dual P t s s'` be the set of the points of `P`
for which both are closest. If it is not empty it is a segment, whose length is bounded from below.
Each of its ends is a circumcenter, or the midpoint of an interval between adjacent sites. The
latter gives a dual edge for each of these intervals.
-/

open Set Metric
open scoped RealInnerProductSpace

namespace Confinement

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)

/-- The difference of the squared distances from two sites. -/
noncomputable def gap (s u z : ℝ²) : ℝ := dist z u ^ 2 - dist z s ^ 2

lemma gap_add (s u z v : ℝ²) : gap s u (z + v) = gap s u z - 2 * ⟪v, u - s⟫ := by
  simp only [gap, dist_sq_two, GFrame.inner_two, PiLp.add_apply, PiLp.sub_apply]
  ring

lemma closest_iff {S : Set ℝ²} {z s : ℝ²} (hs : s ∈ S) :
    Closest S z s ↔ ∀ u ∈ S, 0 ≤ gap s u z := by
  constructor
  · intro h u hu
    exact sub_nonneg.2 (pow_le_pow_left₀ dist_nonneg (h.2 u hu) 2)
  · intro h
    refine ⟨hs, fun u hu ↦ ?_⟩
    exact (pow_le_pow_iff_left₀ dist_nonneg dist_nonneg two_ne_zero).1 (sub_nonneg.1 (h u hu))

/-- Finitely many affine functions, at most one of which vanishes, remain nonnegative in one
direction. -/
lemma exists_direction {κ : Type*} [Finite κ] {a b : κ → ℝ} (h0 : ∀ k, 0 ≤ a k)
    (h1 : ∀ k k', a k = 0 → a k' = 0 → k = k') :
    ∃ e : ℝ, e ≠ 0 ∧ ∀ k, 0 ≤ a k + e * b k := by
  -- a step which preserves the positive ones
  obtain ⟨m, hm, H⟩ :=
    exists_le_finite (f := fun k ↦ if a k = 0 then 1 else a k / (|b k| + 1)) fun k ↦ by
    split_ifs with h
    · exact one_pos
    · have := lt_of_le_of_ne (h0 k) (Ne.symm h)
      positivity
  have key : ∀ e, |e| = m → ∀ k, a k ≠ 0 → 0 ≤ a k + e * b k := fun e he k hk ↦ by
    have h2 := H k
    rw [ite_eq_right hk, le_div_iff₀ (by positivity)] at h2
    have h3 : |e * b k| ≤ a k := by
      rw [abs_mul, he]
      nlinarith [abs_nonneg (b k)]
    linarith [(abs_le.1 h3).1]
  by_cases hz : ∃ k, a k = 0
  · obtain ⟨k₀, hk₀⟩ := hz
    rcases le_total 0 (b k₀) with hb | hb
    · refine ⟨m, hm.ne', fun k ↦ ?_⟩
      by_cases hk : a k = 0
      · rw [h1 k k₀ hk hk₀, hk₀, zero_add]
        positivity
      · exact key m (abs_of_pos hm) k hk
    · refine ⟨-m, by linarith [hm] |> fun h : -m < 0 ↦ h.ne, fun k ↦ ?_⟩
      by_cases hk : a k = 0
      · rw [h1 k k₀ hk hk₀, hk₀, zero_add]
        nlinarith
      · exact key (-m) (by rw [abs_neg, abs_of_pos hm]) k hk
  · push Not at hz
    exact ⟨m, hm.ne', fun k ↦ key m (abs_of_pos hm) k (hz k)⟩

/-- If none vanishes, both directions are possible. -/
lemma exists_both {κ : Type*} [Finite κ] {a : κ → ℝ} (b : κ → ℝ) (h0 : ∀ k, 0 < a k) :
    ∃ e : ℝ, 0 < e ∧ ∀ k, 0 ≤ a k + e * b k ∧ 0 ≤ a k + -e * b k := by
  obtain ⟨m, hm, H⟩ := exists_le_finite (f := fun k ↦ a k / (|b k| + 1)) fun k ↦ by
    have := h0 k
    positivity
  refine ⟨m, hm, fun k ↦ ?_⟩
  have h2 := H k
  rw [le_div_iff₀ (by positivity)] at h2
  have h3 : |m * b k| ≤ a k := by
    rw [abs_mul, abs_of_pos hm]
    nlinarith [abs_nonneg (b k)]
  obtain ⟨h4, h5⟩ := abs_le.1 h3
  constructor <;> linarith

section

variable {N : ℕ} {P : Fin 3 → ℝ²} {t : Fin 3 → ℕ → ℝ} {c : ℝ}

/-- What is assumed on the sites. -/
structure Sited (c : ℝ) (N : ℕ) (P : Fin 3 → ℝ²) (t : Fin 3 → ℕ → ℝ) : Prop where
  pos : 0 < c
  orient : orient (P 0) (P 1) (P 2) ≠ 0
  zero : ∀ l, t l 0 = 0
  one : ∀ l, t l (N + 1) = 1
  lt : ∀ l, ∀ i ≤ N, t l i < t l (i + 1)
  ok : SiteOK c N P t

/-- The sites. -/
noncomputable def sites (N : ℕ) (P : Fin 3 → ℝ²) (t : Fin 3 → ℕ → ℝ) : Set ℝ² :=
  range fun j : SI N ↦ st P t j

lemma sites_finite : (sites N P t).Finite := finite_range _

lemma sp_corner (h : Sited c N P t) (l : Fin 3) : sp P t l (N + 1) = sp P t (l + 1) 0 := by
  rw [sp, sp, h.one, h.zero, (fin3 l).1]
  module

lemma sp_mem (h : Sited c N P t) (l : Fin 3) {i : ℕ}
    (hi : i ≤ N + 1) : sp P t l i ∈ sites N P t := by
  rcases hi.eq_or_lt with rfl | h1
  · exact ⟨(l + 1, 0), (sp_corner h l).symm⟩
  · exact ⟨(l, ⟨i, h1⟩), rfl⟩

/-- **Condition (a)** for sites. -/
lemma Sited.inner_ge (h : Sited c N P t) {l : Fin 3} {i : ℕ}
    (hi : i ≤ N) {u : ℝ²} (hu : u ∈ sites N P t) (h1 : u ≠ sp P t l i)
    (h2 : u ≠ sp P t l (i + 1)) : c ≤ ⟪u - sp P t l i, u - sp P t l (i + 1)⟫ := by
  obtain ⟨⟨m, j⟩, rfl⟩ := hu
  refine h.ok.disk l m ⟨i, by omega⟩ j ⟨?_, ?_⟩
  · rintro ⟨rfl, h3 | h3⟩
    · exact h1 (by change sp P t m j = _; rw [h3])
    · exact h2 (by change sp P t m j = _; rw [h3])
  · rintro ⟨h3, rfl, h4⟩
    change i = N at h3
    refine h2 ?_
    change sp P t (l + 1) j = _
    rw [h4, h3, sp_corner h]

lemma sp_mem_side (h : Sited c N P t) (l : Fin 3) (i : ℕ) : lam P l (sp P t l i) = 0 := by
  obtain ⟨-, -, -, -, -⟩ := fin3 l
  have n : ∀ l : Fin 3, l + 1 ≠ l ∧ l + 2 ≠ l := by decide
  rw [sp, lam_line, lam_vertex h.orient, lam_vertex h.orient, ite_eq_right (n l).1,
    ite_eq_right (n l).2]
  ring

lemma le_one (h : Sited c N P t) (l : Fin 3) : ∀ i ≤ N + 1, 0 ≤ t l i ∧ t l i ≤ 1 := by
  have up : ∀ i ≤ N + 1, 0 ≤ t l i := fun i ↦ by
    induction i with
    | zero => exact fun _ ↦ (h.zero l).ge
    | succ i ih => exact fun hi ↦ (ih (by omega)).trans (h.lt l i (by omega)).le
  have dn : ∀ k ≤ N + 1, t l (N + 1 - k) ≤ 1 := fun k ↦ by
    induction k with
    | zero => exact fun _ ↦ (h.one l).le
    | succ k ih =>
      intro hk
      have h1 := h.lt l (N + 1 - (k + 1)) (by omega)
      rw [show N + 1 - (k + 1) + 1 = N + 1 - k by omega] at h1
      exact h1.le.trans (ih (by omega))
  intro i hi
  have h1 := dn (N + 1 - i) (by omega)
  rw [show N + 1 - (N + 1 - i) = i by omega] at h1
  exact ⟨up i hi, h1⟩

lemma sites_subset (h : Sited c N P t) : sites N P t ⊆ tri P := by
  rintro _ ⟨⟨l, j⟩, rfl⟩
  obtain ⟨h0, h1⟩ := le_one h l j (by omega)
  have e := (convex_convexHull ℝ (range P)) (subset_convexHull ℝ _ (mem_range_self (l + 1)))
    (subset_convexHull ℝ _ (mem_range_self (l + 2))) (sub_nonneg.2 h1) h0 (by ring)
  have e' : st P t (l, j) = (1 - t l j) • P (l + 1) + t l j • P (l + 2) := by
    change sp P t l j = _
    rw [sp]
    module
  dsimp only
  rw [e']
  exact e

/-- A point of a side is between two adjacent sites. -/
lemma exists_interval (h : Sited c N P t) {z : ℝ²} (hz : z ∈ tri P) {l : Fin 3}
    (hl : lam P l z = 0) : ∃ i ≤ N, z ∈ segment ℝ (sp P t l i) (sp P t l (i + 1)) := by
  obtain ⟨w, w0, w1, rfl⟩ := mem_tri.1 hz
  rw [lam_sum h.orient w1] at hl
  have e3 : ∀ (l : Fin 3) (g : Fin 3 → ℝ), ∑ i, g i = g l + g (l + 1) + g (l + 2) := fun l g ↦ by
    have h1 : ∀ l : Fin 3, (l = 0 ∧ l + 1 = 1 ∧ l + 2 = 2) ∨ (l = 1 ∧ l + 1 = 2 ∧ l + 2 = 0) ∨
        (l = 2 ∧ l + 1 = 0 ∧ l + 2 = 1) := by decide
    rw [Fin.sum_univ_three]
    rcases h1 l with ⟨a, b, d⟩ | ⟨a, b, d⟩ | ⟨a, b, d⟩ <;> rw [b, d, a] <;> ring
  have e3' : ∀ (l : Fin 3) (g : Fin 3 → ℝ²), ∑ i, g i = g l + g (l + 1) + g (l + 2) := fun l g ↦ by
    have h1 : ∀ l : Fin 3, (l = 0 ∧ l + 1 = 1 ∧ l + 2 = 2) ∨ (l = 1 ∧ l + 1 = 2 ∧ l + 2 = 0) ∨
        (l = 2 ∧ l + 1 = 0 ∧ l + 2 = 1) := by decide
    rw [Fin.sum_univ_three]
    rcases h1 l with ⟨a, b, d⟩ | ⟨a, b, d⟩ | ⟨a, b, d⟩ <;> rw [b, d, a] <;> abel
  rw [e3 l, hl, zero_add] at w1
  rw [e3' l, hl, zero_smul, zero_add]
  obtain ⟨τ, hτ⟩ : ∃ τ, τ = w (l + 2) := ⟨_, rfl⟩
  have hτ0 : 0 ≤ τ := hτ ▸ w0 _
  have hτ1 : τ ≤ 1 := by linarith [w0 (l + 1)]
  have ez :
      w (l + 1) • P (l + 1) + w (l + 2) • P (l + 2) = P (l + 1) + τ • (P (l + 2) - P (l + 1)) := by
    rw [show w (l + 1) = 1 - τ by linarith, ← hτ]
    module
  rw [ez]
  -- the interval
  obtain ⟨i, hi, h1, h2⟩ : ∃ i ≤ N, t l i ≤ τ ∧ τ ≤ t l (i + 1) := by
    have hex : ∃ i, τ ≤ t l (i + 1) := ⟨N, by rwa [h.one]⟩
    classical
    refine ⟨Nat.find hex, Nat.find_min' hex (by rwa [h.one]), ?_, Nat.find_spec hex⟩
    rcases Nat.eq_zero_or_pos (Nat.find hex) with h0 | h0
    · rw [h0, h.zero]
      exact hτ0
    · have h3 := Nat.find_min hex (m := Nat.find hex - 1) (by omega)
      rw [Nat.sub_add_cancel h0] at h3
      exact (not_le.1 h3).le
  refine ⟨i, hi, ?_⟩
  have h3 := sub_pos.2 (h.lt l i hi)
  refine ⟨(t l (i + 1) - τ) / (t l (i + 1) - t l i), (τ - t l i) / (t l (i + 1) - t l i),
    div_nonneg (by linarith) h3.le, div_nonneg (by linarith) h3.le, ?_, ?_⟩
  · rw [← add_div, div_eq_one_iff_eq h3.ne']
    ring
  · rw [sp, sp]
    have e : τ = (t l (i + 1) - τ) / (t l (i + 1) - t l i) * t l i +
        (τ - t l i) / (t l (i + 1) - t l i) * t l (i + 1) := by
      field_simp
      ring
    have e1 :
        (t l (i + 1) - τ) / (t l (i + 1) - t l i) + (τ - t l i) / (t l (i + 1) - t l i) = 1 := by
      rw [← add_div, div_eq_one_iff_eq h3.ne']
      ring
    generalize (t l (i + 1) - τ) / (t l (i + 1) - t l i) = a at *
    generalize (τ - t l i) / (t l (i + 1) - t l i) = b at *
    have e2 : a = 1 - b := by linarith
    subst e2
    conv_rhs => rw [e]
    module

/-- On a side only the endpoints of the interval are closest. -/
lemma closest_side (h : Sited c N P t) {z : ℝ²} (hz : z ∈ tri P) {l : Fin 3} (hl : lam P l z = 0) :
    ∃ i ≤ N, z ∈ segment ℝ (sp P t l i) (sp P t l (i + 1)) ∧
      ∀ s, Closest (sites N P t) z s → s = sp P t l i ∨ s = sp P t l (i + 1) := by
  obtain ⟨i, hi, hs⟩ := exists_interval h hz hl
  refine ⟨i, hi, hs, fun s hcs ↦ ?_⟩
  by_contra! hne
  have h1 := min_dist_lt hs (h.pos.trans_le (h.inner_ge hi hcs.1 hne.1 hne.2))
  have h2 := le_min (hcs.2 _ (sp_mem h l (by omega : i ≤ N + 1)))
      (hcs.2 _ (sp_mem h l (by omega : i + 1 ≤ N + 1)))
  exact absurd h1 h2.not_gt

/-- `z` is the circumcenter of a triangle of the second triangulation, with the vertices `s₁`, `s₂`,
`s₃`. -/
structure Vtx (N : ℕ) (P : Fin 3 → ℝ²) (t : Fin 3 → ℕ → ℝ) (z s₁ s₂ s₃ : ℝ²) : Prop where
  mem : z ∈ tri P
  c₁ : Closest (sites N P t) z s₁
  c₂ : Closest (sites N P t) z s₂
  c₃ : Closest (sites N P t) z s₃
  n₁₂ : s₁ ≠ s₂
  n₁₃ : s₁ ≠ s₃
  n₂₃ : s₂ ≠ s₃

lemma Vtx.gap_eq {z s₁ s₂ s₃ : ℝ²} (h : Vtx N P t z s₁ s₂ s₃) :
    gap s₁ s₂ z = 0 ∧ gap s₁ s₃ z = 0 := by
  constructor
  · rw [gap, le_antisymm (h.c₁.2 _ h.c₂.1) (h.c₂.2 _ h.c₁.1), sub_self]
  · rw [gap, le_antisymm (h.c₁.2 _ h.c₃.1) (h.c₃.2 _ h.c₁.1), sub_self]

/-- **The circumcenters are interior points.** -/
theorem Vtx.lam_pos (h : Sited c N P t) {z s₁ s₂ s₃ : ℝ²} (hv : Vtx N P t z s₁ s₂ s₃) (l : Fin 3) :
    0 < lam P l z := by
  refine lt_of_le_of_ne ((mem_tri_iff h.orient).1 hv.mem l) fun hl ↦ ?_
  obtain ⟨i, -, -, hi⟩ := closest_side h hv.mem hl.symm
  have n1 := hv.n₁₂
  have n2 := hv.n₁₃
  have n3 := hv.n₂₃
  rcases hi _ hv.c₁ with a | a <;> rcases hi _ hv.c₂ with b | b <;> rcases hi _ hv.c₃ with d | d <;>
    simp_all

/-- **A fourth site is further away.** -/
theorem Vtx.gap_ge (h : Sited c N P t) {z s₁ s₂ s₃ u : ℝ²} (hv : Vtx N P t z s₁ s₂ s₃)
    (hu : u ∈ sites N P t) (h1 : u ≠ s₁) (h2 : u ≠ s₂) (h3 : u ≠ s₃) : c ≤ gap s₁ u z := by
  obtain ⟨g2, g3⟩ := hv.gap_eq
  have hu0 := (closest_iff hv.c₁.1).1 hv.c₁ u hu
  obtain ⟨j₁, e1⟩ := hv.c₁.1
  obtain ⟨j₂, e2⟩ := hv.c₂.1
  obtain ⟨j₃, e3⟩ := hv.c₃.1
  obtain ⟨j₄, e4⟩ := hu
  have n1 := hv.n₁₂
  have n2 := hv.n₁₃
  have n3 := hv.n₂₃
  dsimp only at e1 e2 e3 e4
  have key := h.ok.four ![j₁, j₂, j₃, j₄] (by
    have a12 : j₁ ≠ j₂ := fun e ↦ n1 (by rw [← e1, ← e2, e])
    have a13 : j₁ ≠ j₃ := fun e ↦ n2 (by rw [← e1, ← e3, e])
    have a23 : j₂ ≠ j₃ := fun e ↦ n3 (by rw [← e2, ← e3, e])
    have a14 : j₁ ≠ j₄ := fun e ↦ h1 (by rw [← e1, ← e4, e])
    have a24 : j₂ ≠ j₄ := fun e ↦ h2 (by rw [← e2, ← e4, e])
    have a34 : j₃ ≠ j₄ := fun e ↦ h3 (by rw [← e3, ← e4, e])
    intro a b hab
    fin_cases a <;> fin_cases b <;> first | rfl | (exfalso; simp_all)) z hv.mem
  obtain ⟨a, ha⟩ := key
  have hcp := h.pos
  have hb : ∀ a : Fin 4, a = 0 ∨ a = 1 ∨ a = 2 ∨ a = 3 := by decide
  rcases hb a with rfl | rfl | rfl | rfl
  · rw [sub_self, abs_zero] at ha
    linarith
  · change c ≤ |dist z (st P t j₂) ^ 2 - dist z (st P t j₁) ^ 2| at ha
    rw [e1, e2] at ha
    change c ≤ |gap s₁ s₂ z| at ha
    rw [g2, abs_zero] at ha
    linarith
  · change c ≤ |dist z (st P t j₃) ^ 2 - dist z (st P t j₁) ^ 2| at ha
    rw [e1, e3] at ha
    change c ≤ |gap s₁ s₃ z| at ha
    rw [g3, abs_zero] at ha
    linarith
  · change c ≤ |dist z (st P t j₄) ^ 2 - dist z (st P t j₁) ^ 2| at ha
    rw [e1, e4] at ha
    change c ≤ |gap s₁ u z| at ha
    rwa [abs_of_nonneg hu0] at ha

/-- The points for which `s` and `s'` are closest. -/
def Dual (N : ℕ) (P : Fin 3 → ℝ²) (t : Fin 3 → ℕ → ℝ) (s s' : ℝ²) : Set ℝ² :=
  {z | z ∈ tri P ∧ Closest (sites N P t) z s ∧ Closest (sites N P t) z s'}

lemma Dual.gap_eq {s s' z : ℝ²} (hz : z ∈ Dual N P t s s') : gap s s' z = 0 := by
  rw [gap, le_antisymm (hz.2.1.2 _ hz.2.2.1) (hz.2.2.2 _ hz.2.1.1), sub_self]

lemma inner_J_self (d : ℝ²) : ⟪GFrame.J d, d⟫ = 0 := by
  rw [GFrame.inner_two]
  change -d 1 * d 0 + d 0 * d 1 = 0
  ring

/-- The conditions for a point on the bisector: the other sites are not closer, and the point is in
`P`. -/
abbrev Con (N : ℕ) (P : Fin 3 → ℝ²) (t : Fin 3 → ℕ → ℝ) (s s' : ℝ²) :=
  {u : ℝ² // u ∈ sites N P t ∧ u ≠ s ∧ u ≠ s'} ⊕ Fin 3

lemma finite_con (s s' : ℝ²) : Finite (Con N P t s s') := by
  have : Finite {u : ℝ² // u ∈ sites N P t ∧ u ≠ s ∧ u ≠ s'} :=
    (sites_finite.subset fun u (hu : u ∈ {u | u ∈ sites N P t ∧ u ≠ s ∧ u ≠ s'}) ↦ hu.1).to_subtype
  infer_instance

/-- The values and the slopes of the conditions. -/
noncomputable def conA (s s' z : ℝ²) : Con N P t s s' → ℝ :=
  Sum.elim (fun u ↦ gap s u z) fun l ↦ lam P l z

noncomputable def conB (s s' z : ℝ²) : Con N P t s s' → ℝ :=
  Sum.elim (fun u ↦ -(2 * ⟪GFrame.J (s' - s), u - s⟫))
    fun l ↦ lam P l (z + GFrame.J (s' - s)) - lam P l z

lemma dual_move (h : Sited c N P t) {s s' z : ℝ²} (hz : z ∈ Dual N P t s s') {e : ℝ}
    (he : ∀ k, 0 ≤ conA (N := N) (P := P) (t := t) s s' z k + e * conB s s' z k) :
    z + e • GFrame.J (s' - s) ∈ Dual N P t s s' := by
  have hg : ∀ u, gap s u (z + e • GFrame.J (s' - s)) =
      gap s u z + e * -(2 * ⟪GFrame.J (s' - s), u - s⟫) := fun u ↦ by
      rw [gap_add, real_inner_smul_left]
      ring
  have h1 : gap s s' (z + e • GFrame.J (s' - s)) = 0 := by
    rw [hg, Dual.gap_eq hz, inner_J_self]
    ring
  have h2 : Closest (sites N P t) (z + e • GFrame.J (s' - s)) s := by
    refine (closest_iff hz.2.1.1).2 fun u hu ↦ ?_
    by_cases hs : u = s
    · rw [hs, gap, sub_self]
    by_cases hs' : u = s'
    · rw [hs', h1]
    · rw [hg]
      exact he (.inl ⟨u, hu, hs, hs'⟩)
  refine ⟨(mem_tri_iff h.orient).2 fun l ↦ ?_, h2, hz.2.2.1, fun u hu ↦ ?_⟩
  · have h3 := he (.inr l)
    have h4 := lam_line P l z (z + GFrame.J (s' - s)) e
    rw [add_sub_cancel_left] at h4
    rw [h4]
    exact h3
  · have h3 : dist (z + e • GFrame.J (s' - s)) s' = dist (z + e • GFrame.J (s' - s)) s :=
      (pow_left_inj₀ dist_nonneg dist_nonneg two_ne_zero).1 (sub_eq_zero.1 h1)
    rw [h3]
    exact h2.2 u hu

lemma conA_nonneg (h : Sited c N P t) {s s' z : ℝ²} (hz : z ∈ Dual N P t s s')
    (k : Con N P t s s') : 0 ≤ conA s s' z k := by
  rcases k with ⟨u, hu⟩ | l
  · exact (closest_iff hz.2.1.1).1 hz.2.1 u hu.1
  · exact (mem_tri_iff h.orient).1 hz.1 l

lemma vtx_of_gap {s s' z u : ℝ²} (hss : s ≠ s') (hz : z ∈ Dual N P t s s') (hu : u ∈ sites N P t)
    (h1 : u ≠ s) (h2 : u ≠ s') (h0 : gap s u z = 0) : Vtx N P t z s s' u := by
  have h3 : dist z u = dist z s :=
    (pow_left_inj₀ dist_nonneg dist_nonneg two_ne_zero).1 (sub_eq_zero.1 h0)
  exact ⟨hz.1, hz.2.1, hz.2.2, ⟨hu, fun v hv ↦ by rw [h3]; exact hz.2.1.2 v hv⟩, hss, h1.symm,
    h2.symm⟩

lemma sum_three (g : Fin 3 → ℝ) {l l' m : Fin 3} (h1 : l ≠ l') (h2 : m ≠ l) (h3 : m ≠ l') :
    ∑ i, g i = g l + g l' + g m := by
  have e : ({l, l', m} : Finset (Fin 3)) = Finset.univ := by
    revert l l' m
    decide
  rw [← e, Finset.sum_insert (by simp [h1, h2.symm]), Finset.sum_pair h3.symm, add_assoc]

/-- At most one of the conditions is an equality. -/
lemma conA_unique (h : Sited c N P t) {s s' z : ℝ²} (hss : s ≠ s') (hz : z ∈ Dual N P t s s')
    (k k' : Con N P t s s') (hk : conA s s' z k = 0) (hk' : conA s s' z k' = 0) : k = k' := by
  have hcp := h.pos
  rcases k with ⟨u, hu⟩ | l <;> rcases k' with ⟨u', hu'⟩ | l'
  · by_contra hne
    have hv := vtx_of_gap hss hz hu.1 hu.2.1 hu.2.2 hk
    have h1 := hv.gap_ge h hu'.1 hu'.2.1 hu'.2.2 fun e ↦ hne (by subst e; rfl)
    have h2 : gap s u' z = 0 := hk'
    linarith
  · exact absurd hk' ((vtx_of_gap hss hz hu.1 hu.2.1 hu.2.2 hk).lam_pos h l').ne'
  · exact absurd hk ((vtx_of_gap hss hz hu'.1 hu'.2.1 hu'.2.2 hk').lam_pos h l).ne'
  · by_contra hne
    have hll : l ≠ l' := fun e ↦ hne (by rw [e])
    -- the point is a corner
    have hc : ∃ m, z = P m := by
      have h1 : ∀ l l' : Fin 3, l ≠ l' → ∃ m, m ≠ l ∧ m ≠ l' ∧ ∀ k, k = l ∨ k = l' ∨ k = m := by
        decide
      obtain ⟨m, m1, m2, m3⟩ := h1 l l' hll
      refine ⟨m, ?_⟩
      have h2 : lam P l z = 0 := hk
      have h3 : lam P l' z = 0 := hk'
      have h4 := (sum_lam h.orient z).1
      have h5 := fun g ↦ sum_three g hll m1 m2
      rw [h5, h2, h3, zero_add, zero_add] at h4
      refine eq_of_lam h.orient fun k ↦ ?_
      rw [lam_vertex h.orient]
      rcases m3 k with rfl | rfl | rfl
      · rw [h2, ite_eq_right m1]
      · rw [h3, ite_eq_right m2]
      · rw [h4, ite_eq_left rfl]
    obtain ⟨m, hm⟩ := hc
    have hms : z ∈ sites N P t := by
      have e : ∀ m : Fin 3, m + 2 + 1 = m := by decide
      have h1 := sp_mem h (m + 2) (i := 0) (by omega)
      rwa [sp, h.zero, zero_smul, add_zero, e, ← hm] at h1
    have h1 := hz.2.1.2 z hms
    have h2 := hz.2.2.2 z hms
    rw [dist_self] at h1 h2
    exact hss ((dist_le_zero.1 h1).symm.trans (dist_le_zero.1 h2))

/-- The ends of the dual edges: the circumcenters, and the midpoints of the intervals. -/
def IsEnd (N : ℕ) (P : Fin 3 → ℝ²) (t : Fin 3 → ℕ → ℝ) (s s' z : ℝ²) : Prop :=
  (∃ u, Vtx N P t z s s' u) ∨ (z = midpoint ℝ s s' ∧ ∃ l, ∃ i ≤ N,
    (s = sp P t l i ∧ s' = sp P t l (i + 1)) ∨ (s = sp P t l (i + 1) ∧ s' = sp P t l i))

lemma eq_midpoint {p q z : ℝ²} (hz : z ∈ segment ℝ p q)
    (h : dist z p = dist z q) : z = midpoint ℝ p q := by
  rw [segment_eq_image_lineMap] at hz
  obtain ⟨τ, ⟨h0, h1⟩, rfl⟩ := hz
  rw [dist_lineMap_left, dist_lineMap_right, Real.norm_of_nonneg h0,
    Real.norm_of_nonneg (by linarith)] at h
  rcases eq_or_ne p q with rfl | hpq
  · simp
  · have h2 := mul_right_cancel₀ (dist_pos.2 hpq).ne' h
    rw [midpoint, invOf_eq_inv]
    congr 1
    linarith

/-- A point which is not an end can be moved in both directions. -/
lemma dual_both (h : Sited c N P t) {s s' z : ℝ²} (hss : s ≠ s') (hz : z ∈ Dual N P t s s')
    (hE : ¬ IsEnd N P t s s' z) : ∃ e : ℝ, 0 < e ∧ z + e • GFrame.J (s' - s) ∈ Dual N P t s s' ∧
      z + -e • GFrame.J (s' - s) ∈ Dual N P t s s' := by
  have := finite_con (N := N) (P := P) (t := t) s s'
  have hpos : ∀ k : Con N P t s s', 0 < conA s s' z k := fun k ↦ by
    refine lt_of_le_of_ne (conA_nonneg h hz k) fun h0 ↦ hE ?_
    rcases k with ⟨u, hu⟩ | l
    · exact .inl ⟨u, vtx_of_gap hss hz hu.1 hu.2.1 hu.2.2 h0.symm⟩
    · obtain ⟨i, hi, hseg, hcl⟩ := closest_side h hz.1 (h0.symm : lam P l z = 0)
      have hd : dist z s = dist z s' := le_antisymm (hz.2.1.2 _ hz.2.2.1) (hz.2.2.2 _ hz.2.1.1)
      rcases hcl _ hz.2.1 with a | a <;> rcases hcl _ hz.2.2 with b | b
      · exact absurd (a.trans b.symm) hss
      · rw [← a, ← b] at hseg
        exact .inr ⟨eq_midpoint hseg hd, l, i, hi, .inl ⟨a, b⟩⟩
      · rw [← a, ← b, segment_symm] at hseg
        exact .inr ⟨eq_midpoint hseg hd, l, i, hi, .inr ⟨a, b⟩⟩
      · exact absurd (a.trans b.symm) hss
  obtain ⟨e, he, H⟩ := exists_both (conB s s' z) hpos
  exact ⟨e, he, dual_move h hz fun k ↦ (H k).1, dual_move h hz fun k ↦ (H k).2⟩

lemma norm_J_pos {s s' : ℝ²} (hss : s ≠ s') : 0 < ⟪GFrame.J (s' - s), GFrame.J (s' - s)⟫ := by
  have h1 : ⟪GFrame.J (s' - s), GFrame.J (s' - s)⟫ = ⟪s' - s, s' - s⟫ := by
    rw [GFrame.inner_two, GFrame.inner_two]
    change -(s' - s) 1 * -(s' - s) 1 + (s' - s) 0 * (s' - s) 0 = _
    ring
  rw [h1, real_inner_self_eq_norm_sq]
  have := norm_pos_iff.2 (sub_ne_zero.2 hss.symm)
  positivity

/-- Two points of the bisector. -/
lemma sub_of_gap {s s' z z' : ℝ²} (hss : s ≠ s') (h : gap s s' z = 0) (h' : gap s s' z' = 0) :
    z' - z =
    (⟪z' - z, GFrame.J (s' - s)⟫ / ⟪GFrame.J (s' - s), GFrame.J (s' - s)⟫) • GFrame.J (s' - s) := by
  have h1 : ⟪z' - z, s' - s⟫ = 0 := by
    have := gap_add s s' z (z' - z)
    rw [add_sub_cancel, h, h'] at this
    linarith
  have h2 := norm_J_pos hss
  obtain ⟨v, hv⟩ : ∃ v, v = z' - z := ⟨_, rfl⟩
  obtain ⟨d, hd⟩ : ∃ d, d = s' - s := ⟨_, rfl⟩
  rw [← hv, ← hd] at h1 ⊢
  rw [← hd] at h2
  rw [GFrame.inner_two] at h1 h2 ⊢
  rw [GFrame.inner_two]
  have e0 : GFrame.J d 0 = -d 1 := rfl
  have e1 : GFrame.J d 1 = d 0 := rfl
  rw [e0, e1] at h2 ⊢
  ext i
  revert i
  refine Fin.forall_fin_two.2 ⟨?_, ?_⟩
  · change v 0 = _ * -d 1
    rw [div_mul_eq_mul_div, eq_div_iff h2.ne']
    linear_combination d 0 * h1
  · change v 1 = _ * d 0
    rw [div_mul_eq_mul_div, eq_div_iff h2.ne']
    linear_combination d 1 * h1

lemma gap_line (s u z z' : ℝ²) (τ : ℝ) :
    gap s u (z + τ • (z' - z)) = (1 - τ) * gap s u z + τ * gap s u z' := by
  have h := gap_add s u z (z' - z)
  rw [add_sub_cancel] at h
  rw [gap_add, real_inner_smul_left, h]
  ring

lemma convex_closest {s : ℝ²} (hs : s ∈ sites N P t) :
    Convex ℝ {z | Closest (sites N P t) z s} := by
  intro z hz z' hz' a b ha hb hab
  have e : a • z + b • z' = z + b • (z' - z) := by
    rw [show a = 1 - b by linarith]
    module
  rw [mem_ofPred_eq, e]
  refine (closest_iff hs).2 fun u hu ↦ ?_
  rw [gap_line, show 1 - b = a by linarith]
  have h1 := (closest_iff hs).1 hz u hu
  have h2 := (closest_iff hs).1 hz' u hu
  positivity

lemma isClosed_closest (s : ℝ²) : IsClosed {z | Closest (sites N P t) z s} := by
  have e : {z | Closest (sites N P t) z s} =
      {z | s ∈ sites N P t} ∩ ⋂ u ∈ sites N P t, {z | dist z s ≤ dist z u} := by
    ext z
    simp [Closest]
  rw [e]
  refine isClosed_const.inter (isClosed_biInter fun u _ ↦ ?_)
  exact isClosed_le (by fun_prop) (by fun_prop)

/-- **The dual edges.** If `Dual N P t s s'` is not empty it is a nontrivial segment between two
ends. -/
theorem dual_segment (h : Sited c N P t) {s s' : ℝ²}
    (hss : s ≠ s') (hne : (Dual N P t s s').Nonempty) : ∃ z₁ z₂,
    z₁ ≠ z₂ ∧ Dual N P t s s' = segment ℝ z₁ z₂ ∧ IsEnd N P t s s' z₁ ∧ IsEnd N P t s s' z₂ := by
  obtain ⟨j, hj⟩ : ∃ j, j = GFrame.J (s' - s) := ⟨_, rfl⟩
  have hj0 : 0 < ⟪j, j⟫ := hj ▸ norm_J_pos hss
  have hK : IsCompact (Dual N P t s s') := by
    have h1 : IsCompact (tri P) := (finite_range P).isCompact_convexHull ℝ
    exact h1.inter_right ((isClosed_closest s).inter (isClosed_closest s'))
  have hcont : Continuous fun z : ℝ² ↦ ⟪z, j⟫ := by fun_prop
  obtain ⟨z₁, hz₁, m1⟩ := hK.exists_isMinOn hne hcont.continuousOn
  obtain ⟨z₂, hz₂, m2⟩ := hK.exists_isMaxOn hne hcont.continuousOn
  have m1 : ∀ z ∈ Dual N P t s s', ⟪z₁, j⟫ ≤ ⟪z, j⟫ := fun z hz ↦ m1 hz
  have m2 : ∀ z ∈ Dual N P t s s', ⟪z, j⟫ ≤ ⟪z₂, j⟫ := fun z hz ↦ m2 hz
  have val : ∀ (z : ℝ²) (e : ℝ), ⟪z + e • j, j⟫ = ⟪z, j⟫ + e * ⟪j, j⟫ := fun z e ↦ by
    rw [inner_add_left, real_inner_smul_left]
  have hlt : ⟪z₁, j⟫ < ⟪z₂, j⟫ := by
    have := finite_con (N := N) (P := P) (t := t) s s'
    obtain ⟨e, he, H⟩ :=
      exists_direction (b := conB s s' z₁) (conA_nonneg h hz₁) (conA_unique h hss hz₁)
    have h1 := dual_move h hz₁ H
    rw [← hj] at h1
    have h2 := m1 _ h1
    have h3 := m2 _ h1
    rw [val] at h2 h3
    have h4 : 0 < e * ⟪j, j⟫ := lt_of_le_of_ne (by linarith) (mul_ne_zero he hj0.ne').symm
    linarith
  refine ⟨z₁, z₂, fun e ↦ by rw [e] at hlt; exact lt_irrefl _ hlt,
    Subset.antisymm (fun z hz ↦ ?_) ?_, ?_, ?_⟩
  · have a1 := sub_of_gap hss (Dual.gap_eq hz₁) (Dual.gap_eq hz)
    have a2 := sub_of_gap hss (Dual.gap_eq hz₁) (Dual.gap_eq hz₂)
    rw [← hj, inner_sub_left] at a1 a2
    have b1 := m1 z hz
    have b2 := m2 z hz
    rw [segment_eq_image']
    refine ⟨(⟪z, j⟫ - ⟪z₁, j⟫) / (⟪z₂, j⟫ - ⟪z₁, j⟫), ⟨div_nonneg (by linarith) (by linarith),
      (div_le_one (by linarith)).2 (by linarith)⟩, ?_⟩
    dsimp only
    rw [a2, smul_smul, ← eq_sub_iff_add_eq', a1]
    congr 1
    have : ⟪z₂, j⟫ - ⟪z₁, j⟫ ≠ 0 := by linarith
    field_simp
  · exact ((convex_convexHull ℝ _).inter ((convex_closest hz₁.2.1.1).inter
      (convex_closest hz₁.2.2.1))).segment_subset hz₁ hz₂
  · by_contra hE
    obtain ⟨e, he, -, h1⟩ := dual_both h hss hz₁ hE
    rw [← hj] at h1
    have h2 := m1 _ h1
    rw [val] at h2
    have := mul_pos he hj0
    linarith
  · by_contra hE
    obtain ⟨e, he, h1, -⟩ := dual_both h hss hz₂ hE
    rw [← hj] at h1
    have h2 := m2 _ h1
    rw [val] at h2
    have := mul_pos he hj0
    linarith

/-- **The length of the dual edges is bounded from below.** -/
theorem dual_length (h : Sited c N P t) {s s' z₁ z₂ : ℝ²} (hss : s ≠ s') (hz : z₁ ≠ z₂)
    (h₁ : z₁ ∈ Dual N P t s s') (e₁ : IsEnd N P t s s' z₁)
    (e₂ : IsEnd N P t s s' z₂) {D : ℝ} (hD : ∀ x ∈ tri P, ∀ y ∈ tri P, dist x y ≤ D) :
    c ≤ 2 * D * dist z₁ z₂ := by
  -- a site whose gap vanishes at one end and is at least `c` at the other one
  have key :
      ∀ z z' u, u ∈ sites N P t → gap s u z = 0 → c ≤ gap s u z' → c ≤ 2 * D * dist z z' := by
    intro z z' u hu h0 hc
    have a1 := gap_add s u z (z' - z)
    rw [add_sub_cancel, h0] at a1
    have a2 := abs_le.1 (abs_real_inner_le_norm (z' - z) (u - s))
    have a3 : ‖u - s‖ ≤ D := by
      rw [← dist_eq_norm]
      exact hD _ (sites_subset h hu) _ (sites_subset h h₁.2.1.1)
    have a4 : ‖z' - z‖ * ‖u - s‖ ≤ ‖z' - z‖ * D := by gcongr
    rw [dist_comm, dist_eq_norm]
    linarith [a2.1]
  -- a circumcenter and a midpoint
  have mid : ∀ z z' u, Vtx N P t z s s' u → (z' = midpoint ℝ s s' ∧ ∃ l, ∃ i ≤ N,
      (s = sp P t l i ∧ s' = sp P t l (i + 1)) ∨ (s = sp P t l (i + 1) ∧ s' = sp P t l i)) →
      c ≤ 2 * D * dist z z' := by
    rintro z z' u hv ⟨rfl, l, i, hi, hs⟩
    refine key _ _ u hv.c₃.1 hv.gap_eq.2 ?_
    have a1 : c ≤ ⟪u - s, u - s'⟫ := by
      rcases hs with ⟨a, b⟩ | ⟨a, b⟩
      · rw [a, b]
        exact h.inner_ge hi hv.c₃.1 (a ▸ hv.n₁₃.symm) (b ▸ hv.n₂₃.symm)
      · rw [a, b, real_inner_comm]
        exact h.inner_ge hi hv.c₃.1 (b ▸ hv.n₂₃.symm) (a ▸ hv.n₁₃.symm)
    refine a1.trans (le_of_eq ?_)
    rw [gap, dist_sq_two, dist_sq_two, GFrame.inner_two, midpoint_eq_smul_add, invOf_eq_inv]
    simp only [PiLp.sub_apply, PiLp.smul_apply, PiLp.add_apply, smul_eq_mul]
    ring
  rcases e₁ with ⟨u₁, v₁⟩ | e₁ <;> rcases e₂ with ⟨u₂, v₂⟩ | e₂
  · by_cases hu : u₂ = u₁
    · -- three sites determine the circumcenter
      exfalso
      subst hu
      have a1 := sub_of_gap hss v₁.gap_eq.1 v₂.gap_eq.1
      have a2 := gap_add s u₂ z₁ (z₂ - z₁)
      rw [add_sub_cancel, v₁.gap_eq.2, v₂.gap_eq.2] at a2
      have a3 : ⟪z₂ - z₁, u₂ - s⟫ = 0 := by linarith
      rw [a1, real_inner_smul_left] at a3
      have a4 : ⟪GFrame.J (s' - s), u₂ - s⟫ = 0 := by
        refine (mul_eq_zero.1 a3).resolve_left fun h0 ↦ hz ?_
        rw [h0, zero_smul] at a1
        exact (sub_eq_zero.1 a1).symm
      have a5 : ori (s 0) (s 1) (s' 0) (s' 1) (u₂ 0) (u₂ 1) = 0 := by
        rw [GFrame.inner_two] at a4
        change -(s' 1 - s 1) * (u₂ 0 - s 0) + (s' 0 - s 0) * (u₂ 1 - s 1) = 0 at a4
        rw [ori]
        linarith
      have d1 : dist z₁ s' = dist z₁ s := le_antisymm (v₁.c₂.2 _ v₁.c₁.1) (v₁.c₁.2 _ v₁.c₂.1)
      have d2 : dist z₁ u₂ = dist z₁ s := le_antisymm (v₁.c₃.2 _ v₁.c₁.1) (v₁.c₁.2 _ v₁.c₃.1)
      rcases eq_of_collinear a5 d1 d2 with e | e | e
      exacts [hss e.symm, v₁.n₁₃ e.symm, v₁.n₂₃ e]
    · rw [dist_comm]
      exact key z₂ z₁ u₂ v₂.c₃.1 v₂.gap_eq.2 (v₁.gap_ge h v₂.c₃.1 v₂.n₁₃.symm v₂.n₂₃.symm hu)
  · exact mid _ _ _ v₁ e₂
  · rw [dist_comm]
    exact mid _ _ _ v₂ e₁
  · exact absurd (e₁.1.trans e₂.1.symm) hz

/-- **The intervals between adjacent sites are edges.** -/
theorem dual_interval (h : Sited c N P t) {l : Fin 3} {i : ℕ} (hi : i ≤ N) :
    midpoint ℝ (sp P t l i) (sp P t l (i + 1)) ∈ Dual N P t (sp P t l i) (sp P t l (i + 1)) := by
  have m1 := sp_mem h l (by omega : i ≤ N + 1)
  have m2 := sp_mem h l (by omega : i + 1 ≤ N + 1)
  have hseg := midpoint_mem_segment (𝕜 := ℝ) (sp P t l i) (sp P t l (i + 1))
  have hd : dist (midpoint ℝ (sp P t l i) (sp P t l (i + 1))) (sp P t l i) =
      dist (midpoint ℝ (sp P t l i) (sp P t l (i + 1))) (sp P t l (i + 1)) := by
    rw [dist_midpoint_left, dist_midpoint_right]
  have hcl : ∀ u ∈ sites N P t, dist (midpoint ℝ (sp P t l i) (sp P t l (i + 1))) (sp P t l i) ≤
      dist (midpoint ℝ (sp P t l i) (sp P t l (i + 1))) u := fun u hu ↦ by
    by_cases h1 : u = sp P t l i
    · rw [h1]
    by_cases h2 : u = sp P t l (i + 1)
    · rw [h2, hd]
    · have h3 := min_dist_lt hseg (h.pos.trans_le (h.inner_ge hi hu h1 h2))
      rw [← hd, min_self] at h3
      exact h3.le
  exact ⟨(convex_convexHull ℝ _).segment_subset (sites_subset h m1) (sites_subset h m2) hseg,
    ⟨m1, hcl⟩, m2, fun u hu ↦ hd ▸ hcl u hu⟩

end

end Confinement
