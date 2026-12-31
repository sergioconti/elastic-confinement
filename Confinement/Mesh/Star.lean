/-
Copyright (c) 2026 Sergio Conti, Francesco Maggi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sergio Conti, Francesco Maggi
-/
import Confinement.Mesh.Edges

/-!
# Subdivision of the triangles

[CM], Section 4.2, first step of the subdivision. A triangle `P` with an interior point `c` and one
point `M l` in the interior of each side is divided into six small triangles, with the vertices
`P k`, `M l`, `c`. If this is done for two triangles which meet in a common face, with the same
point on a common side, then the small triangles also meet in common faces.
-/

open Set

namespace Confinement

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)

lemma lam_comb (P Q : Fin 3 → ℝ²) {w : Fin 3 → ℝ} (hw : ∑ k, w k = 1) (l : Fin 3) :
    lam P l (∑ k, w k • Q k) = ∑ k, w k * lam P l (Q k) := by
  rw [lam, orient_sum _ _ _ hw, Finset.sum_div]
  exact Finset.sum_congr rfl fun k _ ↦ by rw [lam]; ring

/-- Two points with the same coordinates are equal. -/
lemma eq_of_lam {P : Fin 3 → ℝ²} (hP : orient (P 0) (P 1) (P 2) ≠ 0) {z z' : ℝ²}
    (h : ∀ l, lam P l z = lam P l z') : z = z' := by
  rw [← (sum_lam hP z).2, ← (sum_lam hP z').2]
  exact Finset.sum_congr rfl fun l _ ↦ by rw [h l]

/-- The determinant of the coordinates. -/
lemma orient_lam {P : Fin 3 → ℝ²} (hP : orient (P 0) (P 1) (P 2) ≠ 0) (x y z : ℝ²) :
    orient x y z = orient (P 0) (P 1) (P 2) *
      (lam P 0 x * (lam P 1 y * lam P 2 z - lam P 2 y * lam P 1 z) -
        lam P 1 x * (lam P 0 y * lam P 2 z - lam P 2 y * lam P 0 z) +
        lam P 2 x * (lam P 0 y * lam P 1 z - lam P 1 y * lam P 0 z)) := by
  have key : ∀ x : ℝ², lam P 0 x = 1 - lam P 1 x - lam P 2 x ∧ ∀ i, x i =
      P 0 i + lam P 1 x * (P 1 i - P 0 i) + lam P 2 x * (P 2 i - P 0 i) := fun x ↦ by
    obtain ⟨h1, h2⟩ := sum_lam hP x
    rw [Fin.sum_univ_three] at h1 h2
    have h3 : lam P 0 x = 1 - lam P 1 x - lam P 2 x := by linarith
    refine ⟨h3, fun i ↦ ?_⟩
    have h4 := congrArg (fun v : ℝ² ↦ v i) h2
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] at h4
    rw [← h4, h3]
    ring
  obtain ⟨x0, x1⟩ := key x
  obtain ⟨y0, y1⟩ := key y
  obtain ⟨z0, z1⟩ := key z
  rw [x0, y0, z0]
  generalize lam P 1 x = a at *
  generalize lam P 2 x = b at *
  generalize lam P 1 y = a' at *
  generalize lam P 2 y = b' at *
  generalize lam P 1 z = a'' at *
  generalize lam P 2 z = b'' at *
  simp only [orient, x1, y1, z1]
  ring

/-- The small triangle with vertices `P k`, `M l`, `c`. -/
def sm (P : Fin 3 → ℝ²) (c : ℝ²) (M : Fin 3 → ℝ²) (l k : Fin 3) : Fin 3 → ℝ² := ![P k, M l, c]

/-- The point `c` is in the interior of `P`, and `M l` in the interior of the side opposite to
`P l`. -/
structure Star (P : Fin 3 → ℝ²) (c : ℝ²) (M : Fin 3 → ℝ²) : Prop where
  pos : orient (P 0) (P 1) (P 2) ≠ 0
  c_pos : ∀ k, 0 < lam P k c
  M_zero : ∀ l, lam P l (M l) = 0
  M_pos : ∀ l k, k ≠ l → 0 < lam P k (M l)

namespace Star

variable {P : Fin 3 → ℝ²} {c : ℝ²} {M : Fin 3 → ℝ²}

lemma M_nonneg (h : Star P c M) (l k : Fin 3) : 0 ≤ lam P k (M l) := by
  by_cases hk : k = l
  · rw [hk, h.M_zero]
  · exact (h.M_pos l k hk).le

lemma M_lt (h : Star P c M) (l k : Fin 3) : lam P k (M l) < 1 := by
  have h1 := (sum_lam h.pos (M l)).1
  rw [Fin.sum_univ_three] at h1
  have h0 := h.M_nonneg l
  have e : ∀ l k : Fin 3, ∃ j, j ≠ l ∧ j ≠ k := by decide
  obtain ⟨j, j1, j2⟩ := e l k
  have h2 := h.M_pos l j j1
  have h3 : ∀ j k : Fin 3, j ≠ k → lam P j (M l) + lam P k (M l) ≤
      lam P 0 (M l) + lam P 1 (M l) + lam P 2 (M l) := by
    intro j k hjk
    fin_cases j <;> fin_cases k <;> try exact absurd rfl hjk
    all_goals
      simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk]
      linarith [h0 0, h0 1, h0 2]
  linarith [h3 j k j2]

lemma c_lt (h : Star P c M) (k : Fin 3) : lam P k c < 1 := by
  have h1 := (sum_lam h.pos c).1
  rw [Fin.sum_univ_three] at h1
  have h0 := h.c_pos
  have := h0 0
  have := h0 1
  have := h0 2
  fin_cases k <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] <;> linarith

/-- The coordinates of a point in a small triangle. -/
lemma mem_sm (h : Star P c M) {l k : Fin 3} {z : ℝ²} (hz : z ∈ tri (sm P c M l k)) :
    ∃ a b d : ℝ, 0 ≤ a ∧ 0 ≤ b ∧ 0 ≤ d ∧ a + b + d = 1 ∧
      ∀ j, lam P j z = a * (if k = j then 1 else 0) + b * lam P j (M l) + d * lam P j c := by
  obtain ⟨w, w0, w1, rfl⟩ := mem_tri.1 hz
  refine ⟨w 0, w 1, w 2, w0 0, w0 1, w0 2, by rw [← w1, Fin.sum_univ_three], fun j ↦ ?_⟩
  rw [lam_comb _ _ w1, Fin.sum_univ_three]
  change w 0 * lam P j (P k) + w 1 * lam P j (M l) + w 2 * lam P j c = _
  rw [lam_vertex h.pos]

lemma subset (h : Star P c M) (l k : Fin 3) : tri (sm P c M l k) ⊆ tri P := by
  intro z hz
  obtain ⟨a, b, d, ha, hb, hd, -, e⟩ := h.mem_sm hz
  refine (mem_tri_iff h.pos).2 fun j ↦ ?_
  rw [e]
  have h1 := h.M_nonneg l j
  have h2 := (h.c_pos j).le
  have h3 : (0 : ℝ) ≤ if k = j then 1 else 0 := by split_ifs <;> norm_num
  positivity

lemma orient_sm (h : Star P c M) {l k : Fin 3} (hk : k ≠ l) :
    orient (sm P c M l k 0) (sm P c M l k 1) (sm P c M l k 2) ≠ 0 := by
  change orient (P k) (M l) c ≠ 0
  rw [orient_lam h.pos]
  refine mul_ne_zero h.pos ?_
  simp only [lam_vertex h.pos]
  have hc := h.c_pos
  suffices H : ∀ l k : Fin 3, k ≠ l → lam P l (M l) = 0 → (∀ k, k ≠ l → 0 < lam P k (M l)) →
      (if k = 0 then (1 : ℝ) else 0) * (lam P 1 (M l) * lam P 2 c - lam P 2 (M l) * lam P 1 c) -
        (if k = 1 then 1 else 0) * (lam P 0 (M l) * lam P 2 c - lam P 2 (M l) * lam P 0 c) +
        (if k = 2 then 1 else 0) * (lam P 0 (M l) * lam P 1 c - lam P 1 (M l) * lam P 0 c) ≠ 0 from
    H l k hk (h.M_zero l) (h.M_pos l)
  intro l k
  fin_cases l <;> fin_cases k <;> intro hk hM hMp <;> try exact absurd rfl hk
  · change lam P 0 (M 0) = 0 at hM
    have h2 : 0 < lam P 2 (M 0) := hMp 2 (by decide)
    simpa [hM] using ⟨h2.ne', (hc 0).ne'⟩
  · change lam P 0 (M 0) = 0 at hM
    have h2 : 0 < lam P 1 (M 0) := hMp 1 (by decide)
    simpa [hM] using ⟨h2.ne', (hc 0).ne'⟩
  · change lam P 1 (M 1) = 0 at hM
    have h2 : 0 < lam P 2 (M 1) := hMp 2 (by decide)
    simpa [hM] using ⟨h2.ne', (hc 1).ne'⟩
  · change lam P 1 (M 1) = 0 at hM
    have h2 : 0 < lam P 0 (M 1) := hMp 0 (by decide)
    simpa [hM] using ⟨h2.ne', (hc 1).ne'⟩
  · change lam P 2 (M 2) = 0 at hM
    have h2 : 0 < lam P 1 (M 2) := hMp 1 (by decide)
    simpa [hM] using ⟨h2.ne', (hc 2).ne'⟩
  · change lam P 2 (M 2) = 0 at hM
    have h2 : 0 < lam P 0 (M 2) := hMp 0 (by decide)
    simpa [hM] using ⟨h2.ne', (hc 2).ne'⟩

/-- **The small triangles cover the triangle.** -/
theorem cover (h : Star P c M) {z : ℝ²}
    (hz : z ∈ tri P) : ∃ l k, k ≠ l ∧ z ∈ tri (sm P c M l k) := by
  have hz0 := (mem_tri_iff h.pos).1 hz
  obtain ⟨l, hl⟩ : ∃ l, ∀ k, lam P l z / lam P l c ≤ lam P k z / lam P k c :=
    Finite.exists_min fun l ↦ lam P l z / lam P l c
  set μ := lam P l z / lam P l c with hμ
  have hμ0 : 0 ≤ μ := div_nonneg (hz0 l) (h.c_pos l).le
  have hr : ∀ k, 0 ≤ lam P k z - μ * lam P k c := fun k ↦ by
    have := (le_div_iff₀ (h.c_pos k)).1 (hl k)
    linarith
  have hrl : lam P l z - μ * lam P l c = 0 := by
    rw [hμ, div_mul_cancel₀ _ (h.c_pos l).ne', sub_self]
  -- the end point `k` such that the rest is between `P k` and `M l`
  have key : ∀ k k' : Fin 3, k ≠ l → k' ≠ l → k ≠ k' →
      (lam P k' z - μ * lam P k' c) * lam P k (M l) ≤ (lam P k z - μ * lam P k c) * lam P k' (M l) →
      z ∈ tri (sm P c M l k) := by
    intro k k' h1 h2 h3 hle
    have p := h.M_pos l k' h2
    have e3 : ∀ f : Fin 3 → ℝ, f 0 + f 1 + f 2 = f l + f k + f k' := by
      intro f
      have : ∀ l k k' : Fin 3, k ≠ l → k' ≠ l → k ≠ k' → f 0 + f 1 + f 2 = f l + f k + f k' := by
        intro l k k' h1 h2 h3
        fin_cases l <;> fin_cases k <;> fin_cases k' <;>
          try first | exact absurd rfl h1 | exact absurd rfl h2 | exact absurd rfl h3
        all_goals
          first | rfl | (simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk]; ring)
      exact this l k k' h1 h2 h3
    have cs : ∀ j, j = l ∨ j = k ∨ j = k' := by
      have : ∀ l k k' : Fin 3, k ≠ l → k' ≠ l → k ≠ k' → ∀ j, j = l ∨ j = k ∨ j = k' := by decide
      exact this l k k' h1 h2 h3
    obtain ⟨b, hb⟩ : ∃ b, b = (lam P k' z - μ * lam P k' c) / lam P k' (M l) := ⟨_, rfl⟩
    have hb0 : 0 ≤ b := hb ▸ div_nonneg (hr k') p.le
    have hb1 : b * lam P k' (M l) = lam P k' z - μ * lam P k' c := by
      rw [hb, div_mul_cancel₀ _ p.ne']
    obtain ⟨a, ha⟩ : ∃ a, a = lam P k z - μ * lam P k c - b * lam P k (M l) := ⟨_, rfl⟩
    have ha0 : 0 ≤ a := by
      have h4 : b * lam P k (M l) ≤ lam P k z - μ * lam P k c := by
        rw [hb, div_mul_eq_mul_div, div_le_iff₀ p]
        exact hle
      linarith
    have s1 := (sum_lam h.pos z).1
    have s2 := (sum_lam h.pos (M l)).1
    have s3 := (sum_lam h.pos c).1
    rw [Fin.sum_univ_three, e3 fun j ↦ lam P j _] at s1 s2 s3
    have hsum : a + b + μ = 1 := by
      have hz := h.M_zero l
      have h5 : b * (lam P l (M l) + lam P k (M l) + lam P k' (M l)) = b := by rw [s2, mul_one]
      have h6 : μ * (lam P l c + lam P k c + lam P k' c) = μ := by rw [s3, mul_one]
      rw [hz] at h5
      linarith
    have hw : ∑ i, ![a, b, μ] i = 1 := by
      rw [Fin.sum_univ_three]
      exact hsum
    refine mem_tri.2 ⟨![a, b, μ], fun i ↦ ?_, hw, eq_of_lam h.pos fun j ↦ ?_⟩
    · fin_cases i
      exacts [ha0, hb0, hμ0]
    · rw [lam_comb _ _ hw, Fin.sum_univ_three]
      change a * lam P j (P k) + b * lam P j (M l) + μ * lam P j c = _
      rw [lam_vertex h.pos]
      rcases cs j with rfl | rfl | rfl
      · rw [ite_eq_right h1, h.M_zero]
        linarith
      · rw [ite_eq_left rfl]
        linarith
      · rw [ite_eq_right h3]
        linarith
  have e : ∀ l : Fin 3, ∃ k k', k ≠ l ∧ k' ≠ l ∧ k ≠ k' := by decide
  obtain ⟨k, k', h1, h2, h3⟩ := e l
  rcases le_total ((lam P k' z - μ * lam P k' c) * lam P k (M l))
    ((lam P k z - μ * lam P k c) * lam P k' (M l)) with h4 | h4
  · exact ⟨l, k, h1, key k k' h1 h2 h3 h4⟩
  · exact ⟨l, k', h2, key k' k h2 h1 h3.symm h4⟩

end Star

/-- Separation by an affine function. -/
lemma inter_subset_of_fun {P Q R : Fin 3 → ℝ²} (α : Fin 3 → ℝ)
    (h1 : ∀ k, 0 ≤ ∑ i, α i * lam R i (P k)) (h2 : ∀ k, ∑ i, α i * lam R i (Q k) ≤ 0)
    (h3 : ∀ k, ∑ i, α i * lam R i (P k) = 0 → P k ∈ range Q) :
    tri P ∩ tri Q ⊆ convexHull ℝ (range P ∩ range Q) := by
  have lin : ∀ (S : Fin 3 → ℝ²) (w : Fin 3 → ℝ), ∑ k, w k = 1 →
      ∑ i, α i * lam R i (∑ k, w k • S k) = ∑ k, w k * ∑ i, α i * lam R i (S k) := fun S w hw ↦ by
    simp only [lam_comb R S hw, Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun i _ ↦ by ring
  rintro z ⟨hP, hQ⟩
  obtain ⟨w, w0, w1, rfl⟩ := mem_tri.1 hP
  obtain ⟨v, v0, v1, hv⟩ := mem_tri.1 hQ
  have h0 : ∑ i, α i * lam R i (∑ k, w k • P k) = 0 := by
    refine le_antisymm ?_ ?_
    · rw [← hv, lin Q v v1]
      exact Finset.sum_nonpos fun k _ ↦ mul_nonpos_of_nonneg_of_nonpos (v0 k) (h2 k)
    · rw [lin P w w1]
      exact Finset.sum_nonneg fun k _ ↦ mul_nonneg (w0 k) (h1 k)
  rw [lin P w w1, Finset.sum_eq_zero_iff_of_nonneg fun k _ ↦ mul_nonneg (w0 k) (h1 k)] at h0
  have h4 : ∑ k, w k • P k = ∑ k ∈ Finset.univ.filter (fun k ↦ w k ≠ 0), w k • P k := by
    refine (Finset.sum_filter_of_ne (p := fun k ↦ w k ≠ 0) fun k _ hk hw ↦ hk ?_).symm
    rw [hw, zero_smul]
  rw [h4]
  refine (convex_convexHull ℝ _).sum_mem (fun k _ ↦ w0 k) ?_ fun k hk ↦ subset_convexHull ℝ _
    ⟨mem_range_self k, h3 k ((mul_eq_zero.1 (h0 k (Finset.mem_univ k))).resolve_left
      (Finset.mem_filter.1 hk).2)⟩
  rw [Finset.sum_filter_ne_zero, w1]

namespace Star

variable {P : Fin 3 → ℝ²} {c : ℝ²} {M : Fin 3 → ℝ²}

lemma sm_mem (l k : Fin 3) : P k ∈ range (sm P c M l k) ∧ M l ∈ range (sm P c M l k) ∧
    c ∈ range (sm P c M l k) := ⟨⟨0, rfl⟩, ⟨1, rfl⟩, ⟨2, rfl⟩⟩

lemma conform_edge (h : Star P c M) {l k k' : Fin 3} (hk : k ≠ l) (hk' : k' ≠ l) (hkk : k ≠ k') :
    tri (sm P c M l k) ∩ tri (sm P c M l k') ⊆
      convexHull ℝ (range (sm P c M l k) ∩ range (sm P c M l k')) := by
  have e3 : ∀ f : Fin 3 → ℝ, ∑ i, f i = f l + f k + f k' := by
    intro f
    rw [Fin.sum_univ_three]
    revert hk hk' hkk
    fin_cases l <;> fin_cases k <;> fin_cases k' <;> intro h1 h2 h3 <;>
      try first | exact absurd rfl h1 | exact absurd rfl h2 | exact absurd rfl h3
    all_goals
      first | rfl | (simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk]; ring)
  have hc := h.c_pos
  have p := h.M_pos l k hk
  have p' := h.M_pos l k' hk'
  have p0 := h.M_zero l
  set α : Fin 3 → ℝ := fun i ↦ if i = l then lam P k' c * lam P k (M l) - lam P k c * lam P k' (M l)
    else if i = k then lam P l c * lam P k' (M l) else -(lam P l c * lam P k (M l)) with hα
  have α1 : α l = lam P k' c * lam P k (M l) - lam P k c * lam P k' (M l) := by simp [hα]
  have α2 : α k = lam P l c * lam P k' (M l) := by simp [hα, hk]
  have α3 : α k' = -(lam P l c * lam P k (M l)) := by simp [hα, hk', hkk.symm]
  have f : ∀ z, ∑ i, α i * lam P i z = α l * lam P l z + α k * lam P k z + α k' * lam P k' z :=
    fun z ↦ e3 fun i ↦ α i * lam P i z
  have fM : ∑ i, α i * lam P i (M l) = 0 := by
    rw [f, α1, α2, α3, p0]
    ring
  have fc : ∑ i, α i * lam P i c = 0 := by
    rw [f, α1, α2, α3]
    ring
  have fk : 0 < ∑ i, α i * lam P i (P k) := by
    rw [f, α2, lam_vertex h.pos, lam_vertex h.pos, lam_vertex h.pos, ite_eq_right hk,
      ite_eq_left rfl, ite_eq_right hkk]
    have := mul_pos (hc l) p'
    linarith
  have fk' : ∑ i, α i * lam P i (P k') < 0 := by
    rw [f, α3, lam_vertex h.pos, lam_vertex h.pos, lam_vertex h.pos, ite_eq_right hk',
      ite_eq_right hkk.symm, ite_eq_left rfl]
    have := mul_pos (hc l) p
    linarith
  refine inter_subset_of_fun (R := P) α ?_ ?_ ?_
  · intro i
    fin_cases i
    exacts [fk.le, fM.ge, fc.ge]
  · intro i
    fin_cases i
    exacts [fk'.le, fM.le, fc.le]
  · intro i
    fin_cases i
    exacts [fun h0 ↦ absurd h0 fk.ne', fun _ ↦ (sm_mem l k').2.1, fun _ ↦ (sm_mem l k').2.2]

lemma conform_sector (h : Star P c M) {l l' k k' : Fin 3} (hl : l ≠ l') (hk : k ≠ l) (hk' : k' ≠ l')
    (hkk : k = l' ∨ k = k') :
    tri (sm P c M l k) ∩ tri (sm P c M l' k') ⊆
      convexHull ℝ (range (sm P c M l k) ∩ range (sm P c M l' k')) := by
  have hc := h.c_pos
  set α : Fin 3 → ℝ :=
    fun i ↦ if i = l' then lam P l c else if i = l then -lam P l' c else 0 with hα
  have f : ∀ z, ∑ i, α i * lam P i z = lam P l c * lam P l' z - lam P l' c * lam P l z := fun z ↦ by
    have e : ∀ i, α i * lam P i z = (if i = l' then lam P l c * lam P l' z else 0) +
        if i = l then -(lam P l' c * lam P l z) else 0 := fun i ↦ by
      rw [hα]
      dsimp only
      split_ifs with h1 h2 h3
      · exact absurd (h2.symm.trans h1) hl
      · rw [h1, add_zero]
      · rw [h3]
        ring
      · ring
    simp only [e, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    ring
  have fc : ∑ i, α i * lam P i c = 0 := by
    rw [f]
    ring
  have fM : 0 < ∑ i, α i * lam P i (M l) := by
    rw [f, h.M_zero, mul_zero, sub_zero]
    exact mul_pos (hc l) (h.M_pos l l' hl.symm)
  have fM' : ∑ i, α i * lam P i (M l') < 0 := by
    rw [f, h.M_zero, mul_zero, zero_sub, neg_neg_iff_pos]
    exact mul_pos (hc l') (h.M_pos l' l hl)
  have fk : 0 ≤ ∑ i, α i * lam P i (P k) := by
    rw [f, lam_vertex h.pos, lam_vertex h.pos, ite_eq_right hk, mul_zero, sub_zero]
    refine mul_nonneg (hc l).le ?_
    split_ifs <;> norm_num
  have fk' : ∑ i, α i * lam P i (P k') ≤ 0 := by
    rw [f, lam_vertex h.pos, lam_vertex h.pos, ite_eq_right hk', mul_zero, zero_sub, neg_nonpos]
    refine mul_nonneg (hc l').le ?_
    split_ifs <;> norm_num
  refine inter_subset_of_fun (R := P) α ?_ ?_ ?_
  · intro i
    fin_cases i
    exacts [fk, fM.le, fc.ge]
  · intro i
    fin_cases i
    exacts [fk', fM'.le, fc.le]
  · intro i
    fin_cases i
    · intro h0
      change ∑ i, α i * lam P i (P k) = 0 at h0
      change P k ∈ range (sm P c M l' k')
      rcases hkk with h1 | h1
      · rw [f, lam_vertex h.pos, lam_vertex h.pos, ite_eq_right hk, ite_eq_left h1] at h0
        linarith [hc l]
      · rw [h1]
        exact (sm_mem l' k').1
    · exact fun h0 ↦ absurd h0 fM.ne'
    · exact fun _ ↦ (sm_mem l' k').2.2

/-- **Conformity in one triangle.** -/
theorem conform (h : Star P c M) {l l' k k' : Fin 3} (hk : k ≠ l) (hk' : k' ≠ l')
    (hne : ¬ (l = l' ∧ k = k')) :
    tri (sm P c M l k) ∩ tri (sm P c M l' k') ⊆
      convexHull ℝ (range (sm P c M l k) ∩ range (sm P c M l' k')) := by
  by_cases hl : l = l'
  · subst hl
    exact h.conform_edge hk hk' fun e ↦ hne ⟨rfl, e⟩
  have e :
      ∀ l l' k k' : Fin 3, l ≠ l' → k ≠ l → k' ≠ l' → (k = l' ∨ k = k') ∨ (k' = l ∨ k' = k) := by
    decide
  rcases e l l' k k' hl hk hk' with h1 | h1
  · exact h.conform_sector hl hk hk' h1
  · rw [inter_comm, inter_comm (range _)]
    exact h.conform_sector (Ne.symm hl) hk' hk h1

/-! ### The boundary of the triangle -/

/-- A point of a small triangle on the boundary of `P`. -/
lemma face (h : Star P c M) {l k j : Fin 3} {z : ℝ²} (hz : z ∈ tri (sm P c M l k))
    (hj : lam P j z = 0) : z = P k ∨ (j = l ∧ ∃ a b : ℝ, 0 ≤ a ∧ 0 < b ∧ a + b = 1 ∧
      z = a • P k + b • M l) := by
  obtain ⟨a, b, d, ha, hb, hd, hs, e⟩ := h.mem_sm hz
  have h1 := h.M_nonneg l j
  have h2 := h.c_pos j
  have h3 : (0 : ℝ) ≤ if k = j then 1 else 0 := by split_ifs <;> norm_num
  have h4 := e j
  rw [hj] at h4
  have p1 := mul_nonneg ha h3
  have p2 := mul_nonneg hb h1
  have p3 := mul_nonneg hd h2.le
  have hd0 : d = 0 := (mul_eq_zero.1 (by linarith : d * lam P j c = 0)).resolve_right h2.ne'
  have hb0 : b * lam P j (M l) = 0 := by linarith
  have key : z = a • P k + b • M l := by
    refine eq_of_lam h.pos fun i ↦ ?_
    have e1 : a • P k + b • M l = P k + b • (M l - P k) := by
      rw [show a = 1 - b by linarith, sub_smul, one_smul, smul_sub]
      abel
    rw [e, e1, lam_line, lam_vertex h.pos, hd0, show a = 1 - b by linarith]
    ring
  rcases hb.eq_or_lt with h5 | h5
  · refine .inl ?_
    rw [key, ← h5, show a = 1 by linarith, one_smul, zero_smul, add_zero]
  · refine .inr ⟨?_, a, b, ha, h5, by linarith, key⟩
    by_contra h6
    exact (h.M_pos l j h6).ne' ((mul_eq_zero.1 hb0).resolve_left h5.ne')

/-- A vertex of `P` is in a small triangle only if it is a vertex. -/
lemma vertex (h : Star P c M) {l k m : Fin 3} (hz : P m ∈ tri (sm P c M l k)) : m = k := by
  obtain ⟨a, b, d, ha, hb, hd, hs, e⟩ := h.mem_sm hz
  have h1 := h.M_lt l m
  have h2 := h.c_lt m
  have h3 := e m
  rw [lam_vertex h.pos, ite_eq_left rfl] at h3
  by_contra h4
  rw [ite_eq_right (Ne.symm h4)] at h3
  have h5 : b * lam P m (M l) ≤ b * 1 := by gcongr
  have h6 : d * lam P m c ≤ d * 1 := by gcongr
  rcases hb.eq_or_lt with h7 | h7
  · rcases hd.eq_or_lt with h8 | h8
    · rw [← h7, ← h8] at h3
      linarith
    · have : d * lam P m c < d * 1 := by gcongr
      linarith
  · have : b * lam P m (M l) < b * 1 := by gcongr
    linarith

/-- The coordinates of a point on the side which is not a vertex. -/
lemma side_pos (h : Star P c M) {l k j : Fin 3} {a b : ℝ} (ha : 0 ≤ a) (hb : 0 < b)
    (hab : a + b = 1) (hj : j ≠ l) : 0 < lam P j (a • P k + b • M l) := by
  have e1 : a • P k + b • M l = P k + b • (M l - P k) := by
    rw [show a = 1 - b by linarith, sub_smul, one_smul, smul_sub]
    abel
  rw [e1, lam_line, lam_vertex h.pos]
  have h1 := mul_pos hb (h.M_pos l j hj)
  have h2 : (0 : ℝ) ≤ if k = j then 1 else 0 := by split_ifs <;> norm_num
  have h3 := mul_nonneg ha h2
  rw [show a = 1 - b by linarith] at h3
  linarith

/-! ### Two triangles -/

variable {Q : Fin 3 → ℝ²} {d : ℝ²} {N : Fin 3 → ℝ²}

/-- A vertex in both triangles is a common vertex. -/
lemma common_vertex (h : Star P c M) (hi : tri P ∩ tri Q ⊆ convexHull ℝ (range P ∩ range Q))
    {k : Fin 3} (hz : P k ∈ tri Q) : P k ∈ range Q := by
  by_contra hcon
  have h1 := lam_eq_zero h.pos hcon (hi ⟨subset_convexHull ℝ _ (mem_range_self k), hz⟩)
  rw [lam_vertex h.pos, ite_eq_left rfl] at h1
  exact one_ne_zero h1

/-- If a common point is on a side of `P`, not a vertex, then this is a side of `Q`. -/
lemma common_side (h : Star P c M)
    (hi : tri P ∩ tri Q ⊆ convexHull ℝ (range P ∩ range Q)) {l : Fin 3} {z : ℝ²}
    (hp : ∀ j, j ≠ l → 0 < lam P j z) (hz : z ∈ tri P ∩ tri Q) : ∃ m, Dyadic.SameEdge P Q l m := by
  have m1 : ∀ j, j ≠ l → P j ∈ range Q := fun j hj ↦ by
    by_contra hcon
    exact (hp j hj).ne' (lam_eq_zero h.pos hcon (hi hz))
  obtain ⟨a, h1⟩ := m1 _ (add_one_ne l)
  obtain ⟨b, h2⟩ := m1 _ (add_two_ne l)
  have n3 : ∀ l : Fin 3, l + 1 ≠ l + 2 := by decide
  have hab : a ≠ b := fun e ↦ n3 l (injective_of_orient h.pos (by rw [← h1, ← h2, e]))
  have h3 : ∀ a b : Fin 3, a ≠ b → ∃ m, (a = m + 1 ∧ b = m + 2) ∨ (a = m + 2 ∧ b = m + 1) := by
    decide
  obtain ⟨m, ⟨e1, e2⟩ | ⟨e1, e2⟩⟩ := h3 a b hab
  · exact ⟨m, .inl ⟨by rw [← h1, e1], by rw [← h2, e2]⟩⟩
  · exact ⟨m, .inr ⟨by rw [← h1, e1], by rw [← h2, e2]⟩⟩

/-- The point of the other triangle on the same side. -/
lemma same_side (h' : Star Q d N) (hi : tri P ∩ tri Q ⊆ convexHull ℝ (range P ∩ range Q))
    (hPQ : ¬ range P ⊆ range Q) {l m l' : Fin 3} (hs : Dyadic.SameEdge P Q l m) {z : ℝ²}
    (hp : ∀ j, j ≠ l' → 0 < lam Q j z) (hz : z ∈ tri P ∩ tri Q) : m = l' := by
  by_contra hne
  have hm : Q m ∉ range P := fun hm ↦ by
    obtain ⟨i, hi⟩ := hm
    refine hPQ ?_
    rintro _ ⟨j, rfl⟩
    have e : ∀ l j : Fin 3, j = l ∨ j = l + 1 ∨ j = l + 2 := by decide
    have hil : i = l := by
      by_contra hil
      have hiQ : ∃ m', m' ≠ m ∧ Q m' = P i := by
        rcases (e l i).resolve_left hil with h1 | h1 <;> rcases hs with ⟨a, b⟩ | ⟨a, b⟩ <;> rw [h1]
        exacts [⟨_, add_one_ne m, a.symm⟩, ⟨_, add_two_ne m, a.symm⟩, ⟨_, add_two_ne m, b.symm⟩,
          ⟨_, add_one_ne m, b.symm⟩]
      obtain ⟨m', h1, h2⟩ := hiQ
      exact h1 (injective_of_orient h'.pos (h2.trans hi))
    rcases e l j with h1 | h1 | h1
    · rw [h1, ← hil, hi]
      exact mem_range_self _
    · rcases hs with ⟨a, b⟩ | ⟨a, b⟩ <;> rw [h1, a] <;> exact mem_range_self _
    · rcases hs with ⟨a, b⟩ | ⟨a, b⟩ <;> rw [h1, b] <;> exact mem_range_self _
  have h1 := hi hz
  rw [inter_comm] at h1
  exact (hp m hne).ne' (lam_eq_zero h'.pos hm h1)

/-- **Conformity for two triangles.** -/
theorem conform_two (h : Star P c M) (h' : Star Q d N)
    (hi : tri P ∩ tri Q ⊆ convexHull ℝ (range P ∩ range Q)) (hPQ : ¬ range P ⊆ range Q)
    (hQP : ¬ range Q ⊆ range P) (hMN : ∀ l m, Dyadic.SameEdge P Q l m → M l = N m)
    {l k l' k' : Fin 3} (hk : k ≠ l) (hk' : k' ≠ l') : tri (sm P c M l k) ∩ tri (sm Q d N l' k') ⊆
    convexHull ℝ (range (sm P c M l k) ∩ range (sm Q d N l' k')) := by
  rintro z ⟨hz, hz'⟩
  have hzz : z ∈ tri P ∩ tri Q := ⟨h.subset _ _ hz, h'.subset _ _ hz'⟩
  have hi' : tri Q ∩ tri P ⊆ convexHull ℝ (range Q ∩ range P) := by
    rwa [inter_comm, inter_comm (range Q)]
  obtain ⟨_, ⟨j, rfl⟩, hj⟩ := not_subset.1 hPQ
  obtain ⟨_, ⟨j', rfl⟩, hj'⟩ := not_subset.1 hQP
  have z1 := lam_eq_zero h.pos hj (hi hzz)
  have z2 := lam_eq_zero h'.pos hj' (hi' hzz.symm)
  -- the case of a vertex
  rcases h.face hz z1 with hv | ⟨-, a, b, a0, b0, ab, hv⟩
  · obtain ⟨m, hm⟩ := h.common_vertex hi (hv ▸ hzz.2)
    have : m = k' := h'.vertex (by rwa [hm, ← hv])
    refine subset_convexHull ℝ _ ⟨hv ▸ (sm_mem l k).1, ?_⟩
    rw [hv, ← hm, this]
    exact (sm_mem l' k').1
  rcases h'.face hz' z2 with hv' | ⟨-, a', b', a0', b0', ab', hv'⟩
  · obtain ⟨m, hm⟩ := h'.common_vertex hi' (hv' ▸ hzz.1)
    have : m = k := h.vertex (by rwa [hm, ← hv'])
    refine subset_convexHull ℝ _ ⟨?_, hv' ▸ (sm_mem l' k').1⟩
    rw [hv', ← hm, this]
    exact (sm_mem l k).1
  -- the common side
  have hp : ∀ j, j ≠ l → 0 < lam P j z := fun j hj ↦ hv ▸ h.side_pos a0 b0 ab hj
  have hp' : ∀ j, j ≠ l' → 0 < lam Q j z := fun j hj ↦ hv' ▸ h'.side_pos a0' b0' ab' hj
  obtain ⟨m, hs⟩ := h.common_side hi hp hzz
  have hm := same_side h' hi hPQ hs hp' hzz
  subst hm
  have hN := hMN l m hs
  have mM : M l ∈ range (sm P c M l k) ∩ range (sm Q d N m k') :=
    ⟨(sm_mem l k).2.1, hN ▸ (sm_mem m k').2.1⟩
  -- the end point of the second segment is a vertex of `P`
  obtain ⟨i, hil, hi1⟩ : ∃ i, i ≠ l ∧ P i = Q k' := by
    have e : ∀ m j : Fin 3, j ≠ m → j = m + 1 ∨ j = m + 2 := by decide
    rcases e m k' hk' with h1 | h1 <;> rcases hs with ⟨a, b⟩ | ⟨a, b⟩ <;> rw [h1]
    exacts [⟨_, add_one_ne l, a⟩, ⟨_, add_two_ne l, b⟩, ⟨_, add_two_ne l, b⟩, ⟨_, add_one_ne l, a⟩]
  by_cases hik : i = k
  · -- the same end point
    have mP : P k ∈ range (sm P c M l k) ∩ range (sm Q d N m k') :=
      ⟨(sm_mem l k).1, by rw [← hik, hi1]; exact (sm_mem m k').1⟩
    rw [hv]
    exact convex_convexHull ℝ _ (subset_convexHull ℝ _ mP) (subset_convexHull ℝ _ mM) a0 b0.le ab
  · -- different end points
    have hzM : z = M l := by
      have e1 : ∀ (a b : ℝ) (k : Fin 3), a + b = 1 → a • P k + b • M l = P k + b • (M l - P k) :=
        fun a b k hab ↦ by
          rw [show a = 1 - b by linarith, sub_smul, one_smul, smul_sub]
          abel
      have h1 : lam P k z = 1 + b * (lam P k (M l) - 1) := by
        rw [hv, e1 a b k ab, lam_line, lam_vertex h.pos, ite_eq_left rfl]
      have h2 : lam P k z = b' * lam P k (M l) := by
        rw [hv', ← hi1, ← hN, e1 a' b' i ab', lam_line, lam_vertex h.pos, ite_eq_right hik]
        ring
      have h3 := h.M_lt l k
      have h4 := h.M_pos l k hk
      have ha : a = 0 := by
        have h5 : a * (1 - lam P k (M l)) ≤ 0 := by
          have h6 : b' * lam P k (M l) ≤ 1 * lam P k (M l) := by gcongr; linarith
          have h7 : b = 1 - a := by linarith
          rw [h7] at h1
          linarith
        have h6 : 0 ≤ a * (1 - lam P k (M l)) := mul_nonneg a0 (by linarith)
        exact (mul_eq_zero.1 (le_antisymm h5 h6)).resolve_right (by linarith)
      rw [hv, ha, show b = 1 by linarith, zero_smul, one_smul, zero_add]
    rw [hzM]
    exact subset_convexHull ℝ _ mM

end Star

end Confinement
