/-
Copyright (c) 2026 Sergio Conti, Francesco Maggi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sergio Conti, Francesco Maggi
-/
import Confinement.Mesh.Sites
import Confinement.Mesh.Tiling

/-!
# The positions of the sites: condition (a)

[CM], Section 4.3. Condition (a) is stated in `SiteGeneric.lean`. On the side of a triangle from
`P (l + 1)` to `P (l + 2)` there are the sites `sp P t l i`, `0 ≤ i ≤ N + 1`, with the relative
positions `t l i`. The first and the last one are the corners. If the first sites at each corner
have the same distance from the corner, and the others are close to each other, then the disk whose
diameter is the segment between two adjacent sites contains no other site.
-/

open Set Metric
open scoped RealInnerProductSpace

namespace Confinement

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)

/-- The site with relative position `t l i` on the side opposite to `P l`. -/
noncomputable def sp (P : Fin 3 → ℝ²) (t : Fin 3 → ℕ → ℝ) (l : Fin 3) (i : ℕ) : ℝ² :=
  P (l + 1) + t l i • (P (l + 2) - P (l + 1))

/-- The site `(m, j)` is none of the adjacent sites `(l, i)`, `(l, i + 1)`. The end of a side is the
first site of the next one. -/
def Far (N : ℕ) (l : Fin 3) (i : ℕ) (m : Fin 3) (j : ℕ) : Prop :=
  ¬ (m = l ∧ (j = i ∨ j = i + 1)) ∧ ¬ (i = N ∧ m = l + 1 ∧ j = 0)

/-- The scalar product for the disk, with the origin in a corner. -/
lemma inner_corner (u w : ℝ²) (a b s : ℝ) : ⟪s • w - a • u, s • w - b • u⟫ =
    s ^ 2 * ‖w‖ ^ 2 - (a + b) * s * ⟪u, w⟫ + a * b * ‖u‖ ^ 2 := by
  have e : ⟪s • w, s • w⟫ = s ^ 2 * ‖w‖ ^ 2 := by
    rw [real_inner_self_eq_norm_sq, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
  rw [inner_sub_left, inner_sub_right, inner_sub_right, e]
  simp only [real_inner_smul_left, real_inner_smul_right, real_inner_self_eq_norm_sq,
    real_inner_comm u w]
  ring

/-- The angle between `u` and `w` is bounded from below: its sine is at least `c`. -/
def AngleGe (c : ℝ) (u w : ℝ²) : Prop := ⟪u, w⟫ ^ 2 ≤ (1 - c ^ 2) * (‖u‖ ^ 2 * ‖w‖ ^ 2)

/-- The distance of the point `r u` from the line spanned by `w` is at least `c r ‖u‖`. -/
lemma dist_line {u w : ℝ²} {r s c : ℝ} (hw : 0 < ‖w‖) (h : AngleGe c u w) :
    (c * r) ^ 2 * ‖u‖ ^ 2 ≤ ‖s • w - r • u‖ ^ 2 := by
  have e : ‖w‖ ^ 2 * ‖s • w - r • u‖ ^ 2 =
      (s * ‖w‖ ^ 2 - r * ⟪u, w⟫) ^ 2 + r ^ 2 * (‖u‖ ^ 2 * ‖w‖ ^ 2 - ⟪u, w⟫ ^ 2) := by
    rw [← real_inner_self_eq_norm_sq (s • w - r • u), inner_corner]
    ring
  have h1 := mul_le_mul_of_nonneg_left h (sq_nonneg r)
  refine le_of_mul_le_mul_left ?_ (by positivity : 0 < ‖w‖ ^ 2)
  rw [e]
  linarith [sq_nonneg (s * ‖w‖ ^ 2 - r * ⟪u, w⟫)]

/-- The point `z` is outside of the disk with the diameter from `a u` to `b u` if its distance from
the center is larger than the radius. -/
lemma inner_disk (z u : ℝ²) (a b : ℝ) : ⟪z - a • u, z - b • u⟫ =
    ‖z - ((a + b) / 2) • u‖ ^ 2 - ((b - a) / 2) ^ 2 * ‖u‖ ^ 2 := by
  have e1 : z - a • u = (z - ((a + b) / 2) • u) + ((b - a) / 2) • u := by module
  have e2 : z - b • u = (z - ((a + b) / 2) • u) - ((b - a) / 2) • u := by module
  have e3 : ‖((b - a) / 2) • u‖ ^ 2 = ((b - a) / 2) ^ 2 * ‖u‖ ^ 2 := by
    rw [norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
  rw [e1, e2, ← e3]
  generalize z - ((a + b) / 2) • u = p
  generalize ((b - a) / 2) • u = q
  rw [inner_add_left, inner_sub_right, inner_sub_right, real_inner_self_eq_norm_sq,
    real_inner_self_eq_norm_sq, real_inner_comm p q]
  ring

/-- An interval which is not at the corner. The disk with this diameter has the radius
`(b - a) / 2 ‖u‖`, and the distance of its center from the other side is larger. -/
lemma disk_far {u w : ℝ²} {a b s c : ℝ} (hu : 0 < ‖u‖) (hw : 0 < ‖w‖) (h : AngleGe c u w)
    (hab : a ≤ b) (hc : b - a < c * (a + b)) : 0 < ⟪s • w - a • u, s • w - b • u⟫ := by
  have h1 : ((b - a) / 2) ^ 2 < (c * ((a + b) / 2)) ^ 2 :=
    pow_lt_pow_left₀ (by linarith) (by linarith) two_ne_zero
  have h2 := mul_lt_mul_of_pos_right h1 (by positivity : 0 < ‖u‖ ^ 2)
  rw [inner_disk]
  linarith [dist_line (r := (a + b) / 2) (s := s) hw h]

/-- The interval at the corner. -/
lemma disk_near {u w : ℝ²} {b s c : ℝ} (hu : 0 < ‖u‖)
    (hw : 0 < ‖w‖) (h : AngleGe c u w) (hc : 0 < c)
    (hb : 0 < b) (hs : b * ‖u‖ ≤ s * ‖w‖) : 0 < ⟪s • w - (0 : ℝ) • u, s • w - b • u⟫ := by
  have hs0 : 0 < s := by
    by_contra h0
    have h1 : 0 < b * ‖u‖ := by positivity
    have h2 : s * ‖w‖ ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (not_lt.1 h0) hw.le
    linarith
  have h1 : ⟪u, w⟫ < ‖u‖ * ‖w‖ := by
    refine lt_of_pow_lt_pow_left₀ 2 (by positivity) (h.trans_lt ?_)
    have : 0 < c ^ 2 * (‖u‖ ^ 2 * ‖w‖ ^ 2) := by positivity
    linarith [mul_pow ‖u‖ ‖w‖ 2]
  rw [inner_corner]
  have h2 : b * ⟪u, w⟫ < b * (‖u‖ * ‖w‖) := by gcongr
  have h3 : b * ‖u‖ * ‖w‖ ≤ s * ‖w‖ * ‖w‖ := by gcongr
  have h4 : 0 < s * (s * ‖w‖ ^ 2 - b * ⟪u, w⟫) := mul_pos hs0 (by linarith)
  linarith

/-- The angles of a nondegenerate triangle are bounded from below. -/
lemma exists_angleGe {a b c : ℝ²} (h : orient a b c ≠ 0) :
    ∃ κ : ℝ, 0 < κ ∧ ∀ κ', 0 ≤ κ' → κ' ≤ κ → AngleGe κ' (b - a) (c - a) := by
  obtain ⟨o, ho⟩ : ∃ o, o = orient a b c := ⟨_, rfl⟩
  have hi : ⟪b - a, c - a⟫ ^ 2 = ‖b - a‖ ^ 2 * ‖c - a‖ ^ 2 - o ^ 2 := by
    rw [ho, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two,
      Fin.sum_univ_two, orient]
    simp only [PiLp.inner_apply, Fin.sum_univ_two, RCLike.inner_apply, conj_trivial, PiLp.sub_apply,
      Real.norm_eq_abs, sq_abs]
    ring
  have ho2 : 0 < o ^ 2 := by
    rw [← ho] at h
    positivity
  have hn : 0 < ‖b - a‖ ^ 2 * ‖c - a‖ ^ 2 := by
    have := sq_nonneg ⟪b - a, c - a⟫
    linarith
  refine ⟨√(o ^ 2 / (‖b - a‖ ^ 2 * ‖c - a‖ ^ 2)), by positivity, fun κ' h0 h1 ↦ ?_⟩
  have h2 : κ' ^ 2 ≤ o ^ 2 / (‖b - a‖ ^ 2 * ‖c - a‖ ^ 2) := by
    rw [← Real.sq_sqrt (show 0 ≤ o ^ 2 / (‖b - a‖ ^ 2 * ‖c - a‖ ^ 2) by positivity)]
    gcongr
  rw [le_div_iff₀ hn] at h2
  rw [AngleGe, hi]
  linarith

/-- The relative positions on one side: the distances of the first and of the last site from the
corners are `d` and `d'`, and the others have distance at most `η`. -/
structure Par (N : ℕ) (d d' η : ℝ) (t : ℕ → ℝ) : Prop where
  zero : t 0 = 0
  one : t (N + 1) = 1
  first : t 1 = d
  last : t N = 1 - d'
  lt : ∀ i ≤ N, t i < t (i + 1)
  gap : ∀ i, 1 ≤ i → i < N → t (i + 1) - t i ≤ η

lemma Par.mono {N : ℕ} {d d' η : ℝ} {t : ℕ → ℝ} (h : Par N d d' η t) {i j : ℕ} (hij : i < j)
    (hj : j ≤ N + 1) : t i < t j := by
  induction j, hij using Nat.le_induction with
  | base => exact h.lt i (by omega)
  | succ j hj' ih => exact (ih (by omega)).trans (h.lt j (by omega))

lemma Par.le {N : ℕ} {d d' η : ℝ} {t : ℕ → ℝ} (h : Par N d d' η t) {i j : ℕ} (hij : i ≤ j)
    (hj : j ≤ N + 1) : t i ≤ t j := by
  rcases hij.eq_or_lt with rfl | h1
  exacts [le_rfl, (h.mono h1 hj).le]

/-- Equally spaced sites. -/
lemma exists_par {d d' η : ℝ} {N : ℕ} (hN : 2 ≤ N) (hd : 0 < d) (hd' : 0 < d') (hdd : d + d' < 1)
    (hη : 1 / ((N : ℝ) - 1) ≤ η) : ∃ t, Par N d d' η t := by
  have hN' : (2 : ℝ) ≤ N := by exact_mod_cast hN
  have hn : 0 < (N : ℝ) - 1 := by linarith
  obtain ⟨g, hg⟩ : ∃ g, g = (1 - d - d') / ((N : ℝ) - 1) := ⟨_, rfl⟩
  have hg0 : 0 < g := hg ▸ div_pos (by linarith) hn
  have hg1 : g * ((N : ℝ) - 1) = 1 - d - d' := by rw [hg, div_mul_cancel₀ _ hn.ne']
  have hg2 : g ≤ η := by
    refine le_trans ?_ hη
    rw [hg]
    gcongr
    linarith
  set t : ℕ → ℝ :=
    fun i ↦ if i = 0 then 0 else if i = N + 1 then 1 else d + g * ((i : ℝ) - 1) with ht
  have t0 : t 0 = 0 := by simp [ht]
  have t1 : t (N + 1) = 1 := by simp [ht]
  have ti : ∀ i, 1 ≤ i → i ≤ N → t i = d + g * ((i : ℝ) - 1) := fun i h1 h2 ↦ by
    rw [ht]
    dsimp only
    rw [ite_eq_right (by omega), ite_eq_right (by omega)]
  have tN : t N = 1 - d' := by
    rw [ti N (by omega) le_rfl, hg1]
    ring
  refine ⟨t, t0, t1, by rw [ti 1 le_rfl (by omega)]; simp, tN, fun i hi ↦ ?_, fun i h1 h2 ↦ ?_⟩
  · rcases Nat.eq_zero_or_pos i with rfl | h1
    · rw [t0, ti _ le_rfl (by omega)]
      simpa using hd
    rcases hi.eq_or_lt with rfl | h2
    · rw [t1, tN]
      linarith
    · rw [ti i h1 hi, ti (i + 1) (by omega) h2]
      push_cast
      linarith
  · rw [ti i h1 h2.le, ti (i + 1) (by omega) h2]
    push_cast
    linarith

lemma fin3 (l : Fin 3) : l + 1 + 1 = l + 2 ∧ l + 1 + 2 = l ∧ l + 2 + 1 = l ∧ l + 2 + 2 = l + 1 ∧
    ∀ m, m = l ∨ m = l + 1 ∨ m = l + 2 := by
  revert l
  decide

/-- The two relative distances from a corner of two adjacent sites satisfy the condition in
`disk_far`, if none of the sites is the corner. -/
lemma gap_corner {a b d d' c η : ℝ} (hc : 0 < c) (hd' : 4 * d' ≤ c) (hη : η < c * d)
    (ha : d ≤ a) (hd : 0 < d) (hab : a ≤ b)
    (h : b - a ≤ η ∨ (b = 1 ∧ a = 1 - d')) : b - a < c * (a + b) := by
  rcases h with h | ⟨rfl, rfl⟩
  · have h1 : c * d ≤ c * (a + b) := by gcongr; linarith
    linarith
  · have h1 : c * (1 : ℝ) ≤ c * (1 - d' + 1) := by gcongr; linarith
    linarith

/-- **Condition (a).** -/
theorem disk_of_par {P : Fin 3 → ℝ²} {N : ℕ} {t : Fin 3 → ℕ → ℝ} {d d' : Fin 3 → ℝ} {η c : ℝ}
    (hc : 0 < c) (hP : ∀ l, P (l + 2) ≠ P (l + 1)) (hN : 1 ≤ N) (hang : ∀ l,
    AngleGe c (P (l + 1) - P l) (P (l + 2) - P l) ∧ AngleGe c (P (l + 2) - P l) (P (l + 1) - P l))
    (ht : ∀ l, Par N (d l) (d' l) η (t l)) (hd : ∀ l, 0 < d l ∧ 4 * d l ≤ c ∧ η < c * d l)
    (hd' : ∀ l, 0 < d' l ∧ 4 * d' l ≤ c ∧ η < c * d' l)
    (hcorner : ∀ l, d' l * ‖P (l + 2) - P (l + 1)‖ = d (l + 1) * ‖P l - P (l + 2)‖)
    {l m : Fin 3} {i j : ℕ} (hi : i ≤ N) (hj : j ≤ N) (hfar : Far N l i m j) :
    0 < ⟪sp P t m j - sp P t l i, sp P t m j - sp P t l (i + 1)⟫ := by
  obtain ⟨f1, f2, f3, f4, f5⟩ := fin3 l
  have hl := ht l
  have hn : ∀ l, 0 < ‖P (l + 2) - P (l + 1)‖ := fun l ↦ norm_pos_iff.2 (sub_ne_zero.2 (hP l))
  have n0 := hn l
  have n1 := hn (l + 1)
  have n2 := hn (l + 2)
  rw [f1, f2] at n1
  rw [f3, f4] at n2
  have hlt := hl.lt i hi
  -- a site on the same line
  have col : ∀ s, (s < t l i ∨ t l (i + 1) < s) → 0 < ⟪P (l + 1) + s • (P (l + 2) - P (l + 1)) -
      sp P t l i, P (l + 1) + s • (P (l + 2) - P (l + 1)) - sp P t l (i + 1)⟫ := fun s hs ↦ by
    rw [sp, sp, add_sub_add_left_eq_sub, add_sub_add_left_eq_sub, ← sub_smul, ← sub_smul,
      real_inner_smul_left, real_inner_smul_right, real_inner_self_eq_norm_sq, ← mul_assoc]
    refine mul_pos ?_ (by positivity)
    rcases hs with hs | hs
    · exact mul_pos_of_neg_of_neg (by linarith) (by linarith)
    · exact mul_pos (by linarith) (by linarith)
  rcases f5 m with rfl | rfl | rfl
  · refine col (t m j) ?_
    have h1 := hfar.1
    rcases lt_or_ge j i with h2 | h2
    · exact .inl (hl.mono h2 (by omega))
    · exact .inr (hl.mono (by omega) (by omega))
  · -- the next side, with the corner `P (l + 2)`
    rcases Nat.eq_zero_or_pos j with rfl | hj0
    · have h1 : i ≠ N := fun h ↦ hfar.2 ⟨h, rfl, rfl⟩
      have h2 := col 1 (.inr (by rw [← hl.one]; exact hl.mono (by omega) le_rfl))
      have e : sp P t (l + 1) 0 = P (l + 1) + (1 : ℝ) • (P (l + 2) - P (l + 1)) := by
        rw [sp, (ht (l + 1)).zero, f1, zero_smul, add_zero, one_smul, add_sub_cancel]
      rwa [e]
    · have ha := (hang (l + 2)).2
      rw [f3, f4] at ha
      have hs : d (l + 1) ≤ t (l + 1) j := by
        rw [← (ht (l + 1)).first]
        exact (ht (l + 1)).le hj0 (by omega)
      have e1 : ∀ i, sp P t (l + 1) j - sp P t l i =
          t (l + 1) j • (P l - P (l + 2)) - (1 - t l i) • (P (l + 1) - P (l + 2)) := fun i ↦ by
        rw [sp, sp, f1, f2]
        module
      rw [e1, e1, real_inner_comm]
      have n0' : 0 < ‖P (l + 1) - P (l + 2)‖ := by rwa [norm_sub_rev]
      have hw : 0 < ‖P l - P (l + 2)‖ := n1
      rcases hi.eq_or_lt with rfl | hiN
      · rw [hl.one, hl.last, sub_self, sub_sub_cancel]
        refine disk_near n0' hw ha hc (hd' l).1 ?_
        rw [norm_sub_rev, hcorner]
        gcongr
      · have h3 : t l (i + 1) ≤ t l N := hl.le (by omega) (by omega)
        rw [hl.last] at h3
        refine disk_far n0' hw ha (by linarith)
          (gap_corner hc (hd l).2.1 (hd' l).2.2 (by linarith) (hd' l).1 (by linarith) ?_)
        rcases Nat.eq_zero_or_pos i with rfl | hi0
        · exact .inr ⟨by rw [hl.zero, sub_zero], by rw [hl.first]⟩
        · exact .inl (by linarith [hl.gap i hi0 hiN])
  · -- the preceding side, with the corner `P (l + 1)`
    have ha := (hang (l + 1)).1
    rw [f1, f2] at ha
    have hs : t (l + 2) j ≤ 1 - d' (l + 2) := by
      rw [← (ht (l + 2)).last]
      exact (ht (l + 2)).le hj (by omega)
    have hco := hcorner (l + 2)
    rw [f3, f4] at hco
    have e1 : ∀ i, sp P t (l + 2) j - sp P t l i =
        (1 - t (l + 2) j) • (P l - P (l + 1)) - t l i • (P (l + 2) - P (l + 1)) := fun i ↦ by
      rw [sp, sp, f3, f4]
      module
    rw [e1, e1]
    have hw : 0 < ‖P l - P (l + 1)‖ := by rwa [norm_sub_rev]
    rcases Nat.eq_zero_or_pos i with rfl | hi0
    · rw [hl.zero, hl.first]
      refine disk_near n0 hw ha hc (hd l).1 ?_
      rw [← hco, norm_sub_rev]
      gcongr
      linarith
    · have h3 : t l 1 ≤ t l i := hl.le hi0 (by omega)
      rw [hl.first] at h3
      refine disk_far n0 hw ha hlt.le
        (gap_corner hc (hd' l).2.1 (hd l).2.2 h3 (hd l).1 hlt.le ?_)
      rcases hi.eq_or_lt with rfl | hiN
      · exact .inr ⟨hl.one, hl.last⟩
      · exact .inl (hl.gap i hi0 hiN)

end Confinement
