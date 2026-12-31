/-
Copyright (c) 2026 Sergio Conti, Francesco Maggi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sergio Conti, Francesco Maggi
-/
import Confinement.Junction.Gauge

/-!
# Triangles with tangents to the sides

The geometry of the junction in [CM], Lemma 7.1: a triangle with corners `Q i`, tangents `t i` and
lengths `ℓ i` of the sides, in the positive orientation. All angles are controlled by a constant
`g`.
-/

open Set Filter Topology
open scoped RealInnerProductSpace

namespace Confinement

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)

open GFrame (J inner_two)

namespace Jt

/-- The determinant. -/
def wd (a b : ℝ²) : ℝ := a 0 * b 1 - a 1 * b 0

lemma wd_J (a b : ℝ²) : ⟪J a, b⟫ = wd a b := by simp [inner_two, J, wd]; ring

lemma wd_le {a b : ℝ²} (ha : ‖a‖ = 1) : |wd a b| ≤ ‖b‖ := by
  rw [← wd_J, ← one_mul ‖b‖, ← ha, ← norm_J a]
  exact abs_real_inner_le_norm _ _

lemma wd_cont (a : ℝ²) : Continuous (wd a) := by
  have : wd a = fun b ↦ ⟪J a, b⟫ := funext fun b ↦ (wd_J a b).symm
  rw [this]
  fun_prop

/-- A triangle with corners `Q`, tangents `t` and lengths `ℓ`. -/
structure TriG (g : ℝ) (Q t : Fin 3 → ℝ²) (ℓ : Fin 3 → ℝ) : Prop where
  g_pos : 0 < g
  nt : ∀ i, ‖t i‖ = 1
  pos : ∀ i, 0 < ℓ i
  step : ∀ i, Q (i + 1) = Q i + ℓ i • t i
  turn : ∀ i, g ≤ wd (t i) (t (i + 1))

lemma cyc (i : Fin 3) :
    i + 2 + 1 = i ∧ i + 1 + 2 = i ∧ i + 1 + 1 = i + 2 ∧ i + 1 ≠ i ∧ i + 2 ≠ i := by
  fin_cases i <;> decide

lemma cyc_cases (i j : Fin 3) (h : i ≠ j) : j = i + 1 ∨ i = j + 1 := by
  fin_cases i <;> fin_cases j <;> simp_all

/-- The distance to the line of the side `i`, and the position along this line. -/
def ht (Q t : Fin 3 → ℝ²) (i : Fin 3) (z : ℝ²) : ℝ := wd (t i) (z - Q i)
noncomputable def al (Q t : Fin 3 → ℝ²) (i : Fin 3) (z : ℝ²) : ℝ := ⟪t i, z - Q i⟫

/-- The open triangle. -/
def Om (Q t : Fin 3 → ℝ²) : Set ℝ² := {z | ∀ i, 0 < ht Q t i z}

variable {g : ℝ} {Q t : Fin 3 → ℝ²} {ℓ : Fin 3 → ℝ}

lemma ht_cont (i : Fin 3) : Continuous (ht Q t i) :=
  (wd_cont _).comp (continuous_id.sub continuous_const)

lemma ht_comb (i : Fin 3) (z z' : ℝ²) (a b : ℝ)
    (h : a + b = 1) : ht Q t i (a • z + b • z') = a * ht Q t i z + b * ht Q t i z' := by
  have hb : b = 1 - a := by linarith
  simp only [ht, wd, hb, PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  ring

lemma isOpen_Om : IsOpen (Om Q t) := by
  have : Om Q t = ⋂ i, {z | 0 < ht Q t i z} := by ext z; simp [Om]
  rw [this]
  exact isOpen_iInter_of_finite fun i ↦ isOpen_lt continuous_const (ht_cont i)

lemma convex_Om : Convex ℝ (Om Q t) := fun z hz z' hz' a b ha hb hab i ↦ by
  rw [ht_comb i z z' a b hab]
  have h1 := hz i
  have h2 := hz' i
  rcases ha.eq_or_lt with h | h
  · have : b = 1 := by linarith
    rw [← h, this]
    linarith
  · positivity

namespace TriG

variable (H : TriG g Q t ℓ)

include H

lemma decomp (i : Fin 3) (z : ℝ²) : z = Q i + al Q t i z • t i + ht Q t i z • J (t i) := by
  have h := un_fr (H.nt i) (z - Q i)
  simp only [un, fr, Matrix.cons_val_zero, Matrix.cons_val_one] at h
  rw [wd_J] at h
  rw [al, ht, add_assoc, h]
  abel

lemma point (i : Fin 3) (s : ℝ) : ht Q t i (Q i + s • t i) = 0 ∧ al Q t i (Q i + s • t i) = s ∧
    ht Q t (i + 1) (Q i + s • t i) = (ℓ i - s) * wd (t i) (t (i + 1)) ∧
    ht Q t (i + 2) (Q i + s • t i) = s * wd (t (i + 2)) (t i) := by
  have h1 := H.step i
  have h2 := H.step (i + 2)
  rw [(cyc i).1] at h2
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp [ht, wd]; ring
  · rw [al, add_sub_cancel_left, real_inner_smul_right, real_inner_self_eq_norm_sq, H.nt]; ring
  · rw [ht, h1]; simp [wd]; ring
  · rw [ht]
    conv_lhs => rw [h2]
    simp [wd]; ring

lemma turn' (i : Fin 3) : g ≤ wd (t (i + 2)) (t i) := by
  have := H.turn (i + 2)
  rwa [(cyc i).1] at this

/-- The points of the closed triangle on the line of a side. -/
lemma mem_side {i : Fin 3} {z : ℝ²} (h : ∀ j, 0 ≤ ht Q t j z) (h0 : ht Q t i z = 0) :
    z = Q i + al Q t i z • t i ∧ 0 ≤ al Q t i z ∧ al Q t i z ≤ ℓ i := by
  have e := H.decomp i z
  rw [h0, zero_smul, add_zero] at e
  have g0 := H.g_pos
  obtain ⟨-, -, e1, e2⟩ := H.point i (al Q t i z)
  rw [← e] at e1 e2
  refine ⟨e, ?_, ?_⟩
  · have := h (i + 2)
    rw [e2] at this
    exact nonneg_of_mul_nonneg_left this (g0.trans_le (H.turn' i))
  · have := h (i + 1)
    rw [e1] at this
    exact sub_nonneg.1 (nonneg_of_mul_nonneg_left this (g0.trans_le (H.turn i)))

lemma side_mem {i : Fin 3} {s : ℝ} (h0 : 0 ≤ s) (h1 : s ≤ ℓ i)
    (j : Fin 3) : 0 ≤ ht Q t j (Q i + s • t i) := by
  obtain ⟨e0, -, e1, e2⟩ := H.point i s
  have g0 := H.g_pos
  have t1 := H.turn i
  have t2 := H.turn' i
  have : j = i ∨ j = i + 1 ∨ j = i + 2 := by fin_cases i <;> fin_cases j <;> simp
  rcases this with rfl | rfl | rfl
  · rw [e0]
  · rw [e1]; exact mul_nonneg (by linarith) (by linarith)
  · rw [e2]; exact mul_nonneg h0 (by linarith)

lemma exists_mem : ∃ c, c ∈ Om Q t := by
  have g0 := H.g_pos
  -- the middle of the segment between a corner and the middle of the opposite side
  refine ⟨(1 / 2 : ℝ) • (Q 0 + (ℓ 0 / 2) • t 0) + (1 / 2 : ℝ) • (Q 1 + (ℓ 1 / 2) • t 1), fun i ↦ ?_⟩
  rw [ht_comb i _ _ _ _ (by norm_num)]
  have p0 := H.pos 0
  have p1 := H.pos 1
  obtain ⟨a0, -, a1, a2⟩ := H.point 0 (ℓ 0 / 2)
  obtain ⟨b0, -, b1, b2⟩ := H.point 1 (ℓ 1 / 2)
  have t0 := H.turn 0
  have t1 := H.turn 1
  have t2 := H.turn' 0
  have k0 : 0 < wd (t 0) (t (0 + 1)) := by linarith
  have k1 : 0 < wd (t 1) (t (1 + 1)) := by linarith
  have k2 : 0 < wd (t (0 + 2)) (t 0) := by linarith
  fin_cases i
  · have e : ht Q t 0 (Q 1 + (ℓ 1 / 2) • t 1) = ℓ 1 / 2 * wd (t 0) (t (0 + 1)) := b2
    change 0 < 1 / 2 * ht Q t 0 _ + 1 / 2 * ht Q t 0 _
    rw [a0, e]
    positivity
  · have e : ht Q t 1 (Q 0 + (ℓ 0 / 2) • t 0) = _ := a1
    change 0 < 1 / 2 * ht Q t 1 _ + 1 / 2 * ht Q t 1 _
    rw [b0, e, show ℓ 0 - ℓ 0 / 2 = ℓ 0 / 2 by ring]
    positivity
  · have e : ht Q t 2 (Q 0 + (ℓ 0 / 2) • t 0) = _ := a2
    have e' : ht Q t 2 (Q 1 + (ℓ 1 / 2) • t 1) = _ := b1
    change 0 < 1 / 2 * ht Q t 2 _ + 1 / 2 * ht Q t 2 _
    rw [e, e', show ℓ 1 - ℓ 1 / 2 = ℓ 1 / 2 by ring]
    positivity

lemma closure_eq : closure (Om Q t) = {z | ∀ i, 0 ≤ ht Q t i z} := by
  refine Subset.antisymm (closure_minimal (fun z hz i ↦ (hz i).le) ?_) fun z hz ↦ ?_
  · have : {z | ∀ i, 0 ≤ ht Q t i z} = ⋂ i, {z | 0 ≤ ht Q t i z} := by ext z; simp
    rw [this]
    exact isClosed_iInter fun i ↦ isClosed_le continuous_const (ht_cont i)
  · obtain ⟨c, hc⟩ := H.exists_mem
    have hl : Tendsto (fun s : ℝ ↦ (1 - s) • z + s • c) (𝓝[>] 0) (𝓝 z) := by
      have : Continuous fun s : ℝ ↦ (1 - s) • z + s • c := by fun_prop
      have h := this.tendsto 0
      simp only [sub_zero, one_smul, zero_smul, add_zero] at h
      exact h.mono_left nhdsWithin_le_nhds
    refine mem_closure_of_tendsto hl ?_
    filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < 1 by norm_num)] with s hs i
    rw [ht_comb i z c _ _ (by ring)]
    have h1 := mul_nonneg (sub_nonneg.2 hs.2.le) (hz i)
    have h2 := mul_pos hs.1 (hc i)
    linarith

/-- **The boundary of the triangle.** -/
theorem frontier_eq : frontier (Om Q t) = {z | ∃ i, ∃ s, 0 ≤ s ∧ s ≤ ℓ i ∧ z = Q i + s • t i} := by
  rw [isOpen_Om.frontier_eq, H.closure_eq]
  ext z
  constructor
  · rintro ⟨h1, h2⟩
    obtain ⟨i, hi⟩ : ∃ i, ¬ 0 < ht Q t i z := by simpa [Om] using h2
    obtain ⟨e, h3, h4⟩ := H.mem_side h1 (le_antisymm (not_lt.1 hi) (h1 i))
    exact ⟨i, _, h3, h4, e⟩
  · rintro ⟨i, s, h0, h1, rfl⟩
    exact ⟨H.side_mem h0 h1, fun h ↦ (h i).ne' (H.point i s).1⟩

/-- **Two sides are transversal.** Here `y` and `y'` are the distances to the common corner. -/
theorem transversal (i : Fin 3) (y y' : ℝ) :
    g * |y| ≤ ‖(Q (i + 1) - y • t i) - (Q (i + 1) + y' • t (i + 1))‖ ∧
    g * |y'| ≤ ‖(Q (i + 1) - y • t i) - (Q (i + 1) + y' • t (i + 1))‖ := by
  have g0 := H.g_pos
  have t1 := H.turn i
  have e : (Q (i + 1) - y • t i) - (Q (i + 1) + y' • t (i + 1)) = -(y • t i + y' • t (i + 1)) := by
    abel
  rw [e, norm_neg]
  constructor
  · refine le_trans ?_ (wd_le (H.nt (i + 1)))
    have : wd (t (i + 1)) (y • t i + y' • t (i + 1)) = -(y * wd (t i) (t (i + 1))) := by
      simp [wd]; ring
    rw [this, abs_neg, abs_mul, abs_of_pos (by linarith : 0 < wd (t i) (t (i + 1))), mul_comm]
    gcongr
  · refine le_trans ?_ (wd_le (H.nt i))
    have : wd (t i) (y • t i + y' • t (i + 1)) = y' * wd (t i) (t (i + 1)) := by simp [wd]; ring
    rw [this, abs_mul, abs_of_pos (by linarith : 0 < wd (t i) (t (i + 1))), mul_comm]
    gcongr

/-- The points at the end of a side. -/
lemma side_end (i : Fin 3) (s : ℝ) : Q i + s • t i = Q (i + 1) - (ℓ i - s) • t i := by
  rw [H.step]
  module

/-- The diameter. -/
theorem diam {L : ℝ} (hL : ∀ i, ℓ i ≤ L) {z z' : ℝ²} (hz : z ∈ closure (Om Q t))
    (hz' : z' ∈ closure (Om Q t)) : ‖z - z'‖ ≤ 4 * L / g := by
  rw [H.closure_eq] at hz hz'
  have g0 := H.g_pos
  have pL := H.pos 0
  have key : ∀ w, (∀ i, 0 ≤ ht Q t i w) → ‖w - Q 0‖ ≤ 2 * L / g := fun w hw ↦ by
    have t2 : g ≤ wd (t 2) (t 0) := H.turn' 0
    -- the two distances to the sides at the corner
    have h2 : ht Q t 2 w = wd (t 2) (w - Q 0) := by
      have := H.step 2
      rw [ht, show Q 0 = Q (2 + 1) from rfl, this]
      simp [wd]; ring
    have h1 : ht Q t 1 w = ℓ 0 * wd (t 0) (t 1) + wd (t 1) (w - Q 0) := by
      have := H.step 0
      rw [ht, show Q 1 = Q (0 + 1) from rfl, this]
      simp [wd]; ring
    -- decomposition in the basis of the two sides
    have hs := H.step 1
    have hs0 := H.step 0
    have hs2 := H.step 2
    have clos : ℓ 0 • t 0 + ℓ 1 • t 1 + ℓ 2 • t 2 = 0 := by
      have e1 : Q 0 = Q 2 + ℓ 2 • t 2 := hs2
      have e2 : Q 2 = Q 1 + ℓ 1 • t 1 := hs
      have e3 : Q 1 = Q 0 + ℓ 0 • t 0 := hs0
      have : Q 0 = Q 0 + (ℓ 0 • t 0 + ℓ 1 • t 1 + ℓ 2 • t 2) := by
        nth_rewrite 1 [e1, e2, e3]
        abel
      simpa using this
    have p1 := H.pos 1
    have p2 := H.pos 2
    have k0 :
        ℓ 1 * ht Q t 1 w = ℓ 1 * (ℓ 0 * wd (t 0) (t 1)) - ℓ 0 * ht Q t 0 w - ℓ 2 * ht Q t 2 w := by
      have c0 := congrArg (fun z : ℝ² ↦ z 0) clos
      have c1 := congrArg (fun z : ℝ² ↦ z 1) clos
      simp at c0 c1
      rw [h1, h2, ht]
      simp only [wd, PiLp.sub_apply]
      linear_combination (w 1 - Q 0 1) * c0 - (w 0 - Q 0 0) * c1
    have k3 : ℓ 1 * (ℓ 0 * wd (t 0) (t 1)) = ℓ 0 * ℓ 2 * wd (t 2) (t 0) := by
      have c0 := congrArg (fun z : ℝ² ↦ z 0) clos
      have c1 := congrArg (fun z : ℝ² ↦ z 1) clos
      simp at c0 c1
      simp only [wd]
      linear_combination ℓ 0 * (t 0 0 * c1 - t 0 1 * c0)
    have m0 := mul_nonneg p1.le (hw 1)
    have m1 := mul_nonneg p2.le (hw 2)
    have m2 := mul_nonneg pL.le (hw 0)
    have w2 : wd (t 2) (t 0) ≤ 1 := (le_abs_self _).trans ((wd_le (H.nt 2)).trans_eq (H.nt 0))
    have b1 : ht Q t 0 w ≤ L := by
      have : ℓ 0 * ht Q t 0 w ≤ ℓ 0 * ℓ 2 * wd (t 2) (t 0) := by linarith
      have h3 : ℓ 0 * ht Q t 0 w ≤ ℓ 0 * ℓ 2 * 1 := this.trans (by gcongr)
      have h4 : ht Q t 0 w ≤ ℓ 2 := by
        rw [mul_one] at h3
        exact le_of_mul_le_mul_left h3 pL
      exact h4.trans (hL 2)
    have b2 : ht Q t 2 w ≤ L := by
      have : ℓ 2 * ht Q t 2 w ≤ ℓ 0 * ℓ 2 * wd (t 2) (t 0) := by linarith
      have h3 : ℓ 2 * ht Q t 2 w ≤ ℓ 0 * ℓ 2 * 1 := this.trans (by gcongr)
      have h4 : ht Q t 2 w ≤ ℓ 0 := by
        rw [mul_one, mul_comm (ℓ 0)] at h3
        exact le_of_mul_le_mul_left h3 p2
      exact h4.trans (hL 0)
    have e3 : wd (t 2) (t 0) • (w - Q 0) = ht Q t 2 w • t 0 - ht Q t 0 w • t 2 := by
      rw [h2, ht]
      ext j
      fin_cases j <;> simp [wd] <;> ring
    have h5 : wd (t 2) (t 0) * ‖w - Q 0‖ ≤ 2 * L := by
      have h6 := congrArg norm e3
      rw [norm_smul, Real.norm_of_nonneg (g0.le.trans t2)] at h6
      rw [h6]
      refine (norm_sub_le _ _).trans ?_
      rw [norm_smul, norm_smul, H.nt, H.nt, Real.norm_of_nonneg (hw 2), Real.norm_of_nonneg (hw 0)]
      linarith
    rw [le_div_iff₀ g0, mul_comm]
    exact (mul_le_mul_of_nonneg_right t2 (norm_nonneg _)).trans h5
  have h1 := key z hz
  have h2 := key z' hz'
  calc ‖z - z'‖ = ‖(z - Q 0) - (z' - Q 0)‖ := by congr 1; abel
    _ ≤ _ := norm_sub_le _ _
    _ ≤ 2 * L / g + 2 * L / g := add_le_add h1 h2
    _ = _ := by ring

end TriG

end Jt

end Confinement
