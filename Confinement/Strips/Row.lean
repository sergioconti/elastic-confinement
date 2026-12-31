/-
Copyright (c) 2026 Sergio Conti, Francesco Maggi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sergio Conti, Francesco Maggi
-/
import Confinement.Strips.Chain
import Confinement.Strips.RowCrease

/-!
# The row of teeth along the edge

[CM], Section 6.1: `2 n + 1` consecutive teeth, the middle one at the cut. The pair is the rounded
crease plus the sum of the increments of the single teeth (`Th.cap`). Each increment of the scalar
is supported in its tooth; the increment of the vector is a constant multiple of `e₀` on the right
of the tooth, so these constants add up to `(2 n + 1) w₀ λ² / 6`. All constants may depend on `n`.
-/

open MeasureTheory Set Metric Filter Topology
open scoped NNReal

namespace Confinement

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)

/-- The numbers of the teeth. -/
abbrev Jx (n : ℕ) : Type := {i : ℤ // i ∈ Finset.Icc (-(n : ℤ)) n}

lemma Jx.mem {n : ℕ} (i : Jx n) : -(n : ℝ) ≤ (i.1 : ℝ) ∧ (i.1 : ℝ) ≤ n := by
  have := Finset.mem_Icc.1 i.2
  exact ⟨by exact_mod_cast this.1, by exact_mod_cast this.2⟩

lemma Jx.card (n : ℕ) : Fintype.card (Jx n) = 2 * n + 1 := by
  rw [Fintype.card_coe, Int.card_Icc]
  omega

/-- The number of teeth on the left of the tooth `i`. -/
lemma Jx.count {n : ℕ} (i : Jx n) : ∑ m : Jx n, (if m.1 < i.1 then (1 : ℝ) else 0) = i.1 + n := by
  have h1 : ∑ m : Jx n, (if m.1 < i.1 then (1 : ℝ) else 0) =
      ∑ m ∈ Finset.Icc (-(n : ℤ)) n, if m < i.1 then (1 : ℝ) else 0 :=
    Finset.sum_coe_sort (Finset.Icc (-(n : ℤ)) n) fun m ↦ if m < i.1 then (1 : ℝ) else 0
  have h2 : (Finset.Icc (-(n : ℤ)) n).filter (· < i.1) = Finset.Ico (-(n : ℤ)) i.1 := by
    ext m
    have := Finset.mem_Icc.1 i.2
    simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_Ico]
    omega
  have h3 := (Finset.mem_Icc.1 i.2).1
  rw [h1, Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, h2, Int.card_Ico,
    nsmul_one]
  have : ((i.1 - -(n : ℤ)).toNat : ℤ) = i.1 + n := by omega
  exact_mod_cast this

/-- The constants for the teeth. -/
def Cst.row (k : Cst) (n : ℕ) : Cst := k.wd (M := (2 * n + 1) * k.Λ)
    (one_le_mul_of_one_le_of_one_le (by linarith [n.cast_nonneg (α := ℝ)]) k.hΛ)

namespace Th

open Bx

variable {k : Cst} (T : Th k) {n : ℕ}

/-- The centers of the teeth. -/
noncomputable def cc (i : ℤ) : ℝ := 2 * i * T.w₀

/-- The slopes and the height of the tent, seen from the center of a tooth. -/
noncomputable def sL (i : ℤ) : ℝ := if i ≤ 0 then T.sl else -T.sr
noncomputable def sR (i : ℤ) : ℝ := if i < 0 then -T.sl else T.sr
noncomputable def zz (i : ℤ) : ℝ := if i ≤ 0 then T.sl * T.cc i else -(T.sr * T.cc i)

variable {T}

lemma s_le (i : ℤ) : |T.sL i| ≤ k.Λ ∧ |T.sR i| ≤ k.Λ := by
  rw [sL, sR]
  constructor <;> split_ifs <;>
    first | exact T.hsl | exact T.hsr | (rw [abs_neg]; first | exact T.hsl | exact T.hsr)

lemma zz_le (i : Jx n) : |T.zz i.1| ≤ (2 * n + 1) * k.Λ * (T.ε * T.l) := by
  have hw := T.w₀_pos
  have hΛ := k.hΛ
  have h1 : |T.cc i.1| ≤ (2 * n + 1) * T.w₀ := by
    have hi : |(i.1 : ℝ)| ≤ n := abs_le.2 i.mem
    rw [cc, abs_mul, abs_mul, abs_two, abs_of_pos hw]
    gcongr
    linarith
  have key : ∀ s, |s| ≤ k.Λ → |s * T.cc i.1| ≤ (2 * n + 1) * k.Λ * (T.ε * T.l) := fun s hs ↦ by
    rw [abs_mul]
    calc _ ≤ k.Λ * ((2 * n + 1) * T.w₀) := mul_le_mul hs h1 (abs_nonneg _) (by linarith)
      _ = _ := by rw [w₀]; ring
  rw [zz]
  split_ifs
  · exact key _ T.hsl
  · rw [abs_neg]
    exact key _ T.hsr

variable (T) in
/-- The teeth. -/
noncomputable def tooth (i : Jx n) : Th (k.row n) :=
  have h : ∀ {s : ℝ}, |s| ≤ k.Λ → |s| ≤ (2 * n + 1) * k.Λ := fun hs ↦ hs.trans (by
    nlinarith [k.hΛ, n.cast_nonneg (α := ℝ),
        mul_nonneg (n.cast_nonneg (α := ℝ)) (by linarith [k.hΛ] : 0 ≤ k.Λ)])
  T.re (sl := T.sL i.1) (sr := T.sR i.1) (z := T.zz i.1) _ T.hε (h (s_le (T := T) i.1).1)
  (h (s_le (T := T) i.1).2) (zz_le i)

/-- The tooth sees the same width. -/
lemma tooth_ξ (hz : T.z = 0) (i : Jx n) {x : ℝ} (hx : |x - T.cc i.1| < 7 / 4 * T.w₀) :
    (T.tooth i).ξ (x - T.cc i.1) = T.ξ x ∧ (T.tooth i).ξ₁ (x - T.cc i.1) = T.ξ₁ x := by
  have hw := T.w₀_pos
  obtain ⟨x1, x2⟩ := abs_lt.1 hx
  have e1 : (T.tooth i).sl = T.sL i.1 := rfl
  have e2 : (T.tooth i).sr = T.sR i.1 := rfl
  have e3 : (T.tooth i).z = T.zz i.1 := rfl
  have e4 : (T.tooth i).ε = T.ε := rfl
  rcases lt_trichotomy i.1 0 with h | h | h
  · have h' : (i.1 : ℝ) ≤ -1 := by exact_mod_cast (by omega : i.1 ≤ -1)
    have hc : T.cc i.1 ≤ -(2 * T.w₀) := by rw [cc]; nlinarith
    obtain ⟨a1, a2⟩ := (T.tooth i).ξ_lin
        (by rw [e1, e2, sL, sR, ite_eq_left h.le, ite_eq_left h, add_neg_cancel]) (x - T.cc i.1)
    obtain ⟨b1, b2⟩ := T.ξ_left (x := x) (by linarith)
    rw [a1, a2, b1, b2, e1, e3, e4, sL, zz, ite_eq_left h.le, ite_eq_left h.le, hz]
    constructor <;> ring
  · have hc : T.cc i.1 = 0 := by rw [cc, h]; simp
    have f1 : (T.tooth i).sl = T.sl := by rw [e1, sL, h]; simp
    have f2 : (T.tooth i).sr = T.sr := by rw [e2, sR, h]; simp
    have f3 : (T.tooth i).z = T.z := by rw [e3, zz, hc, hz]; simp
    have f4 : (T.tooth i).w₀ = T.w₀ := rfl
    have f5 : (T.tooth i).l = T.l := rfl
    rw [hc, sub_zero]
    constructor
    · rw [ξ, ξ, ω, ω, f1, f2, f3, f4, e4]
    · rw [ξ₁, ξ₁, ω₁, ω₁, f1, f2, f4, f5]
  · have h' : (1 : ℝ) ≤ i.1 := by exact_mod_cast (by omega : 1 ≤ i.1)
    have hc : 2 * T.w₀ ≤ T.cc i.1 := by rw [cc]; nlinarith
    obtain ⟨a1, a2⟩ := (T.tooth i).ξ_lin (by
      rw [e1, e2, sL, sR, ite_eq_right (not_le.2 h), ite_eq_right (not_lt.2 h.le), neg_add_cancel])
        (x - T.cc i.1)
    obtain ⟨b1, b2⟩ := T.ξ_right (x := x) (by linarith)
    rw [a1, a2, b1, b2, e1, e3, e4, sL, zz, ite_eq_right (not_le.2 h), ite_eq_right (not_le.2 h),
      hz]
    constructor <;> ring

variable (T) in
/-- The point in the coordinates of a tooth, and its first coordinate. -/
noncomputable def shi (i : Jx n) (q : ℝ²) : ℝ² := sh (T.cc i.1) q

variable (T) in
noncomputable def Xi (i : Jx n) (q : ℝ²) : ℝ := (T.tooth i).X (T.shi i q)

lemma Xi_eq (i : Jx n) (q : ℝ²) : T.Xi i q = q 0 / T.w₀ - 2 * i.1 := by
  have hw := T.w₀_pos.ne'
  change (sh (T.cc i.1) q) 0 / T.w₀ = _
  rw [sh_zero, cc]
  field_simp

lemma continuous_Xi (i : Jx n) : Continuous (T.Xi i) :=
  (continuous_X (T := T.tooth i)).comp (continuous_sh _)

lemma tooth_HZ (hz : T.z = 0) (i : Jx n) {q : ℝ²} (hX : |T.Xi i q| < 7 / 4) :
    (T.tooth i).H (T.shi i q) = T.H q ∧ ∀ j, (T.tooth i).Z j (T.shi i q) = T.Z j q := by
  have hw := T.w₀_pos
  have hx : |q 0 - T.cc i.1| < 7 / 4 * T.w₀ := by
    rw [Xi_eq] at hX
    have e : q 0 - T.cc i.1 = (q 0 / T.w₀ - 2 * i.1) * T.w₀ := by rw [cc]; field_simp
    rw [e, abs_mul, abs_of_pos hw]
    gcongr
  obtain ⟨h1, h2⟩ := tooth_ξ hz i hx
  exact HZ_shift rfl rfl rfl h1 h2

/-- The other teeth are on the left or on the right. -/
lemma Xi_other {i m : Jx n} {q : ℝ²} (h : |T.Xi i q| ≤ 1)
    (hm : m ≠ i) : (m.1 < i.1 ∧ 1 ≤ T.Xi m q) ∨ (i.1 < m.1 ∧ T.Xi m q ≤ -1) := by
  obtain ⟨h1, h2⟩ := abs_le.1 h
  rw [Xi_eq] at h1 h2 ⊢
  rcases lt_or_gt_of_ne fun h ↦ hm (Subtype.ext h) with h | h
  · have : (m.1 : ℝ) + 1 ≤ i.1 := by exact_mod_cast h
    exact .inl ⟨h, by linarith⟩
  · have : (i.1 : ℝ) + 1 ≤ m.1 := by exact_mod_cast h
    exact .inr ⟨h, by linarith⟩

/-! ### The region -/

variable (T) in
/-- The union of the teeth. -/
def Ωr (n : ℕ) : Set ℝ² := {q | ∃ i : Jx n, T.shi i q ∈ (T.tooth i).Ω}

variable (T) in
/-- The function `β`. -/
noncomputable def βr (n : ℕ) (q : ℝ²) : ℝ := ∑ i : Jx n, (T.tooth i).β (T.shi i q)

lemma isOpen_Ωr : IsOpen (T.Ωr n) := by
  have : T.Ωr n = ⋃ i : Jx n, T.shi i ⁻¹' (T.tooth i).Ω := by ext; simp [Ωr]
  rw [this]
  exact isOpen_iUnion fun i ↦ isOpen_Ω.preimage (continuous_sh _)

lemma βr_zero {q : ℝ²} (h : q ∉ T.Ωr n) : T.βr n q = 0 :=
  Finset.sum_eq_zero fun i _ ↦ β_zero fun hi ↦ h ⟨i, hi⟩

lemma βr_eq {i : Jx n} {q : ℝ²} (h : |T.Xi i q| ≤ 1) : T.βr n q = (T.tooth i).β (T.shi i q) :=
  Finset.sum_eq_single_of_mem i (Finset.mem_univ i) fun m _ hm ↦ β_zero fun hq ↦ by
    have h1 : |T.Xi m q| < 1 := hq.1
    obtain ⟨h2, h3⟩ := abs_lt.1 h1
    rcases Xi_other h hm with h4 | h4 <;> linarith [h4.2]

lemma βr_pos {q : ℝ²} (h : q ∈ T.Ωr n) : 0 < T.βr n q := by
  obtain ⟨i, hi⟩ := h
  have h1 : |T.Xi i q| < 1 := hi.1
  rw [βr_eq h1.le]
  exact β_pos hi

lemma βr_le (q : ℝ²) : T.βr n q ≤ T.l := by
  by_cases h : q ∈ T.Ωr n
  · obtain ⟨i, hi⟩ := h
    have h1 : |T.Xi i q| < 1 := hi.1
    rw [βr_eq h1.le]
    have h2 : max (min (1 - |(T.tooth i).X (T.shi i q)|)
        (((T.tooth i).xb (T.shi i q) - |T.shi i q 1|) / (T.tooth i).w₀)) 0 ≤ 1 :=
      max_le ((min_le_left _ _).trans (by linarith [abs_nonneg ((T.tooth i).X (T.shi i q))]))
        zero_le_one
    exact mul_le_of_le_one_right T.hl.le h2
  · rw [βr_zero h]
    exact T.hl.le

lemma βr_lip (hT : ∀ i : Jx n, (T.tooth i).Sm)
    (q q' : ℝ²) : |T.βr n q - T.βr n q'| ≤ (2 * n + 1) * 2 / T.ε * ‖q - q'‖ := by
  rw [βr, βr, ← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans
      ((Finset.sum_le_sum (g := fun _ ↦ 2 / T.ε * ‖q - q'‖) fun i _ ↦ ?_).trans (le_of_eq ?_))
  · have := β_lip (hT i) (T.shi i q) (T.shi i q')
    rwa [shi, shi, sh_sub] at this
  · rw [Finset.sum_const, Finset.card_univ, Jx.card, nsmul_eq_mul]
    push_cast
    ring

/-! ### The pair -/

variable (T) in
/-- The increment of a tooth. -/
noncomputable def DG (G : Jx n → ℝ² → ℝ) (i : Jx n) (q : ℝ²) : ℝ :=
  G i (T.shi i q) - (T.tooth i).H (T.shi i q)

variable (T) in noncomputable def DV (V : Jx n → Fin 2 → ℝ² → ℝ) (j : Fin 2) (i : Jx n)
    (q : ℝ²) : ℝ := V i j (T.shi i q) - (T.tooth i).Z j (T.shi i q)

variable (T) in
/-- The pair with all teeth. -/
noncomputable def rG (G : Jx n → ℝ² → ℝ) (q : ℝ²) : ℝ := T.H q + ∑ i, T.DG G i q

variable (T) in noncomputable def rV (V : Jx n → Fin 2 → ℝ² → ℝ) (j : Fin 2) (q : ℝ²) : ℝ :=
  T.Z j q + ∑ i, T.DV V j i q

variable (T) in
/-- The translation of the vector on the right of `m` teeth. -/
noncomputable def stp (m : ℝ) (j : Fin 2) : ℝ := if j = 0 then m * (T.w₀ * T.l ^ 2 / 6) else 0

lemma bR_left {X : ℝ} (h : X ≤ -1) : bR X = 0 := by
  rcases bump_cases X with h' | ⟨h', -, -, e, -⟩ | h' | h' | h'
  · exact h'.2.2.2.1
  · rw [e, le_antisymm h h'.1]
    norm_num
  all_goals linarith

lemma bR_right {X : ℝ} (h : 1 ≤ X) : bR X = 1 / 6 := by
  rcases bump_cases X with h' | h' | h' | ⟨h', -, -, e, -⟩ | h'
  · linarith
  · linarith
  · linarith
  · rw [e, le_antisymm h'.2 h]
    norm_num
  · exact h'.2.2.2.1

variable {c C A K : ℝ} {G : Jx n → ℝ² → ℝ} {V : Jx n → Fin 2 → ℝ² → ℝ}

lemma D_out (h : ∀ i, Tooth (T.tooth i) c C A K (G i) (V i))
    {i : Jx n} {q : ℝ²} (hX : 1 ≤ |T.Xi i q|) :
    T.DG G i q = 0 ∧ ∀ j, T.DV V j i q = if j = 0 then T.w₀ * T.l ^ 2 * bR (T.Xi i q) else 0 := by
  obtain ⟨h1, h2⟩ := (h i).crease (T.shi i q) hX
  refine ⟨by rw [DG, h1, sub_self], fun j ↦ ?_⟩
  rw [DV, h2, add_sub_cancel_left]
  rfl

/-- In the strip of a tooth the pair is the one of the tooth, up to a constant. -/
lemma row_eq (hz : T.z = 0) (h : ∀ i, Tooth (T.tooth i) c C A K (G i) (V i))
    {i : Jx n} {q : ℝ²} (hX : |T.Xi i q| ≤ 1) :
    T.rG G q = G i (T.shi i q) ∧ ∀ j, T.rV V j q = V i j (T.shi i q) + T.stp (i.1 + n) j := by
  obtain ⟨e1, e2⟩ := tooth_HZ hz i (q := q) (by linarith)
  have hm : ∀ m, m ≠ i → 1 ≤ |T.Xi m q| := fun m hm ↦ by
    rcases Xi_other hX hm with h | h
    · exact h.2.trans (le_abs_self _)
    · exact le_abs.2 (.inr (by linarith [h.2]))
  refine ⟨?_, fun j ↦ ?_⟩
  · rw [rG, Finset.sum_eq_single_of_mem i (Finset.mem_univ i) fun m _ hmi ↦ (D_out h (hm m hmi)).1,
      DG, e1]
    ring
  · have e3 : ∀ m, T.DV V j m q = (if m = i then V i j (T.shi i q) - T.Z j q else 0) +
        T.stp (if m.1 < i.1 then 1 else 0) j := fun m ↦ by
      by_cases hmi : m = i
      · subst hmi
        rw [DV, e2, ite_eq_left rfl, stp]
        simp
      · rw [(D_out h (hm m hmi)).2 j, ite_eq_right hmi, zero_add, stp]
        rcases Xi_other hX hmi with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · rw [bR_right h2, ite_eq_left h1]
          split_ifs <;> ring
        · rw [bR_left h2, ite_eq_right (not_lt.2 h1.le)]
          split_ifs <;> ring
    have e4 : ∑ m : Jx n, T.stp (if m.1 < i.1 then 1 else 0) j = T.stp (i.1 + n) j := by
      simp only [stp]
      split_ifs
      · rw [← Finset.sum_mul, Jx.count]
      · simp
    rw [rV, Finset.sum_congr rfl fun m _ ↦ e3 m, Finset.sum_add_distrib,
      Finset.sum_ite_eq' Finset.univ i, e4]
    simp
    ring

/-- Outside of the row the pair is the crease, up to a constant. -/
lemma row_out (h : ∀ i, Tooth (T.tooth i) c C A K (G i) (V i)) {q : ℝ²} :
    (q 0 ≤ -((2 * n + 1) * T.w₀) → T.rG G q = T.H q ∧ ∀ j, T.rV V j q = T.Z j q) ∧ ((2 * n + 1) *
    T.w₀ ≤ q 0 → T.rG G q = T.H q ∧ ∀ j, T.rV V j q = T.Z j q + T.stp (2 * n + 1) j) := by
  have hw := T.w₀_pos
  constructor
  · intro hq
    have hm : ∀ m : Jx n, T.Xi m q ≤ -1 := fun m ↦ by
      have : q 0 / T.w₀ ≤ -(2 * n + 1) := by rw [div_le_iff₀ hw]; linarith
      rw [Xi_eq]
      linarith [m.mem.1]
    have ha : ∀ m : Jx n, 1 ≤ |T.Xi m q| := fun m ↦ le_abs.2 (.inr (by linarith [hm m]))
    refine ⟨by rw [rG, Finset.sum_eq_zero fun m _ ↦ (D_out h (ha m)).1, add_zero], fun j ↦ ?_⟩
    rw [rV, Finset.sum_eq_zero fun m _ ↦ ?_, add_zero]
    rw [(D_out h (ha m)).2 j, bR_left (hm m)]
    simp
  · intro hq
    have hm : ∀ m : Jx n, 1 ≤ T.Xi m q := fun m ↦ by
      have : 2 * n + 1 ≤ q 0 / T.w₀ := by rwa [le_div_iff₀ hw]
      rw [Xi_eq]
      linarith [m.mem.2]
    have ha : ∀ m : Jx n, 1 ≤ |T.Xi m q| := fun m ↦ (hm m).trans (le_abs_self _)
    refine ⟨by rw [rG, Finset.sum_eq_zero fun m _ ↦ (D_out h (ha m)).1, add_zero], fun j ↦ ?_⟩
    rw [rV, Finset.sum_congr rfl fun m _ ↦ ((D_out h (ha m)).2 j).trans (by rw [bR_right (hm m)]),
      Finset.sum_const, Finset.card_univ, Jx.card, stp, nsmul_eq_mul]
    push_cast
    split_ifs <;> ring

/-- The properties of the row. -/
structure Row (T : Th k) (n : ℕ) (c C A K : ℝ) (G : ℝ² → ℝ) (V : Fin 2 → ℝ² → ℝ) : Prop where
  /-- the crease on the left and on the right -/
  left : ∀ q : ℝ², q 0 ≤ -((2 * n + 1) * T.w₀) → G q = T.H q ∧ ∀ j, V j q = T.Z j q
  right :
    ∀ q : ℝ², (2 * n + 1) * T.w₀ ≤ q 0 → G q = T.H q ∧ ∀ j, V j q = T.Z j q + T.stp (2 * n + 1) j
  /-- the exterior cylinders -/
  cyl : ∀ (i : Jx n) (q : ℝ²), |T.Xi i q| ≤ 1 → (T.tooth i).xb (T.shi i q) ≤ |q 1| →
    G q = (T.tooth i).cG (T.shi i q) ∧ ∀ j, V j q = (T.tooth i).cV j (T.shi i q) + T.stp (i.1 + n) j
  /-- the exterior cylinders together: this is the chain of Lemma 6.2 -/
  strip : ∀ q : ℝ², |q 0| ≤ (2 * n + 1) * T.w₀ → 2 * T.ε ≤ |q 1| →
    G q = T.d * |q 1| + T.σ * (T.w₀ * T.l) * chainΦ n (q 0 / T.w₀) ∧
    V 0 q = T.w₀ * T.l ^ 2 * ∑ m ∈ Finset.Icc (-(n : ℤ)) n, bR (q 0 / T.w₀ - 2 * m) ∧
    V 1 q = T.d ^ 2 * q 1 + 2 * T.d * (T.σ * (T.w₀ * T.l) * chainΦ n (q 0 / T.w₀)) * ss (q 1)
  /-- the teeth are in a strip of width `2 ε` -/
  bdd : ∀ q ∈ T.Ωr n, |q 0| < (2 * n + 1) * T.w₀ ∧ |q 1| < 2 * T.ε
  lip : ∀ q : ℝ², |q 0| ≤ 1 / (4 * k.Λ) → Lp K G q ∧ ∀ j, Lp K (V j) q
  /-- at the end of a tooth the scalar agrees with the one of the cylinder to second order -/
  near : ∀ (i : Jx n) (q : ℝ²), |T.Xi i q| ≤ 3 / 8 → |q 1| < (T.tooth i).xb (T.shi i q) →
    (T.tooth i).xb (T.shi i q) - |q 1| < 3 * T.w₀ →
    |G q - (T.tooth i).cG (T.shi i q)| ≤ A * (T.l / T.w₀) * ((T.tooth i).xb (T.shi i q) - |q 1|) ^ 2
  β_lip : ∀ q q', |T.βr n q - T.βr n q'| ≤ A / T.ε * ‖q - q'‖
  /-- the second derivatives of the scalar, also outside of the teeth -/
  hess : ∀ q : ℝ²,
    |q 0| ≤ 1 / (4 * k.Λ) → (∀ᶠ z in 𝓝 q, DifferentiableAt ℝ G z) ∧ Lp (A / T.ε) (fderiv ℝ G) q
  defect : ∀ᵐ q, q ∈ T.Ωr n →
    ∀ d : ℝ², c * T.βr n q ^ 2 * ‖d‖ ^ 2 ≤ qs G V q d ∧ qs G V q d ≤ C * T.βr n q ^ 2 * ‖d‖ ^ 2
  exact : ∀ᵐ q : ℝ², |q 0| ≤ 1 / (4 * k.Λ) → q ∉ T.Ωr n → ∀ d, qs G V q d = 0

lemma qs_add_const {F : ℝ² → ℝ} {W W' : Fin 2 → ℝ² → ℝ}
    {F' : ℝ² → ℝ} {q : ℝ²} {a : Fin 2 → ℝ} (h : F' =ᶠ[𝓝 q] F)
    (hV : ∀ j, W' j =ᶠ[𝓝 q] fun z ↦ W j z + a j) (d : ℝ²) : qs F' W' q d = qs F W q d := by
  rw [qs_congr h hV]
  simp only [qs, fderiv_add_const]

/-- The pair near an interior point of the strip of a tooth. -/
lemma row_ev (hz : T.z = 0) (h : ∀ i, Tooth (T.tooth i) c C A K (G i) (V i)) {i : Jx n}
    {q : ℝ²} (hX : |T.Xi i q| < 1) : T.rG G =ᶠ[𝓝 q] (fun z ↦ G i (T.shi i z)) ∧
    ∀ j, T.rV V j =ᶠ[𝓝 q] fun z ↦ V i j (T.shi i z) + T.stp (i.1 + n) j := by
  have hev : ∀ᶠ z in 𝓝 q, |T.Xi i z| < 1 :=
    (continuous_Xi i).abs.continuousAt.eventually_lt continuousAt_const hX
  exact ⟨hev.mono fun z hz' ↦ (row_eq hz h hz'.le).1,
    fun j ↦ hev.mono fun z hz' ↦ (row_eq hz h hz'.le).2 j⟩

lemma row_defect (hz : T.z = 0) (h : ∀ i, Tooth (T.tooth i) c C A K (G i) (V i)) :
    ∀ᵐ q, q ∈ T.Ωr n → ∀ d : ℝ², c * T.βr n q ^ 2 * ‖d‖ ^ 2 ≤ qs (T.rG G) (T.rV V) q d ∧
    qs (T.rG G) (T.rV V) q d ≤ C * T.βr n q ^ 2 * ‖d‖ ^ 2 := by
  have h1 : ∀ᵐ q, ∀ i : Jx n, T.shi i q ∈ (T.tooth i).Ω →
      ∀ d : ℝ², c * (T.tooth i).β (T.shi i q) ^ 2 * ‖d‖ ^ 2 ≤ qs (G i) (V i) (T.shi i q) d ∧
      qs (G i) (V i) (T.shi i q) d ≤ C * (T.tooth i).β (T.shi i q) ^ 2 * ‖d‖ ^ 2 :=
    ae_all_iff.2 fun i ↦ ae_shift (h i).defect _
  filter_upwards [h1] with q hq hqΩ d
  obtain ⟨i, hi⟩ := hqΩ
  have hX : |T.Xi i q| < 1 := hi.1
  obtain ⟨e1, e2⟩ := row_ev hz h hX
  rw [qs_add_const e1 e2, βr_eq hX.le]
  have := qs_shift (G i) (V i) (T.cc i.1) q d
  change qs (fun z ↦ G i (T.shi i z)) (fun j z ↦ V i j (T.shi i z)) q d = _ at this
  rw [this]
  exact hq i hi d

/-- The second derivatives of the crease, also far from the teeth. -/
theorem crease_jet_far (k : Cst) : ∃ δ K : ℝ,
    0 < δ ∧ 0 ≤ K ∧ ∀ T : Th k, T.z = 0 → T.ε / T.l ^ 3 ≤ δ → ∀ q : ℝ², |q 0| ≤ 1 / (4 * k.Λ) →
    (∀ᶠ z in 𝓝 q, DifferentiableAt ℝ T.H z) ∧ Lp (K / T.ε) (fderiv ℝ T.H) q := by
  have hΛ := k.hΛ
  have hM : 1 ≤ 2 * k.Λ := by linarith
  obtain ⟨K₁, hK₁, h1⟩ := crease_jet k
  obtain ⟨K₂, hK₂, h2⟩ := crease_jet (k.wd hM)
  have s1 : 0 < small k := by linarith [small_ge k]
  have s2 : 0 < small (k.wd hM) := by linarith [small_ge (k.wd hM), (k.wd hM).hΛ]
  refine ⟨min (1 / (4 * small k)) (1 / (8 * small (k.wd hM))),
    K₁ + 2 * K₂, by positivity, by positivity, fun T hz hδ q hq ↦ ?_⟩
  have hw := T.w₀_pos
  have hε := T.hε
  have hl := T.hl
  rcases lt_or_ge |T.X q| (3 / 2) with hX | hX
  · obtain ⟨g1, g2⟩ := h1 T (by
      have := hδ.trans (min_le_left _ _)
      rw [le_div_iff₀ (by positivity)] at this
      change small k * (T.ε / T.l ^ 3) ≤ 1 / 4
      linarith) q hX
    exact ⟨g1, g2.mono (by gcongr; linarith)⟩
  · have hx : T.w₀ ≤ |q 0| := by
      rw [X, abs_div, abs_of_pos hw, le_div_iff₀ hw] at hX
      linarith
    obtain ⟨s, a1, a2, a3, -⟩ := T.width hz hq (by linarith)
    obtain ⟨a4, a5⟩ := abs_le.1 a2
    have hp : 0 < 1 + s * q 0 := by linarith
    have hs : |s / (1 + s * q 0)| ≤ 2 * k.Λ := by
      rw [abs_div, abs_of_pos hp, div_le_iff₀ hp]
      nlinarith
    obtain ⟨T', hT'⟩ : ∃ T' : Th (k.wd hM), T' = T.re hM (ε := T.ε * (1 + s * q 0))
        (sl := s / (1 + s * q 0)) (sr := -(s / (1 + s * q 0))) (z := 0) (by positivity) hs
        (by rw [abs_neg]; exact hs) (by rw [abs_zero]; positivity) := ⟨_, rfl⟩
    have hsm : T'.Sm := by
      have := hδ.trans (min_le_right _ _)
      rw [le_div_iff₀ (by positivity)] at this
      have e1 : T'.ε / T'.l ^ 3 = T.ε / T.l ^ 3 * (1 + s * q 0) := by
        rw [hT']
        change T.ε * (1 + s * q 0) / T.l ^ 3 = _
        ring
      change small (k.wd hM) * (T'.ε / T'.l ^ 3) ≤ 1 / 4
      rw [e1]
      have h0 : 0 < T.ε / T.l ^ 3 := by positivity
      calc _ ≤ small (k.wd hM) * (T.ε / T.l ^ 3 * 2) := by gcongr; linarith
        _ ≤ _ := by linarith
    obtain ⟨g1, g2⟩ := h2 T' hsm (sh (q 0) q) (by rw [X, sh_zero, sub_self, zero_div]; norm_num)
    have d1 : T'.ε = T.ε * (1 + s * q 0) := by rw [hT']; rfl
    have hev : ∀ᶠ z in 𝓝 q, T.H z = T'.H (sh (q 0) z) := by
      have hc : Tendsto (fun z : ℝ² ↦ z 0 - q 0) (𝓝 q) (𝓝 0) := by
        have : ContinuousAt (fun z : ℝ² ↦ z 0 - q 0) q :=
          ((co 0).continuous.sub continuous_const).continuousAt
        simpa [ContinuousAt] using this
      filter_upwards [hc.eventually a3] with z hz'
      obtain ⟨b1, b2⟩ := hz' hx
      rw [add_sub_cancel] at b1 b2
      obtain ⟨c1, c2⟩ := T'.ξ_lin (by rw [hT']; exact add_neg_cancel _) (z 0 - q 0)
      have d2 : T'.sl = s / (1 + s * q 0) := by rw [hT']; rfl
      have d3 : T'.z = 0 := by rw [hT']; rfl
      exact (HZ_shift (T' := T') (T := T) (c := q 0) (q := z) (by rw [hT']; rfl) (by rw [hT']; rfl)
          (by rw [hT']; rfl) (by
          rw [c1, b1, d1, d2, d3]
          field_simp
          ring) (by
          rw [c2, b2, d1, d2]
          field_simp)).1.symm
    refine jet_congr hev ⟨?_, ?_⟩
    · filter_upwards [(continuous_sh (q 0)).continuousAt.eventually g1] with z hz'
      exact hz'.comp z ((differentiable_id.add_const _) z)
    · rw [fderiv_shift]
      refine (Lp.shift g2).mono ?_
      rw [d1, div_le_div_iff₀ (by positivity) hε]
      calc K₂ * T.ε ≤ 2 * K₂ * (T.ε * (1 / 2)) + 0 := by linarith
        _ ≤ 2 * K₂ * (T.ε * (1 + s * q 0)) + K₁ * (T.ε * (1 + s * q 0)) := by
          gcongr <;> first | positivity | linarith
        _ = _ := by ring

/-- **The second derivatives of the scalar**: each tooth adds a function with bounded second
derivatives to the crease. -/
lemma row_hess {K₁ K₂ : ℝ} (hA : 0 ≤ A) (hK₁ : 0 ≤ K₁)
    (h : ∀ i, Tooth (T.tooth i) c C A K (G i) (V i)) {q : ℝ²}
    (h1 : ∀ i : Jx n, |T.Xi i q| < 3 / 2 → (∀ᶠ z in 𝓝 (T.shi i q),
    DifferentiableAt ℝ (T.tooth i).H z) ∧ Lp (K₁ / T.ε) (fderiv ℝ (T.tooth i).H) (T.shi i q))
    (h2 : (∀ᶠ z in 𝓝 q, DifferentiableAt ℝ T.H z) ∧ Lp (K₂ / T.ε) (fderiv ℝ T.H) q) :
    (∀ᶠ z in 𝓝 q, DifferentiableAt ℝ (T.rG G) z) ∧
    Lp ((K₂ + (2 * n + 1) * (A + K₁)) / T.ε) (fderiv ℝ (T.rG G)) q := by
  have hε := T.hε
  have hcard : ((Finset.univ : Finset (Jx n)).card : ℝ) = 2 * n + 1 := by
    rw [Finset.card_univ, Jx.card]
    push_cast
    ring
  have key : ∀ i : Jx n, (∀ᶠ z in 𝓝 q, DifferentiableAt ℝ (T.DG G i) z) ∧
      Lp ((A + K₁) / T.ε) (fderiv ℝ (T.DG G i)) q := fun i ↦ by
    rcases lt_or_ge |T.Xi i q| (3 / 2) with hX | hX
    · obtain ⟨a1, a2⟩ := (h i).hess _ hX
      obtain ⟨b1, b2⟩ := h1 i hX
      have a2 : Lp (A / T.ε) (fderiv ℝ (G i)) (T.shi i q) := a2
      have c1 : ∀ᶠ z in 𝓝 (T.shi i q), DifferentiableAt ℝ (fun z ↦ G i z - (T.tooth i).H z) z := by
        filter_upwards [a1, b1] with z z1 z2 using z1.sub z2
      have c2 : Lp ((A + K₁) / T.ε) (fderiv ℝ fun z ↦ G i z - (T.tooth i).H z) (T.shi i q) := by
        refine ((a2.sub b2).mono (le_of_eq (by ring))).congr ?_
        filter_upwards [a1, b1] with z z1 z2 using fderiv_fun_sub z1 z2
      have e : T.DG G i = fun z ↦ (fun z ↦ G i z - (T.tooth i).H z) (T.shi i z) := rfl
      rw [e]
      refine ⟨?_, ?_⟩
      · filter_upwards [(continuous_sh (T.cc i.1)).continuousAt.eventually c1] with z hz'
        exact hz'.comp z ((differentiable_id.add_const _) z)
      · have : fderiv ℝ (fun z ↦ (fun z ↦ G i z - (T.tooth i).H z) (T.shi i z)) =
            fun q ↦ fderiv ℝ (fun z ↦ G i z - (T.tooth i).H z) (T.shi i q) :=
          fderiv_shift (fun z ↦ G i z - (T.tooth i).H z) (T.cc i.1)
        rw [this]
        exact Lp.shift c2
    · have hev : ∀ᶠ z in 𝓝 q, T.DG G i z = 0 :=
        (continuousAt_const.eventually_lt (continuous_Xi i).abs.continuousAt
          (by linarith : 1 < |T.Xi i q|)).mono fun z h' ↦ (D_out h h'.le).1
      refine jet_congr (F := fun _ ↦ 0) hev ⟨.of_forall fun z ↦ differentiableAt_const _, ?_⟩
      simp only [fderiv_fun_const]
      exact (lp_const _).mono (by positivity)
  have hall : ∀ᶠ z in 𝓝 q, ∀ i : Jx n, DifferentiableAt ℝ (T.DG G i) z :=
    eventually_all.2 fun i ↦ (key i).1
  constructor
  · filter_upwards [h2.1, hall] with z z1 z2
    exact z1.add (DifferentiableAt.fun_sum fun i _ ↦ z2 i)
  · have hs : Lp (((Finset.univ : Finset (Jx n)).card : ℝ) * ((A + K₁) / T.ε))
        (fun z ↦ ∑ i, fderiv ℝ (T.DG G i) z) q := by
      have : ∀ s : Finset (Jx n), Lp ((s.card : ℝ) * ((A + K₁) / T.ε))
          (fun z ↦ ∑ i ∈ s, fderiv ℝ (T.DG G i) z) q := fun s ↦ by
        classical
        induction s using Finset.induction_on with
        | empty => simpa using lp_const (0 : ℝ² →L[ℝ] ℝ)
        | insert a s ha ih =>
          simp only [Finset.sum_insert ha, Finset.card_insert_of_notMem ha]
          exact ((key a).2.add ih).mono (le_of_eq (by push_cast; ring))
      exact this _
    rw [hcard] at hs
    refine ((h2.2.add hs).mono (le_of_eq (by ring))).congr ?_
    filter_upwards [h2.1, hall] with z z1 z2
    have := fderiv_fun_add z1 (DifferentiableAt.fun_sum (u := Finset.univ) fun i _ ↦ z2 i)
    rw [fderiv_fun_sum fun i _ ↦ z2 i] at this
    exact this

lemma row_exact (hz : T.z = 0) (hT : ∀ i : Jx n, (T.tooth i).Sm)
    (h : ∀ i, Tooth (T.tooth i) c C A K (G i) (V i)) :
    ∀ᵐ q : ℝ², |q 0| ≤ 1 / (4 * k.Λ) → q ∉ T.Ωr n → ∀ d, qs (T.rG G) (T.rV V) q d = 0 := by
  have hw := T.w₀_pos
  have hd : ∀ i : Jx n, Differentiable ℝ fun x : ℝ ↦ T.ε * (T.tooth i).ωb (x / T.w₀) := fun i ↦ by
    unfold ωb
    fun_prop
  have h1 :
      ∀ᵐ q : ℝ², ∀ i : Jx n, T.shi i q 1 ≠ T.ε * (T.tooth i).ωb (T.shi i q 0 / T.w₀) ∧ T.shi i q 1 ≠
      -(T.ε * (T.tooth i).ωb (T.shi i q 0 / T.w₀)) ∧ T.shi i q 0 ≠ T.w₀ ∧ T.shi i q 0 ≠ -T.w₀ :=
    ae_all_iff.2 fun i ↦ (ae_shift (ae_graph (hd i)) _).and ((ae_shift (ae_graph (hd i).neg) _).and
      ((ae_shift (ae_vert _) _).and (ae_shift (ae_vert _) _)))
  filter_upwards [h1] with q hq hq0 hqΩ d
  by_cases hi : ∃ i : Jx n, |T.Xi i q| < 1
  · obtain ⟨i, hX⟩ := hi
    have hX2 : |(T.tooth i).X (T.shi i q)| < 2 := lt_trans hX one_lt_two
    have hy : (T.tooth i).xb (T.shi i q) < |T.shi i q 1| := by
      refine lt_of_le_of_ne (not_lt.1 fun h' ↦ hqΩ ⟨i, hX, h'⟩) fun h' ↦ ?_
      have h' : |T.shi i q 1| = T.ε * (T.tooth i).ωb (T.shi i q 0 / T.w₀) := h'.symm
      rcases abs_choice (T.shi i q 1) with h2 | h2 <;> rw [h2] at h'
      · exact (hq i).1 h'
      · exact (hq i).2.1 (by linarith)
    have hxb : 0 < (T.tooth i).xb (T.shi i q) := mul_pos T.hε (by linarith [(ωb_pos (hT i) hX2).1])
    have hc1 : Continuous (T.tooth i).xb := by
      unfold xb ωb
      have := continuous_X (T := T.tooth i)
      fun_prop
    have hev :
        ∀ᶠ z in 𝓝 (T.shi i q), G i z = (T.tooth i).cG z ∧ ∀ j, V i j z = (T.tooth i).cV j z := by
      filter_upwards [(continuous_X (T := T.tooth i)).abs.continuousAt.eventually_lt
          continuousAt_const hX,
          hc1.continuousAt.eventually_lt (co 1).continuous.abs.continuousAt hy] with z h2 h3
      exact (h i).cyl z (fun h4 ↦ absurd h4.2 (not_lt.2 (le_of_lt h3))) h2
    obtain ⟨e1, e2⟩ := row_ev hz h hX
    rw [qs_add_const e1 e2]
    have := qs_shift (G i) (V i) (T.cc i.1) q d
    change qs (fun z ↦ G i (T.shi i z)) (fun j z ↦ V i j (T.shi i z)) q d = _ at this
    rw [this]
    change qs (G i) (V i) (T.shi i q) d = 0
    rw [qs_congr (hev.mono fun z h' ↦ h'.1) (fun j ↦ hev.mono fun z h' ↦ h'.2 j)]
    exact cyl_exact _ (abs_pos.1 (hxb.trans hy)) d
  · push Not at hi
    have h2 : ∀ i : Jx n, 1 < |T.Xi i q| := fun i ↦ lt_of_le_of_ne (hi i) fun h' ↦ by
      have h' : |T.shi i q 0 / T.w₀| = 1 := h'.symm
      rw [abs_div, abs_of_pos hw, div_eq_one_iff_eq hw.ne'] at h'
      rcases abs_choice (T.shi i q 0) with h3 | h3 <;> rw [h3] at h'
      · exact (hq i).2.2.1 h'
      · exact (hq i).2.2.2 (by linarith)
    have hev : ∀ᶠ z in 𝓝 q,
        ∀ i : Jx n, (1 < T.Xi i z ∧ 1 < T.Xi i q) ∨ (T.Xi i z < -1 ∧ T.Xi i q < -1) := by
      refine eventually_all.2 fun i ↦ ?_
      rcases lt_abs.1 (h2 i) with h3 | h3
      · filter_upwards [continuousAt_const.eventually_lt (continuous_Xi i).continuousAt h3]
          with z h4 using .inl ⟨h4, h3⟩
      · have h3 : T.Xi i q < -1 := by linarith
        filter_upwards [(continuous_Xi i).continuousAt.eventually_lt continuousAt_const h3]
          with z h4 using .inr ⟨h4, h3⟩
    have hab : ∀ {x : ℝ}, 1 < x ∨ x < -1 → 1 ≤ |x| := fun h ↦ by
      rcases h with h | h
      · exact h.le.trans (le_abs_self _)
      · exact le_abs.2 (.inr (by linarith))
    have e1 : T.rG G =ᶠ[𝓝 q] T.H := hev.mono fun z h3 ↦ by
      rw [rG, Finset.sum_eq_zero fun i _ ↦ (D_out h (hab ((h3 i).imp And.left And.left))).1,
        add_zero]
    have e2 : ∀ j, T.rV V j =ᶠ[𝓝 q] fun z ↦ T.Z j z + ∑ i, T.DV V j i q :=
      fun j ↦ hev.mono fun z h3 ↦ by
      rw [rV]
      congr 1
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [(D_out h (hab ((h3 i).imp And.left And.left))).2 j,
        (D_out h (hab ((h3 i).imp And.right And.right))).2 j]
      rcases h3 i with ⟨a1, a2⟩ | ⟨a1, a2⟩
      · rw [bR_right a1.le, bR_right a2.le]
      · rw [bR_left a1.le, bR_left a2.le]
    rw [qs_add_const (a := fun j ↦ ∑ i, T.DV V j i q) e1 e2]
    refine crease_exact T hz hq0 ?_ d
    have h3 := h2 ⟨0, by simp⟩
    rw [Xi_eq, Int.cast_zero, mul_zero, sub_zero, abs_div, abs_of_pos hw, lt_div_iff₀ hw] at h3
    linarith

lemma row_lip {K₁ K₂ : ℝ} (hK : 0 ≤ K) (hK₁ : 0 ≤ K₁)
    (h : ∀ i, Tooth (T.tooth i) c C A K (G i) (V i)) {q : ℝ²} (h1 : ∀ i : Jx n,
    |T.Xi i q| < 3 / 2 → Lp K₁ (T.tooth i).H (T.shi i q) ∧ ∀ j, Lp K₁ ((T.tooth i).Z j) (T.shi i q))
    (h2 : Lp K₂ T.H q ∧ ∀ j, Lp K₂ (T.Z j) q) : Lp (K₂ + (2 * n + 1) * (K + K₁ + (k.D ^ 2 + 1)))
    (T.rG G) q ∧ ∀ j, Lp (K₂ + (2 * n + 1) * (K + K₁ + (k.D ^ 2 + 1))) (T.rV V j) q := by
  have hD2 : 0 ≤ k.D ^ 2 := sq_nonneg _
  have hcard : ((Finset.univ : Finset (Jx n)).card : ℝ) = 2 * n + 1 := by
    rw [Finset.card_univ, Jx.card]
    push_cast
    ring
  have key : ∀ i : Jx n, Lp (K + K₁ + (k.D ^ 2 + 1)) (T.DG G i) q ∧
      ∀ j, Lp (K + K₁ + (k.D ^ 2 + 1)) (T.DV V j i) q := fun i ↦ by
    rcases lt_or_ge |T.Xi i q| (3 / 2) with hX | hX
    · obtain ⟨a1, a2⟩ := (h i).lip _ hX
      obtain ⟨b1, b2⟩ := h1 i hX
      exact ⟨(Lp.shift (a1.sub b1)).mono (by linarith),
        fun j ↦ (Lp.shift ((a2 j).sub (b2 j))).mono (by linarith)⟩
    · have hev : ∀ᶠ z in 𝓝 q, 1 ≤ |T.Xi i z| :=
        (continuousAt_const.eventually_lt (continuous_Xi i).abs.continuousAt
          (by linarith : 1 < |T.Xi i q|)).mono fun z h' ↦ h'.le
      refine ⟨((lp_const (0 : ℝ)).mono (by positivity)).congr (hev.mono fun z h' ↦ (D_out h h').1),
        Fin.forall_fin_two.2 ⟨?_, ?_⟩⟩
      · have h3 : Lp (k.D ^ 2 + 1) (fun z ↦ T.w₀ * T.l ^ 2 * bR (T.Xi i z)) q :=
          Lp.shift (cyl_lp (T.tooth i) (T.shi i q)).2.1
        exact (h3.mono (by linarith)).congr (hev.mono fun z h' ↦ by rw [(D_out h h').2 0]; simp)
      · exact ((lp_const (0 : ℝ)).mono (by positivity)).congr
          (hev.mono fun z h' ↦ by rw [(D_out h h').2 1]; simp)
  refine ⟨h2.1.add ?_, fun j ↦ (h2.2 j).add ?_⟩
  · rw [← hcard]
    exact Lp.fsum _ fun i _ ↦ (key i).1
  · rw [← hcard]
    exact Lp.fsum _ fun i _ ↦ (key i).2 j

lemma row_cyl (hz : T.z = 0) (hT : ∀ i : Jx n, (T.tooth i).Sm)
    (h : ∀ i, Tooth (T.tooth i) c C A K (G i) (V i)) (i : Jx n) (q : ℝ²) (hX : |T.Xi i q| ≤ 1)
    (hy : (T.tooth i).xb (T.shi i q) ≤ |q 1|) : T.rG G q = (T.tooth i).cG (T.shi i q) ∧
    ∀ j, T.rV V j q = (T.tooth i).cV j (T.shi i q) + T.stp (i.1 + n) j := by
  obtain ⟨e1, e2⟩ := row_eq hz h hX
  have hy' : (T.tooth i).xb (T.shi i q) ≤ |T.shi i q 1| := by rwa [shi, sh_one]
  have key : G i (T.shi i q) = (T.tooth i).cG (T.shi i q) ∧
      ∀ j, V i j (T.shi i q) = (T.tooth i).cV j (T.shi i q) := by
    rcases hX.lt_or_eq with h1 | h1
    · exact (h i).cyl _ (fun h' ↦ absurd h'.2 (not_lt.2 hy')) h1
    · obtain ⟨g1, g2⟩ := (h i).crease (T.shi i q) h1.ge
      obtain ⟨f1, f2⟩ := seam_out (hT i) h1 hy'
      have hL : L 0 (T.tooth i) (T.shi i q) = 0 := by rw [L]; ring
      refine ⟨by rw [g1, ← f1, mG, hL, add_zero], fun j ↦ ?_⟩
      rw [g2, ← f2, mV, hL]
      ring
  exact ⟨e1.trans key.1, fun j ↦ by rw [e2, key.2]⟩

/-- Each point of the row is in the strip of a tooth. -/
lemma exists_tooth {q : ℝ²} (hq : |q 0| ≤ (2 * n + 1) * T.w₀) : ∃ i : Jx n, |T.Xi i q| ≤ 1 := by
  have hw := T.w₀_pos
  obtain ⟨x, hx⟩ : ∃ x, x = q 0 / T.w₀ := ⟨_, rfl⟩
  have h1 : |x| ≤ 2 * n + 1 := by rwa [hx, abs_div, abs_of_pos hw, div_le_iff₀ hw]
  obtain ⟨h2, h3⟩ := abs_le.1 h1
  rcases h3.lt_or_eq with h4 | h4
  · have a1 := Int.floor_le ((x + 1) / 2)
    have a2 := Int.lt_floor_add_one ((x + 1) / 2)
    refine ⟨⟨⌊(x + 1) / 2⌋,
      Finset.mem_Icc.2 ⟨Int.le_floor.2 ?_, Int.lt_add_one_iff.1 (Int.floor_lt.2 ?_)⟩⟩, ?_⟩
    · push_cast
      linarith
    · push_cast
      linarith
    · rw [Xi_eq, ← hx, abs_le]
      constructor <;> linarith
  · refine ⟨⟨n, Finset.mem_Icc.2 ⟨by omega, le_rfl⟩⟩, ?_⟩
    rw [Xi_eq, ← hx, h4, abs_le]
    push_cast
    constructor <;> linarith

lemma row_strip (hz : T.z = 0) (hT : ∀ i : Jx n, (T.tooth i).Sm)
    (h : ∀ i, Tooth (T.tooth i) c C A K (G i) (V i)) (q : ℝ²) (hq : |q 0| ≤ (2 * n + 1) * T.w₀)
    (hy : 2 * T.ε ≤ |q 1|) : T.rG G q = T.d * |q 1| + T.σ * (T.w₀ * T.l) * chainΦ n (q 0 / T.w₀) ∧
    T.rV V 0 q = T.w₀ * T.l ^ 2 * ∑ m ∈ Finset.Icc (-(n : ℤ)) n, bR (q 0 / T.w₀ - 2 * m) ∧ T.rV V 1
    q = T.d ^ 2 * q 1 + 2 * T.d * (T.σ * (T.w₀ * T.l) * chainΦ n (q 0 / T.w₀)) * ss (q 1) := by
  obtain ⟨i, hi⟩ := exists_tooth hq
  have hX2 : |(T.tooth i).X (T.shi i q)| < 2 := lt_of_le_of_lt hi one_lt_two
  have hxb : (T.tooth i).xb (T.shi i q) ≤ |q 1| := by
    refine le_trans ?_ hy
    have h1 := (ωb_pos (hT i) hX2).2
    have h2 := (ω_pos (hT i) hX2).2
    have h3 : (T.tooth i).ωb ((T.tooth i).X (T.shi i q)) ≤ 2 := by linarith [(T.tooth i).hl1]
    calc _ ≤ T.ε * 2 := mul_le_mul_of_nonneg_left h3 T.hε.le
      _ = _ := mul_comm _ _
  obtain ⟨e1, e2⟩ := row_cyl hz hT h i q hi hxb
  have c1 : chainΦ n (q 0 / T.w₀) = bf (T.Xi i q) := by
    have : chainΦ n (q 0 / T.w₀) = ∑ m : Jx n, bf (T.Xi m q) := by
      rw [chainΦ, ← Finset.sum_coe_sort]
      exact Finset.sum_congr rfl fun m _ ↦ by rw [Xi_eq]
    rw [this, Finset.sum_eq_single_of_mem i (Finset.mem_univ i) fun m _ hm ↦ bf_zero ?_]
    rcases Xi_other hi hm with h1 | h1
    · exact h1.2.trans (le_abs_self _)
    · exact le_abs.2 (.inr (by linarith [h1.2]))
  have c2 :
      ∑ m ∈ Finset.Icc (-(n : ℤ)) n, bR (q 0 / T.w₀ - 2 * m) = bR (T.Xi i q) + (i.1 + n) / 6 := by
    have h1 : ∀ m : Jx n, bR (T.Xi m q) = (if m = i then bR (T.Xi i q) else 0) +
        (if m.1 < i.1 then (1 : ℝ) else 0) * (1 / 6) := fun m ↦ by
      by_cases hm : m = i
      · subst hm
        simp
      · rw [ite_eq_right hm]
        rcases Xi_other hi hm with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · rw [bR_right h2, ite_eq_left h1]
          ring
        · rw [bR_left h2, ite_eq_right (not_lt.2 h1.le)]
          ring
    rw [← Finset.sum_coe_sort,
      Finset.sum_congr rfl fun m _ ↦ (by rw [Xi_eq] : bR (q 0 / T.w₀ - 2 * m.1) = bR (T.Xi m q)),
      Finset.sum_congr rfl fun m _ ↦ h1 m, Finset.sum_add_distrib, Finset.sum_ite_eq' Finset.univ i,
      ← Finset.sum_mul, Jx.count]
    simp
    ring
  have s1 : T.shi i q 1 = q 1 := sh_one _ _
  refine ⟨?_, ?_, ?_⟩
  · rw [e1, cG, s1, c1]
    rfl
  · rw [e2, cV, c2, stp, ite_eq_left rfl, ite_eq_left rfl]
    change T.w₀ * T.l ^ 2 * bR (T.Xi i q) + _ = _
    ring
  · rw [e2, cV, c1, stp, ite_eq_right one_ne_zero, ite_eq_right one_ne_zero, s1, add_zero]
    rfl

lemma row_bdd (hT : ∀ i : Jx n, (T.tooth i).Sm) (q : ℝ²)
    (hq : q ∈ T.Ωr n) : |q 0| < (2 * n + 1) * T.w₀ ∧ |q 1| < 2 * T.ε := by
  have hw := T.w₀_pos
  obtain ⟨i, h1, h2⟩ := hq
  have h1' : |T.Xi i q| < 1 := h1
  have hX2 : |(T.tooth i).X (T.shi i q)| < 2 := lt_trans h1 one_lt_two
  constructor
  · rw [Xi_eq] at h1'
    obtain ⟨a1, a2⟩ := abs_lt.1 h1'
    obtain ⟨b1, b2⟩ := i.mem
    have : |q 0 / T.w₀| < 2 * n + 1 := abs_lt.2 ⟨by linarith, by linarith⟩
    rwa [abs_div, abs_of_pos hw, div_lt_iff₀ hw] at this
  · rw [shi, sh_one] at h2
    refine h2.trans_le ?_
    have h3 := (ωb_pos (hT i) hX2).2
    have h4 := (ω_pos (hT i) hX2).2
    have h5 : (T.tooth i).ωb ((T.tooth i).X (T.shi i q)) ≤ 2 := by linarith [(T.tooth i).hl1]
    calc _ ≤ T.ε * 2 := mul_le_mul_of_nonneg_left h5 T.hε.le
      _ = _ := mul_comm _ _

/-- **The row of `2 n + 1` teeth.** The constants depend only on `n`, on the bounds for the slope of
the crease and of the tent, and on the profile. -/
theorem row (k : Cst) (n : ℕ) : ∃ δ c C A K : ℝ, 0 < δ ∧ 0 < c ∧ 0 < C ∧ 0 < A ∧ 0 < K ∧
    ∀ T : Th k, T.z = 0 → T.l ≤ δ → T.ε / T.l ^ 3 ≤ δ → ∃ G V, Row T n c C A K G V := by
  obtain ⟨δ₁, c, C, A, K, hδ₁, hc, hC, hA, hK, H⟩ := cap (k.row n)
  obtain ⟨δ₂, K₂, hδ₂, hK₂, H₂⟩ := crease_far k
  obtain ⟨K₁, hK₁, H₁⟩ := crease_lip (k.row n)
  obtain ⟨J₁, hJ₁, H₃⟩ := crease_jet (k.row n)
  obtain ⟨δ₃, J₂, hδ₃, hJ₂, H₄⟩ := crease_jet_far k
  have s1 : 0 < small (k.row n) := by linarith [small_ge (k.row n), (k.row n).hΛ]
  refine ⟨min (min δ₁ δ₃) (min δ₂ (1 / (4 * small (k.row n)))), c,
    C, max (A + (J₂ + (2 * n + 1) * (A + J₁))) ((2 * n + 1) * 2),
    K₂ + (2 * n + 1) * (K + K₁ + (k.D ^ 2 + 1)),
    by positivity, hc, hC, by positivity, by positivity, fun T hz hl hδ ↦ ?_⟩
  have hT : ∀ i : Jx n, (T.tooth i).Sm := fun i ↦ by
    have := hδ.trans ((min_le_right _ _).trans (min_le_right _ _))
    rw [le_div_iff₀ (by positivity)] at this
    change small (k.row n) * (T.ε / T.l ^ 3) ≤ 1 / 4
    linarith
  have hε := T.hε
  choose G V h
    using fun i : Jx n ↦ H (T.tooth i) (hl.trans ((min_le_left _ _).trans (min_le_left _ _)))
    (hδ.trans ((min_le_left _ _).trans (min_le_left _ _)))
  refine ⟨T.rG G, T.rV V, fun q ↦ (row_out h).1, fun q ↦ (row_out h).2, row_cyl hz hT h,
    row_strip hz hT h, row_bdd hT, fun q hq ↦ ?_, fun i q h1 h2 h3 ↦ ?_, fun q q' ↦ ?_,
    fun q hq ↦ ?_, row_defect hz h, row_exact hz hT h⟩
  · exact row_lip hK.le hK₁ h (fun i hX ↦ H₁ _ (hT i) _ hX)
      (H₂ T hz (hδ.trans ((min_le_right _ _).trans (min_le_left _ _))) q hq)
  · rw [(row_eq hz h (by linarith : |T.Xi i q| ≤ 1)).1]
    have h4 := (h i).near (T.shi i q) h1 (by rwa [shi, sh_one]) (by rwa [shi, sh_one])
    have h5 : T.shi i q 1 = q 1 := sh_one _ _
    rw [h5] at h4
    refine h4.trans ?_
    change A * (T.l / T.w₀) * _ ≤ _
    have := T.hl
    have := T.w₀_pos
    gcongr
    exact le_trans (le_add_of_nonneg_right (by positivity)) (le_max_left _ _)
  · refine (βr_lip hT q q').trans ?_
    gcongr
    exact le_max_right _ _
  · obtain ⟨j1, j2⟩ := row_hess hA.le hJ₁ h (fun i hX ↦ H₃ _ (hT i) _ hX)
        (H₄ T hz (hδ.trans ((min_le_left _ _).trans (min_le_right _ _))) q hq)
    exact ⟨j1, j2.mono (by gcongr; exact le_trans (le_add_of_nonneg_left hA.le) (le_max_left _ _))⟩

end Th

end Confinement
