/-
Copyright (c) 2026 Sergio Conti, Francesco Maggi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sergio Conti, Francesco Maggi
-/
import Confinement.Isotropy.Symbols

/-!
# A partition of unity at a variable scale

[CM], Section 5.2. Let `l ≥ 0` be `1`-Lipschitz. We construct a partition of unity on `{l > 0}` at
scale `l`. The balls have centers `2ᵏ z`, `z ∈ ℤ²`, and radius `2 · 2ᵏ`, and are used if `l ∼ 2ᵏ` at
the center. The parity of `k` and the class of `z` modulo `4` give `32` classes, and in each of them
the balls are disjoint. So no covering theorem is needed, and all sums are finite.
-/

open Filter Topology Set Metric
open scoped ContDiff

namespace Confinement

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)

/-- The indices `(k, z)` of the balls. -/
abbrev Idx := ℤ × ℤ × ℤ

/-- The classes. -/
abbrev Col := ZMod 2 × ZMod 4 × ZMod 4

/-- The scale `2ᵏ`. -/
noncomputable def hh (i : Idx) : ℝ := 2 ^ i.1

/-- The center `2ᵏ z`. -/
noncomputable def pt (i : Idx) : ℝ² := !₂[hh i * i.2.1, hh i * i.2.2]

/-- The class of an index. -/
def col (i : Idx) : Col := (i.1, i.2.1, i.2.2)

lemma hh_pos (i : Idx) : 0 < hh i := by unfold hh; positivity

/-- The point `x` is in the ball `i`, and the ball is used. -/
def Near (l : ℝ² → ℝ) (i : Idx) (x : ℝ²) : Prop :=
  16 * hh i ≤ l (pt i) ∧ l (pt i) ≤ 44 * hh i ∧ dist x (pt i) < 2 * hh i

lemma abs_coord_le (x : ℝ²) (j : Fin 2) : |x j| ≤ ‖x‖ := by
  simpa using PiLp.norm_apply_le x j

lemma norm_le_of_coord {x : ℝ²} {r : ℝ} (h0 : |x 0| ≤ r / 2) (h1 : |x 1| ≤ r / 2) : ‖x‖ ≤ r := by
  have hr : 0 ≤ r := by linarith [abs_nonneg (x 0)]
  rw [EuclideanSpace.norm_eq, Fin.sum_univ_two, Real.sqrt_le_left hr]
  have h2 := pow_le_pow_left₀ (abs_nonneg _) h0 2
  have h3 := pow_le_pow_left₀ (abs_nonneg _) h1 2
  simp only [Real.norm_eq_abs]
  nlinarith

section

variable {l : ℝ² → ℝ} (hl : ∀ x y, |l x - l y| ≤ ‖x - y‖)

include hl

lemma Near.bounds {i : Idx} {x : ℝ²} (h : Near l i x) : 14 * hh i ≤ l x ∧ l x ≤ 46 * hh i := by
  obtain ⟨h1, h2, h3⟩ := h
  have h4 := hl x (pt i)
  rw [← dist_eq_norm] at h4
  have := abs_le.1 h4
  constructor <;> linarith

/-- In each class the balls are disjoint. -/
lemma Near.unique {i j : Idx} {x : ℝ²} (hi : Near l i x) (hj : Near l j x) (hc : col i = col j) :
    i = j := by
  obtain ⟨a1, a2⟩ := hi.bounds hl
  obtain ⟨b1, b2⟩ := hj.bounds hl
  have hpi := hh_pos i
  have hpj := hh_pos j
  simp only [col, Prod.mk.injEq] at hc
  obtain ⟨c1, c2, c3⟩ := hc
  rw [ZMod.intCast_eq_intCast_iff_dvd_sub] at c1 c2 c3
  have key : ∀ i j : Idx, hh i < 4 * hh j → i.1 < j.1 + 2 := fun i j h ↦ by
    have h1 : (2 : ℝ) ^ i.1 < 2 ^ (j.1 + 2) := by
      rw [zpow_add₀ two_ne_zero]
      simp only [hh] at h
      norm_num
      linarith
    exact (zpow_lt_zpow_iff_right₀ one_lt_two).1 h1
  have k1 := key i j (by linarith)
  have k2 := key j i (by linarith)
  have hk : i.1 = j.1 := by
    obtain ⟨m, hm⟩ := c1
    push_cast at hm
    lia
  have hh' : hh i = hh j := by simp [hh, hk]
  have hd : ‖pt i - pt j‖ < 4 * hh i := by
    rw [← dist_eq_norm]
    have := dist_triangle_left (pt i) (pt j) x
    linarith [hi.2.2, hj.2.2]
  have hz : ∀ a b : ℤ, |hh i * a - hh i * b| < 4 * hh i → |a - b| < 4 := fun a b h ↦ by
    rw [← mul_sub, abs_mul, abs_of_pos hpi, mul_comm 4] at h
    exact_mod_cast lt_of_mul_lt_mul_left h hpi.le
  have z1 := hz i.2.1 j.2.1 (by
    have := (abs_coord_le (pt i - pt j) 0).trans_lt hd
    simpa [pt, ← hh'] using this)
  have z2 := hz i.2.2 j.2.2 (by
    have := (abs_coord_le (pt i - pt j) 1).trans_lt hd
    simpa [pt, ← hh'] using this)
  rw [abs_lt] at z1 z2
  obtain ⟨m, hm⟩ := c2
  obtain ⟨m', hm'⟩ := c3
  push_cast at hm hm'
  exact Prod.ext hk (Prod.ext (by lia) (by lia))

/-- The balls of radius `hh i` cover `{l > 0}`. -/
lemma exists_near {x : ℝ²} (hx : 0 < l x) : ∃ i, Near l i x ∧ dist x (pt i) ≤ hh i := by
  obtain ⟨k, hk1, hk2⟩ := exists_mem_Ico_zpow (x := l x / 20) (y := 2) (by positivity) one_lt_two
  rw [zpow_add_one₀ two_ne_zero] at hk2
  have hp : (0 : ℝ) < 2 ^ k := by positivity
  set i : Idx := (k, round (x 0 / 2 ^ k), round (x 1 / 2 ^ k)) with hi
  have hhi : hh i = 2 ^ k := rfl
  have hc : ∀ t : ℝ, |t - 2 ^ k * round (t / 2 ^ k)| ≤ 2 ^ k / 2 := fun t ↦ by
    have h1 := abs_sub_round (t / 2 ^ k)
    have h2 : t - 2 ^ k * round (t / 2 ^ k) = 2 ^ k * (t / 2 ^ k - round (t / 2 ^ k)) := by
      field_simp
    rw [h2, abs_mul, abs_of_pos hp]
    nlinarith
  have hd : dist x (pt i) ≤ hh i := by
    rw [dist_eq_norm]
    refine norm_le_of_coord ?_ ?_
    · simpa [pt, hi, hh] using hc (x 0)
    · simpa [pt, hi, hh] using hc (x 1)
  have h4 := abs_le.1 ((hl x (pt i)).trans_eq (dist_eq_norm _ _).symm)
  rw [hhi] at hd
  refine ⟨i, ⟨?_, ?_, ?_⟩, by rw [hhi]; exact hd⟩ <;> rw [hhi] <;> linarith

end

open Classical in
/-- In the class `c`, the function `g i` on the ball `i`, zero elsewhere. -/
noncomputable def glueC {E : Type*} [Zero E] (l : ℝ² → ℝ) (c : Col) (g : Idx → ℝ² → E) (x : ℝ²) :
    E :=
  if h : ∃ i, col i = c ∧ Near l i x then g h.choose x else 0

section

variable {E : Type*} [Zero E] {l : ℝ² → ℝ} (hl : ∀ x y, |l x - l y| ≤ ‖x - y‖)

include hl

lemma glueC_eq (g : Idx → ℝ² → E) {i : Idx} {x : ℝ²} (h : Near l i x) :
    glueC l (col i) g x = g i x := by
  have h' : ∃ j, col j = col i ∧ Near l j x := ⟨i, rfl, h⟩
  rw [glueC, dite_eq_left h', h'.choose_spec.2.unique hl h h'.choose_spec.1]

omit hl in
lemma glueC_zero (g : Idx → ℝ² → E) {c : Col} {x : ℝ²} (h : ∀ i, col i = c → ¬ Near l i x) :
    glueC l c g x = 0 := by
  rw [glueC, dite_eq_right]
  rintro ⟨i, hi, hx⟩
  exact h i hi hx

lemma glueC_off (g : Idx → ℝ² → E) {c : Col} {x : ℝ²} (h : l x ≤ 0) : glueC l c g x = 0 :=
  glueC_zero g fun i _ hi ↦ by linarith [(hi.bounds hl).1, hh_pos i]

/-- Near a point the glued function is one of the functions, or it is zero. -/
lemma glueC_eventually {c : Col} {x : ℝ²} (hx : 0 < l x) :
    (∃ i, col i = c ∧ Near l i x ∧ (∀ᶠ y in 𝓝 x, Near l i y)) ∨
    ((∀ i, col i = c → ¬ Near l i x) ∧
      ∀ g : Idx → ℝ² → E, (∀ i y, 3 / 2 * hh i ≤ dist y (pt i) → g i y = 0) →
        ∀ᶠ y in 𝓝 x, glueC l c g y = 0) := by
  by_cases h : ∃ i, col i = c ∧ Near l i x
  · obtain ⟨i, hi, h⟩ := h
    refine .inl ⟨i, hi, h, ?_⟩
    have := (isOpen_ball (x := pt i) (ε := 2 * hh i)).mem_nhds (mem_ball.2 h.2.2)
    filter_upwards [this] with y hy
    exact ⟨h.1, h.2.1, hy⟩
  · push Not at h
    refine .inr ⟨h, fun g hg ↦ ?_⟩
    filter_upwards [ball_mem_nhds x (show 0 < l x / 200 by positivity)] with y hy
    by_cases h' : ∃ i, col i = c ∧ Near l i y
    · obtain ⟨i, rfl, hi⟩ := h'
      rw [glueC_eq hl g hi]
      refine hg i y ?_
      by_contra! h2
      refine h i rfl ⟨hi.1, hi.2.1, ?_⟩
      have h3 := (hi.bounds hl).2
      have h4 := abs_le.1 (hl x y)
      rw [mem_ball, dist_comm, dist_eq_norm] at hy
      have h5 := dist_triangle x y (pt i)
      rw [dist_eq_norm x y] at h5
      have := hh_pos i
      linarith
    · push Not at h'
      exact glueC_zero g h'

end

/-- Estimates for glued functions. The index of the family contains `l` and the point. -/
theorem Sym.glueC {I E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {x : I → ℝ²}
    {l : I → ℝ² → ℝ} (hl : ∀ a x y, |l a x - l a y| ≤ ‖x - y‖) (hx : ∀ a, 0 < l a (x a))
    {w : I → ℝ} (hw : ∀ a, 0 ≤ w a) (c : Col) {g : I → Idx → ℝ² → E}
    (hg0 : ∀ a i y, 3 / 2 * hh i ≤ dist y (pt i) → g a i y = 0)
    (hg : Sym (fun p : {p : I × Idx // Near (l p.1) p.2 (x p.1)} ↦ x p.1.1)
      (fun p ↦ l p.1.1 (x p.1.1)) (fun p ↦ w p.1.1) fun p ↦ g p.1.1 p.1.2) :
    Sym x (fun a ↦ l a (x a)) w fun a ↦ Confinement.glueC (l a) c (g a) where
  smooth a := by
    rcases glueC_eventually (E := E) (hl a) (c := c) (hx a) with ⟨i, rfl, hi, h⟩ | ⟨-, h⟩
    · exact (hg.smooth ⟨(a, i), hi⟩).congr_of_eventuallyEq
        (h.mono fun y hy ↦ glueC_eq (hl a) (g a) hy)
    · exact (contDiffAt_const (c := (0 : E))).congr_of_eventuallyEq (h _ (hg0 a))
  bound n := by
    obtain ⟨C, hC, hb⟩ := hg.bound n
    refine ⟨C, hC, fun a ↦ ?_⟩
    rcases glueC_eventually (E := E) (hl a) (c := c) (hx a) with ⟨i, rfl, hi, h⟩ | ⟨-, h⟩
    · have h1 : Confinement.glueC (l a) (col i) (g a) =ᶠ[𝓝 (x a)] g a i :=
        h.mono fun y hy ↦ glueC_eq (hl a) (g a) hy
      rw [(h1.iteratedFDeriv ℝ n).eq_of_nhds]
      exact hb ⟨(a, i), hi⟩
    · have h1 : Confinement.glueC (l a) c (g a) =ᶠ[𝓝 (x a)] fun _ ↦ (0 : E) := h _ (hg0 a)
      rw [(h1.iteratedFDeriv ℝ n).eq_of_nhds]
      have := hx a
      have := hw a
      have h2 : iteratedFDeriv ℝ n (fun _ : ℝ² ↦ (0 : E)) (x a) = 0 := by
        rcases Nat.eq_zero_or_pos n with rfl | hn
        · ext; simp
        · rw [iteratedFDeriv_const_of_ne hn.ne']; rfl
      rw [h2, norm_zero]
      positivity

/-! ### The cutoff functions -/

/-- A smooth function, `1` on the unit disk and `0` outside of the disk of radius `3/2`. -/
noncomputable def bump : ContDiffBump (0 : ℝ²) := ⟨1, 3 / 2, one_pos, by norm_num⟩

/-- The cutoff function of the ball `i`. -/
noncomputable def cut (i : Idx) (x : ℝ²) : ℝ := bump ((hh i)⁻¹ • (x - pt i))

lemma cut_def (i : Idx) (x : ℝ²) : cut i x = bump ((hh i)⁻¹ • (x - pt i)) := rfl

lemma cut_zero {i : Idx} {x : ℝ²} (h : 3 / 2 * hh i ≤ dist x (pt i)) : cut i x = 0 := by
  have := hh_pos i
  refine bump.zero_of_le_dist ?_
  rw [dist_zero_right, norm_smul, norm_inv, Real.norm_eq_abs, abs_of_pos this, ← dist_eq_norm,
    inv_mul_eq_div, le_div_iff₀ this]
  exact h

lemma cut_one {i : Idx} {x : ℝ²} (h : dist x (pt i) ≤ hh i) : cut i x = 1 := by
  have := hh_pos i
  refine bump.one_of_mem_closedBall ?_
  rw [mem_closedBall, dist_zero_right, norm_smul, norm_inv, Real.norm_eq_abs, abs_of_pos this,
    ← dist_eq_norm, inv_mul_eq_div, div_le_iff₀ this]
  simpa [bump] using h

lemma cut_nonneg (i : Idx) (x : ℝ²) : 0 ≤ cut i x := bump.nonneg

lemma cut_le_one (i : Idx) (x : ℝ²) : cut i x ≤ 1 := bump.le_one

/-- Functions of `(x - p) / h`. -/
theorem Sym.rescale {I E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {φ : ℝ² → E}
    (hφ : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ) {x p : I → ℝ²} {h : I → ℝ}
    (hh : ∀ i, 0 < h i) : Sym x h (fun _ ↦ 1) fun i y ↦ φ ((h i)⁻¹ • (y - p i)) where
  smooth i := by fun_prop
  bound n := by
    have h1 : ∃ C, ∀ y, ‖iteratedFDeriv ℝ n φ y‖ ≤ C :=
      (hc.iteratedFDeriv n).exists_bound_of_continuous
        (hφ.continuous_iteratedFDeriv (by exact_mod_cast le_top))
    obtain ⟨C, hC⟩ := h1
    refine ⟨C, (norm_nonneg _).trans (hC 0), fun i ↦ ?_⟩
    have h2 : ContDiff ℝ n φ := hφ.of_le (by exact_mod_cast le_top)
    rw [iteratedFDeriv_comp_sub (f := fun y ↦ φ ((h i)⁻¹ • y)) n (p i),
      iteratedFDeriv_comp_const_smul (h i)⁻¹ h2]
    simp only [norm_smul, norm_pow, norm_inv, Real.norm_eq_abs, abs_of_pos (hh i)]
    rw [inv_pow, mul_one, div_eq_inv_mul]
    have := hh i
    gcongr
    exact hC _

lemma hasCompactSupport_bump : HasCompactSupport (bump : ℝ² → ℝ) := bump.hasCompactSupport

lemma contDiff_bump : ContDiff ℝ ∞ (bump : ℝ² → ℝ) := bump.contDiff

lemma sym_cut {J : Type*} (x : J → ℝ²) (i : J → Idx) {l : J → ℝ} (hl : ∀ j, 0 < l j)
    (hli : ∀ j, l j ≤ 46 * hh (i j)) : Sym x l (fun _ ↦ 1) fun j ↦ cut (i j) := by
  have h1 := Sym.rescale contDiff_bump hasCompactSupport_bump (x := x) (h := fun j ↦ hh (i j))
    (p := fun j ↦ pt (i j)) fun j ↦ hh_pos _
  have h2 : (fun j ↦ cut (i j)) = fun j y ↦ bump ((hh (i j))⁻¹ • (y - pt (i j))) := by
    ext j y
    rw [cut_def]
  rw [h2]
  exact h1.scale hl (fun _ ↦ zero_le_one) (by norm_num) hli fun j ↦ hh_pos _

/-- The sum of the squares of the cutoff functions. -/
noncomputable def cutSum (l : ℝ² → ℝ) (x : ℝ²) : ℝ := ∑ c : Col, glueC l c cut x ^ 2

/-- The normalized cutoff functions, one for each class. -/
noncomputable def part (l : ℝ² → ℝ) (c : Col) (x : ℝ²) : ℝ := glueC l c cut x / √(cutSum l x)

section

variable {l : ℝ² → ℝ} (hl : ∀ x y, |l x - l y| ≤ ‖x - y‖)

lemma glueC_cut_mem (c : Col) (x : ℝ²) : glueC l c cut x ∈ Icc (0 : ℝ) 1 := by
  unfold glueC
  split_ifs
  exacts [⟨cut_nonneg _ _, cut_le_one _ _⟩, ⟨le_rfl, zero_le_one⟩]

include hl

lemma cutSum_mem {x : ℝ²} (hx : 0 < l x) : cutSum l x ∈ Icc (1 : ℝ) 32 := by
  constructor
  · obtain ⟨i, hi, hd⟩ := exists_near hl hx
    calc (1 : ℝ) = glueC l (col i) cut x ^ 2 := by rw [glueC_eq hl cut hi, cut_one hd, one_pow]
      _ ≤ _ := Finset.single_le_sum (f := fun c ↦ glueC l c cut x ^ 2) (fun _ _ ↦ sq_nonneg _)
          (Finset.mem_univ _)
  · calc cutSum l x ≤ ∑ c : Col, (1 : ℝ) := Finset.sum_le_sum fun c _ ↦
          pow_le_one₀ (glueC_cut_mem c x).1 (glueC_cut_mem c x).2
      _ = 32 := by simp [Col, ZMod.card]

lemma sum_part_sq {x : ℝ²} (hx : 0 < l x) : ∑ c : Col, part l c x ^ 2 = 1 := by
  have h := (cutSum_mem hl hx).1
  have h0 : 0 < cutSum l x := by linarith
  simp only [part, div_pow, Real.sq_sqrt h0.le]
  rw [← Finset.sum_div]
  exact div_self h0.ne'

end

section

variable {I : Type*} {x : I → ℝ²} {l : I → ℝ² → ℝ} (hl : ∀ a x y, |l a x - l a y| ≤ ‖x - y‖)
  (hx : ∀ a, 0 < l a (x a))

include hl hx

theorem sym_glueC_cut (c : Col) :
    Sym x (fun a ↦ l a (x a)) (fun _ ↦ 1) fun a ↦ glueC (l a) c cut := by
  have h1 := sym_cut (fun p : {p : I × Idx // Near (l p.1) p.2 (x p.1)} ↦ x p.1.1)
    (fun p ↦ p.1.2) (fun p ↦ hx p.1.1) fun p ↦ (p.2.bounds (hl p.1.1)).2
  exact Sym.glueC hl hx (fun _ ↦ zero_le_one) c (g := fun _ ↦ cut) (fun _ _ _ h ↦ cut_zero h) h1

theorem sym_inv : Sym x (fun a ↦ l a (x a)) (fun _ ↦ 1) fun a y ↦ (√(cutSum (l a) y))⁻¹ := by
  have h0 : ∀ c : Col, Sym x (fun a ↦ l a (x a)) (fun _ ↦ 1) fun a y ↦
      glueC (l a) c cut y ^ 2 := fun c ↦ by
    have := (sym_glueC_cut hl hx c).mul hx (fun _ ↦ zero_le_one) (sym_glueC_cut hl hx c)
    simp only [mul_one] at this
    exact this.congr fun a ↦ .of_forall fun y ↦ sq _
  have h1' := Sym.sum (x := x) (l := fun a ↦ l a (x a)) (w := fun _ ↦ 1) Finset.univ hx
    (fun _ ↦ zero_le_one) fun c _ ↦ h0 c
  have h1 : Sym x (fun a ↦ l a (x a)) (fun _ ↦ 1) fun a ↦ cutSum (l a) :=
    h1'.congr fun a ↦ .of_forall fun y ↦ rfl
  have h2 : ContDiffOn ℝ ∞ (fun t : ℝ ↦ (√t)⁻¹) (Ioi 0) := fun t ht ↦
    ((Real.contDiffAt_sqrt (ne_of_gt ht)).inv (Real.sqrt_ne_zero'.2 ht)).contDiffWithinAt
  exact h1.comp (φ := fun t : ℝ ↦ (√t)⁻¹) isOpen_Ioi h2 (isCompact_Icc (a := 1) (b := 32))
    (fun t ht ↦ lt_of_lt_of_le one_pos ht.1) hx fun a ↦ cutSum_mem (hl a) (hx a)

theorem sym_part (c : Col) : Sym x (fun a ↦ l a (x a)) (fun _ ↦ 1) fun a ↦ part (l a) c := by
  have h := (sym_glueC_cut hl hx c).mul hx (fun _ ↦ zero_le_one) (sym_inv hl hx)
  simp only [mul_one] at h
  exact h.congr fun a ↦ .of_forall fun y ↦ div_eq_mul_inv _ _

end

end Confinement
