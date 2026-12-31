/-
Copyright (c) 2026 Sergio Conti, Francesco Maggi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sergio Conti, Francesco Maggi
-/
import Confinement.Strips.BoxCrease
import Confinement.Strips.Tent

/-!
# The width of the crease in a tooth

[CM], Section 6.1. With `x` the coordinate from the center of the tooth, the width is
`ε (1 + z + sl x)` on the left and `ε (1 + z - sr x)` on the right, and is rounded in between. The
tooth has half width `w₀`. This is the crease of `BoxCrease.lean`, for all slopes. In the middle
tooth the slopes of the width at the two seams are different; in the other teeth `sr = -sl`, and the
width is affine. The functions `R`, `M`, `m` of `BoxCrease.lean` are explicit; `δ₀` and `δ₁` are the
value and the slope of the function `D` of `Fold.lean` at the center of the box, in units of the
box.
-/

open Set Filter Topology MeasureTheory

namespace Confinement

namespace Bx

/-- The scales, the slopes, and the parameters of the crease. -/
structure Tn where
  ε : ℝ
  w₀ : ℝ
  Λ : ℝ
  sl : ℝ
  sr : ℝ
  z : ℝ
  t₀ : ℝ
  β : ℝ
  δ₀ : ℝ
  δ₁ : ℝ
  hε : 0 < ε
  hw : 0 < w₀
  hl : |sl| ≤ Λ
  hr : |sr| ≤ Λ
  ht : |t₀| ≤ 1
  hz : |z| ≤ Λ * w₀
  small : 20 * Λ * (w₀ + ε * (1 + |β| + |δ₀| + |δ₁|)) ≤ 1 / 4

namespace Tn

variable (T : Tn)

/-- The width in units of `ε`, with its derivatives in the variable `X = x / w₀`. -/
noncomputable def ω (X : ℝ) : ℝ := Tent.ξ 1 T.sl T.sr (T.w₀ / 4) (T.w₀ * X) + T.z
noncomputable def ω₁ (X : ℝ) : ℝ := Tent.ξ₁ 1 T.sl T.sr (T.w₀ / 4) (T.w₀ * X) * T.w₀
noncomputable def ω₂ (X : ℝ) : ℝ := Tent.ξ₂ 1 T.sl T.sr (T.w₀ / 4) (T.w₀ * X) * T.w₀ * T.w₀

/-- The affine interpolation of the width. -/
noncomputable def ωb (X : ℝ) : ℝ :=
  1 + T.z - (T.sl + T.sr) * T.w₀ / 2 + (T.sl - T.sr) * T.w₀ / 2 * X

/-- The distance to the affine interpolation, in units of `w₀`. -/
noncomputable def r (X : ℝ) : ℝ := T.ε / T.w₀ * (T.ω X - T.ωb X)
noncomputable def r₁ (X : ℝ) : ℝ := T.ε / T.w₀ * (T.ω₁ X - (T.sl - T.sr) * T.w₀ / 2)
noncomputable def r₂ (X : ℝ) : ℝ := T.ε / T.w₀ * T.ω₂ X

noncomputable def R (X : ℝ) : ℝ :=
  T.β ^ 2 * (T.r X * T.r₁ X) + T.δ₀ * (T.ωb X * T.r₁ X - (T.sl - T.sr) * T.w₀ / 2 * T.r X)
noncomputable def R₁ (X : ℝ) : ℝ := T.β ^ 2 * (T.r X * T.r₂ X) + T.δ₀ * (T.ωb X * T.r₂ X)

/-- The slopes at the seams. -/
def sp (e : Bool) : ℝ := bif e then T.sr else T.sl

lemma dω (X : ℝ) : HasDerivAt T.ω (T.ω₁ X) X := by
  have h : HasDerivAt (fun X ↦ T.w₀ * X) T.w₀ X :=
    ((hasDerivAt_id' X).const_mul T.w₀).congr_deriv (mul_one _)
  exact ((Tent.ξ_deriv (T.w₀ * X)).comp X h).add_const T.z

lemma dω₁ (X : ℝ) : HasDerivAt T.ω₁ (T.ω₂ X) X := by
  have h : HasDerivAt (fun X ↦ T.w₀ * X) T.w₀ X :=
    ((hasDerivAt_id' X).const_mul T.w₀).congr_deriv (mul_one _)
  exact ((Tent.ξ₁_deriv (T.w₀ * X)).comp X h).mul_const T.w₀

lemma dωb (X : ℝ) : HasDerivAt T.ωb ((T.sl - T.sr) * T.w₀ / 2) X :=
  (((hasDerivAt_id' X).const_mul ((T.sl - T.sr) * T.w₀ / 2)).const_add _).congr_deriv (mul_one _)

lemma dr (X : ℝ) : HasDerivAt T.r (T.r₁ X) X := ((T.dω X).sub (T.dωb X)).const_mul (T.ε / T.w₀)

lemma dr₁ (X : ℝ) : HasDerivAt T.r₁ (T.r₂ X) X := ((T.dω₁ X).sub_const _).const_mul (T.ε / T.w₀)

lemma dR (X : ℝ) : HasDerivAt T.R (T.β ^ 2 * T.r₁ X ^ 2 + T.R₁ X) X := by
  have h1 := T.dr X
  have h2 := T.dr₁ X
  refine (((h1.mul h2).const_mul (T.β ^ 2)).add
    ((((T.dωb X).mul h2).sub (h1.const_mul ((T.sl - T.sr) * T.w₀ / 2))).const_mul T.δ₀)).congr_deriv
    ?_
  rw [R₁]
  ring

lemma Λ_nn : 0 ≤ T.Λ := (abs_nonneg _).trans T.hl

lemma bω' (X : ℝ) (hX : |X| < 2) : |T.ω X - 1 - T.z| ≤ 13 / 2 * (T.Λ * T.w₀) := by
  have hw := T.hw
  have hS := T.Λ_nn
  obtain ⟨a1, a2⟩ := rd_ge (by linarith : 0 < T.w₀ / 4) (T.w₀ * X)
  have p0 : 0 ≤ pp (T.w₀ * X) := le_max_right _ _
  have p1 : pp (T.w₀ * X) ≤ 2 * T.w₀ := max_le (by nlinarith [abs_lt.1 hX]) (by linarith)
  have hs : |T.sl + T.sr| ≤ 2 * T.Λ := (abs_add_le _ _).trans (by linarith [T.hl, T.hr])
  rw [ω, Tent.ξ, show 1 * (1 + T.sl * (T.w₀ * X) - (T.sl + T.sr) * rd (T.w₀ / 4) (T.w₀ * X)) + T.z -
    1 - T.z = T.sl * (T.w₀ * X) + -((T.sl + T.sr) * rd (T.w₀ / 4) (T.w₀ * X)) by ring]
  refine (abs_add_le _ _).trans ?_
  rw [abs_neg, abs_mul, abs_mul, abs_mul, abs_of_pos hw, abs_of_nonneg (p0.trans a1)]
  have m1 := mul_le_mul T.hl (mul_le_mul_of_nonneg_left hX.le hw.le) (by positivity) hS
  have m2 := mul_le_mul hs (a2.trans (by linarith : _ ≤ 9 / 4 * T.w₀)) (p0.trans a1) (by linarith)
  linarith

/-- The bounds for the width. -/
lemma bω (X : ℝ) (hX : |X| < 2) : |T.ω X - 1| ≤ 15 / 2 * (T.Λ * T.w₀) ∧ |T.ω₁ X| ≤ T.Λ * T.w₀ ∧
    |T.ω₂ X| ≤ 8 * (T.Λ * T.w₀) := by
  have hw := T.hw
  have hS := T.Λ_nn
  have hr : 0 < T.w₀ / 4 := by linarith
  obtain ⟨a1, a2⟩ := rd_ge hr (T.w₀ * X)
  obtain ⟨b1, b2⟩ := rd₁_mem hr (T.w₀ * X)
  obtain ⟨c1, c2, -⟩ := rd₂_mem hr (T.w₀ * X)
  have hx := abs_lt.1 hX
  have p0 : 0 ≤ pp (T.w₀ * X) := le_max_right _ _
  have p1 : pp (T.w₀ * X) ≤ 2 * T.w₀ := max_le (by nlinarith) (by linarith)
  have hs : |T.sl + T.sr| ≤ 2 * T.Λ := (abs_add_le _ _).trans (by linarith [T.hl, T.hr])
  have hl := abs_le.1 T.hl
  have hr' := abs_le.1 T.hr
  refine ⟨?_, ?_, ?_⟩
  · have h := abs_le.1 (T.bω' X hX)
    have h' := abs_le.1 T.hz
    rw [abs_le]
    constructor <;> linarith
  · rw [ω₁, Tent.ξ₁, abs_mul, abs_of_pos hw, one_mul]
    refine mul_le_mul_of_nonneg_right (abs_le.2 ⟨?_, ?_⟩) hw.le <;> nlinarith
  · rw [ω₂, Tent.ξ₂, one_mul, abs_mul, abs_mul, abs_neg, abs_mul, abs_of_pos hw, abs_of_nonneg c1]
    have m := mul_le_mul hs c2 c1 (by linarith)
    calc _ ≤ 2 * T.Λ * (1 / (T.w₀ / 4)) * T.w₀ * T.w₀ := by gcongr
      _ = _ := by field_simp; ring

lemma br (X : ℝ) (hX : |X| < 2) :
    |T.r X| ≤ 19 / 2 * (T.Λ * T.ε) ∧ |T.r₁ X| ≤ 2 * (T.Λ * T.ε) ∧ |T.r₂ X| ≤ 8 * (T.Λ * T.ε) := by
  obtain ⟨h1, h2, h3⟩ := T.bω X hX
  have hw := T.hw
  have hε := T.hε
  have hS := T.Λ_nn
  have hSw : 0 ≤ T.Λ * T.w₀ := by positivity
  have hl := abs_le.1 T.hl
  have hr' := abs_le.1 T.hr
  have hx := abs_lt.1 hX
  have key : ∀ y K : ℝ, |y| ≤ K * (T.Λ * T.w₀) → |T.ε / T.w₀ * y| ≤ K * (T.Λ * T.ε) :=
    fun y K hy ↦ by
    rw [abs_mul, abs_of_pos (by positivity)]
    calc _ ≤ T.ε / T.w₀ * (K * (T.Λ * T.w₀)) := by gcongr
      _ = _ := by field_simp
  have d1 : |(T.sl - T.sr) * T.w₀ / 2| ≤ T.Λ * T.w₀ := by
    rw [abs_le]
    constructor <;> nlinarith
  have d2 : |(T.sl + T.sr) * T.w₀ / 2| ≤ T.Λ * T.w₀ := by
    rw [abs_le]
    constructor <;> nlinarith
  refine ⟨key _ _ ?_, key _ _ ?_, key _ _ h3⟩
  · have h1' : |T.ω X - 1 - T.z| ≤ 13 / 2 * (T.Λ * T.w₀) := T.bω' X hX
    have d3 : |(T.sl - T.sr) * T.w₀ / 2 * X| ≤ T.Λ * T.w₀ * 2 := by
      rw [abs_mul]
      exact mul_le_mul d1 hX.le (abs_nonneg _) hSw
    have a1 := abs_le.1 h1'
    have a2 := abs_le.1 d2
    rw [ωb]
    have a3 := abs_le.1 d3
    rw [abs_le]
    constructor <;> linarith
  · have a1 := abs_le.1 h2
    have a2 := abs_le.1 d1
    rw [abs_le]
    constructor <;> linarith

/-- The form at the seams. -/
lemma ex' (e : Bool) (X : ℝ)
    (hX : 1 / 4 ≤ ps e * X) : T.ω X = (1 + T.z - T.sp e * T.w₀) + T.sp e * T.w₀ * (1 - ps e * X) ∧
    T.ω₁ X = -ps e * (T.sp e * T.w₀) ∧ T.r X = T.ε * (T.sl + T.sr) / 2 * (1 - ps e * X) ∧
    T.r₁ X = -ps e * (T.ε * (T.sl + T.sr) / 2) := by
  have hw := T.hw
  have hr : 0 < T.w₀ / 4 := by linarith
  have hw' : T.w₀ ≠ 0 := hw.ne'
  cases e
  · simp only [ps, Bool.cond_false] at hX
    have h : T.w₀ * X ≤ -(T.w₀ / 4) := by nlinarith
    obtain ⟨g1, g2, -⟩ := rd_left hr h
    have o1 : T.ω X = 1 + T.z + T.sl * (T.w₀ * X) := by rw [ω, Tent.ξ, g1]; ring
    have o2 : T.ω₁ X = T.sl * T.w₀ := by rw [ω₁, Tent.ξ₁, g2]; ring
    rw [r, r₁, o1, o2, ωb]
    simp only [ps, sp, Bool.cond_false]
    refine ⟨by ring, by ring, ?_, ?_⟩ <;> field_simp <;> ring
  · simp only [ps, Bool.cond_true, one_mul] at hX
    have h : T.w₀ / 4 ≤ T.w₀ * X := by nlinarith
    obtain ⟨g1, g2, -⟩ := rd_right hr h
    have o1 : T.ω X = 1 + T.z - T.sr * (T.w₀ * X) := by rw [ω, Tent.ξ, g1]; ring
    have o2 : T.ω₁ X = -(T.sr * T.w₀) := by rw [ω₁, Tent.ξ₁, g2]; ring
    rw [r, r₁, o1, o2, ωb]
    simp only [ps, sp, Bool.cond_true]
    refine ⟨by ring, by ring, ?_, ?_⟩ <;> field_simp <;> ring

/-- The slope of `r` at the seams. -/
noncomputable def ρ : ℝ := T.ε * (T.sl + T.sr) / 2

/-- The function `R` is affine next to the seams. -/
lemma exR (e : Bool) (X : ℝ) (hX : 1 / 4 ≤ ps e * X) :
    T.R X = -ps e * T.δ₀ * T.ρ * T.ωb (ps e) - ps e * (T.β * T.ρ) ^ 2 * (1 - ps e * X) := by
  obtain ⟨-, -, h3, h4⟩ := T.ex' e X hX
  have hp := ps_sq e
  rw [R, h3, h4, ← ρ, ωb, ωb]
  linear_combination (T.δ₀ * T.ρ * ((T.sl - T.sr) * T.w₀ / 2)) * hp

/-- The size of the perturbation. -/
noncomputable def κ : ℝ := 20 * T.Λ * (T.w₀ + T.ε * (1 + |T.β| + |T.δ₀| + |T.δ₁|))

lemma ωb_mem (X : ℝ) (hX : |X| < 2) : |T.ωb X| ≤ 2 ∧ |(T.sl - T.sr) * T.w₀ / 2| ≤ 1 / 4 := by
  have hw := T.hw
  have hS := T.Λ_nn
  have hSw : 0 ≤ T.Λ * T.w₀ := by positivity
  have hs : T.Λ * T.w₀ ≤ 1 / 80 := by
    have := T.hε
    have h : 0 ≤ 20 * T.Λ * (T.ε * (1 + |T.β| + |T.δ₀| + |T.δ₁|)) := by positivity
    linarith [T.small]
  have w1 : |T.ωb X| ≤ 2 := by
    have hl := abs_le.1 T.hl
    have hr' := abs_le.1 T.hr
    have hz := abs_le.1 T.hz
    have hx := abs_lt.1 hX
    have t1 : |(T.sl - T.sr) * T.w₀ / 2 * X| ≤ T.Λ * T.w₀ * 2 := by
      rw [abs_mul]
      refine mul_le_mul ?_ hX.le (abs_nonneg _) hSw
      rw [abs_le]
      constructor <;> nlinarith
    have t2 : |(T.sl + T.sr) * T.w₀ / 2| ≤ T.Λ * T.w₀ := by
      rw [abs_le]
      constructor <;> nlinarith
    have t1' := abs_le.1 t1
    have t2' := abs_le.1 t2
    rw [ωb, abs_le]
    constructor <;> linarith
  have w2 : |(T.sl - T.sr) * T.w₀ / 2| ≤ 1 / 4 := by
    have hl := abs_le.1 T.hl
    have hr' := abs_le.1 T.hr
    rw [abs_le]
    constructor <;> nlinarith
  exact ⟨w1, w2⟩

/-- The bounds for the functions in the vector. -/
lemma bR (X : ℝ) (hX : |X| < 2) :
    (|T.β * T.r X| ≤ T.κ ∧ |T.β * T.r₁ X| ≤ T.κ ∧ |T.β * T.r₂ X| ≤ T.κ) ∧ |T.R X| ≤ T.κ ∧
    |T.R₁ X| ≤ T.κ ∧ |T.δ₁ * T.r₁ X| ≤ T.κ ∧ |T.δ₁ * T.r₂ X| ≤ T.κ ∧ |T.δ₁ * T.r X| ≤ T.κ := by
  obtain ⟨h1, h2, h3⟩ := T.br X hX
  have hw := T.hw
  have hε := T.hε
  have hS := T.Λ_nn
  have hs := T.small
  obtain ⟨a, ha⟩ : ∃ a, a = T.Λ * T.ε := ⟨_, rfl⟩
  have ha0 : 0 ≤ a := by rw [ha]; positivity
  have hSw : 0 ≤ T.Λ * T.w₀ := by positivity
  have hκ : T.κ =
      20 * (T.Λ * T.w₀) + 20 * a + 20 * (a * |T.β|) + 20 * (a * |T.δ₀|) + 20 * (a * |T.δ₁|) := by
    rw [κ, ha]
    ring
  have hκ1 : T.κ ≤ 1 / 4 := hs
  rw [← ha] at h1 h2 h3
  have n1 : 0 ≤ a * |T.β| := by positivity
  have n2 : 0 ≤ a * |T.δ₀| := by positivity
  have n3 : 0 ≤ a * |T.δ₁| := by positivity
  have key : ∀ c y k : ℝ, 0 ≤ k → |y| ≤ k * a → |c * y| ≤ k * (a * |c|) := fun c y k hk hy ↦ by
    rw [abs_mul]
    nlinarith [mul_le_mul_of_nonneg_left hy (abs_nonneg c)]
  have b1 := key T.β _ _ (by norm_num) h1
  have b2 := key T.β _ _ (by norm_num) h2
  have b3 := key T.β _ _ (by norm_num) h3
  have d1 := key T.δ₁ _ _ (by norm_num) h1
  have d2 := key T.δ₁ _ _ (by norm_num) h2
  have d3 := key T.δ₁ _ _ (by norm_num) h3
  obtain ⟨w1, w2⟩ := T.ωb_mem X hX
  have q : ∀ y : ℝ, ∀ k, 0 ≤ k → |T.β * y| ≤ k * (a * |T.β|) →
      |T.β ^ 2 * (T.r X * y)| ≤ k * (a * |T.β|) := fun y k hk hy ↦ by
    rw [show T.β ^ 2 * (T.r X * y) = T.β * T.r X * (T.β * y) by ring, abs_mul]
    have h : |T.β * T.r X| ≤ 1 := b1.trans (by linarith)
    calc _ ≤ 1 * (k * (a * |T.β|)) := mul_le_mul h hy (abs_nonneg _) zero_le_one
      _ = _ := one_mul _
  refine ⟨⟨by linarith, by linarith, by linarith⟩, ?_, ?_, by linarith, by linarith, by linarith⟩
  · have c1 := q _ _ (by norm_num) b2
    have c2 : |T.ωb X * T.r₁ X - (T.sl - T.sr) * T.w₀ / 2 * T.r X| ≤ 10 * a := by
      refine (abs_sub _ _).trans ?_
      rw [abs_mul, abs_mul]
      linarith [mul_le_mul w1 h2 (abs_nonneg _) (by norm_num),
        mul_le_mul w2 h1 (abs_nonneg _) (by norm_num)]
    rw [R]
    refine (abs_add_le _ _).trans ?_
    linarith [key T.δ₀ _ _ (by norm_num) c2]
  · have c1 := q _ _ (by norm_num) b3
    have c2 : |T.ωb X * T.r₂ X| ≤ 16 * a := by
      rw [abs_mul]
      linarith [mul_le_mul w1 h3 (abs_nonneg _) (by norm_num)]
    rw [R₁]
    refine (abs_add_le _ _).trans ?_
    linarith [key T.δ₀ _ _ (by norm_num) c2]

/-- **The crease in a tooth.** -/
noncomputable def cr : Cr where
  κ := T.κ
  t₀ := T.t₀
  β := T.β
  ω := T.ω
  ω₁ := T.ω₁
  ω₂ := T.ω₂
  r := T.r
  r₁ := T.r₁
  r₂ := T.r₂
  R := T.R
  R₁ := T.R₁
  M X := T.δ₁ * T.r₁ X
  M₁ X := T.δ₁ * T.r₂ X
  m X := T.δ₁ * T.r X
  w e := 1 + T.z - T.sp e * T.w₀
  a e := T.sp e * T.w₀
  ρ _ := T.ρ
  c₀ e := -ps e * T.δ₀ * T.ρ * T.ωb (ps e)
  c₁ _ := 0
  c₂ e := -ps e * T.δ₁ * T.ρ
  hκ := by
    have := T.Λ_nn
    have := T.hw
    have := T.hε
    unfold κ
    positivity
  hκ1 := T.small
  ht := T.ht
  dω := T.dω
  dω₁ := T.dω₁
  dr := T.dr
  dr₁ := T.dr₁
  dR := T.dR
  dM X := (T.dr₁ X).const_mul _
  dm X := (T.dr X).const_mul _
  bω x hx := by
    obtain ⟨h1, h2, h3⟩ := T.bω x hx
    have m1 : 0 ≤ T.Λ * T.w₀ := mul_nonneg T.Λ_nn T.hw.le
    have m2 : 20 * (T.Λ * T.w₀) ≤ T.κ := by
      have := T.Λ_nn
      have := T.hε
      have m3 : 0 ≤ 20 * T.Λ * (T.ε * (1 + |T.β| + |T.δ₀| + |T.δ₁|)) := by positivity
      rw [κ]
      linarith
    refine ⟨?_, ?_, ?_⟩ <;> linarith
  br x hx := by
    obtain ⟨h1, h2, h3⟩ := T.br x hx
    have m1 : 0 ≤ T.Λ * T.ε := mul_nonneg T.Λ_nn T.hε.le
    have m2 : 20 * (T.Λ * T.ε) ≤ T.κ := by
      have := T.Λ_nn
      have := T.hε
      have := T.hw
      have m3 : 0 ≤ 20 * T.Λ * (T.w₀ + T.ε * (|T.β| + |T.δ₀| + |T.δ₁|)) := by positivity
      rw [κ]
      linarith
    refine ⟨?_, ?_, ?_⟩ <;> linarith
  bβ x hx := (T.bR x hx).1
  bR x hx := (T.bR x hx).2
  ex e X hX := by
    obtain ⟨h1, h2, h3, h4⟩ := T.ex' e X hX
    have hp := ps_sq e
    refine ⟨h1, h2, h3, h4, T.exR e X hX, ?_, ?_⟩
    · rw [h4, ρ]
      ring
    · rw [h3, ρ]
      linear_combination (-(T.δ₁ * (T.ε * (T.sl + T.sr) / 2) * (1 - ps e * X))) * hp
  z₂ x hx := by
    have hw := T.hw
    have h : T.ω₂ x = 0 := by
      rw [ω₂, Tent.ξ₂, (rd₂_mem (by linarith : 0 < T.w₀ / 4) (T.w₀ * x)).2.2
        (by rw [abs_mul, abs_of_pos hw]; nlinarith)]
      ring
    have h' : T.r₂ x = 0 := by rw [r₂, h, mul_zero]
    refine ⟨h, h', ?_, ?_⟩
    · rw [R₁, h']
      ring
    · rw [h', mul_zero]

/-- **The creases in all teeth satisfy the assumptions of the boxes**, if the scales are small. -/
theorem exists_par : ∃ C : ℝ, 1 ≤ C ∧ ∀ T : Tn, C * T.κ ≤ 1 / 100 → ∃ p : Par, p.δ = C * T.κ ∧
    (∀ s, gC s p = T.cr.g s) ∧ (∀ s, vC s 0 p = T.cr.v₀ s) ∧ (∀ s, vC s 1 p = T.cr.v₁) ∧
    (T.β = 0 → T.δ₀ = 0 → T.δ₁ = 0 → p.Flat) := by
  obtain ⟨C, hC, h⟩ := Bx.exists_par
  refine ⟨C, hC, fun T hT ↦ ?_⟩
  obtain ⟨p, h1, -, h2, h3, h4, h5⟩ := h T.cr hT
  exact ⟨p, h1, h2, h3, h4, fun e1 e2 e3 ↦ h5 e1 fun e ↦ ⟨by simp [cr, e2], rfl, by simp [cr, e3]⟩⟩

end Tn

end Bx

end Confinement
