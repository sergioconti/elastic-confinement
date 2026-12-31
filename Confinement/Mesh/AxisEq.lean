/-
Copyright (c) 2026 Sergio Conti, Francesco Maggi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sergio Conti, Francesco Maggi
-/
import Confinement.Mesh.Offset

/-!
# The equation for the axis of a strip

[CM], Section 4.5. The condition that the junction is on the axis of a strip is written as the
linearized equation plus an error. The error is small, with a small Lipschitz constant, in the sense
of `Darts.solve`.
-/

open Set Metric
open scoped RealInnerProductSpace

namespace Confinement

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)

open GFrame (J inner_two)

lemma inner_diff {a a' b b' : ℝ²} {α A B γ : ℝ} (h1 : ‖a - a'‖ ≤ α) (h2 : ‖b‖ ≤ B) (h3 : ‖a'‖ ≤ A)
    (h4 : ‖b - b'‖ ≤ γ) : |⟪a, b⟫ - ⟪a', b'⟫| ≤ α * B + A * γ := by
  have e : ⟪a, b⟫ - ⟪a', b'⟫ = ⟪a - a', b⟫ + ⟪a', b - b'⟫ := by
    rw [inner_sub_left, inner_sub_right]
    ring
  rw [e]
  refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
  · exact (abs_real_inner_le_norm _ _).trans
      (mul_le_mul h1 h2 (norm_nonneg _) ((norm_nonneg _).trans h1))
  · exact (abs_real_inner_le_norm _ _).trans
      (mul_le_mul h3 h4 (norm_nonneg _) ((norm_nonneg _).trans h3))

lemma mul_diff {a a' b b' α A B γ : ℝ} (h1 : |a - a'| ≤ α) (h2 : |b| ≤ B) (h3 : |a'| ≤ A)
    (h4 : |b - b'| ≤ γ) : |a * b - a' * b'| ≤ α * B + A * γ := by
  have e : a * b - a' * b' = (a - a') * b + a' * (b - b') := by ring
  rw [e]
  refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
  · rw [abs_mul]
    exact mul_le_mul h1 h2 (abs_nonneg _) ((abs_nonneg _).trans h1)
  · rw [abs_mul]
    exact mul_le_mul h3 h4 (abs_nonneg _) ((abs_nonneg _).trans h3)

/-- The direction of the strip, in units of the offset. -/
noncomputable def dirn (d w₀ w₁ : ℝ²) (ρ m s t : ℝ) : ℝ² :=
  d + w₀ + m • w₁ + (ρ * t * (m - 1 / 2) - s * (1 / 2 + m)) • J d

/-- The error in the linearized equation. `y` is the vector from the midpoint of the edge to the
circumcenter. -/
noncomputable def axE (d y w₀ w₁ : ℝ²) (ρ : ℝ) (P : ℝ²) (m s t : ℝ) : ℝ :=
  ⟪dirn d w₀ w₁ ρ m s t, y + P - m • d⟫ - (⟪d, P⟫ - m * ‖d‖ ^ 2 - (s + t) / 2 * ⟪J d, y⟫)

lemma axE_eq {d y : ℝ²} (h : ⟪d, y⟫ = 0) (w₀ w₁ : ℝ²) (ρ : ℝ) (P : ℝ²) (m s t : ℝ) :
    axE d y w₀ w₁ ρ P m s t = ⟪w₀ + m • w₁, y + P - m • d⟫ +
      (ρ * t * (m - 1 / 2) - s * (1 / 2 + m)) * ⟪J d, P⟫ +
      ((ρ * t - s) * m - (ρ - 1) / 2 * t) * ⟪J d, y⟫ := by
  rw [axE, dirn, ← real_inner_self_eq_norm_sq]
  rw [inner_two] at h
  simp only [inner_two, PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, J,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
  linear_combination h

section

variable {d y w₀ w₁ : ℝ²} {ρ L ε R : ℝ} (hdy : ⟪d, y⟫ = 0) (hd : ‖d‖ ≤ L) (hy : ‖y‖ ≤ 2 * L)
  (hw₀ : ‖w₀‖ ≤ ε * L) (hw₁ : ‖w₁‖ ≤ ε * L) (hρ : |ρ - 1| ≤ ε)

include hdy hd hy hw₀

lemma axE_zero : |axE d y w₀ w₁ ρ 0 0 0 0| ≤ 2 * ε * L ^ 2 := by
  have hL : 0 ≤ L := (norm_nonneg _).trans hd
  rw [axE_eq hdy]
  simp only [zero_smul, add_zero, sub_zero, mul_zero, zero_mul, inner_zero_right]
  refine (abs_real_inner_le_norm _ _).trans ?_
  calc _ ≤ ε * L * (2 * L) := mul_le_mul hw₀ hy (norm_nonneg _) ((norm_nonneg _).trans hw₀)
    _ = _ := by ring

include hw₁ hρ

/-- **The Lipschitz constant.** -/
lemma axE_lip (hε : ε ≤ 1) (hR0 : 0 ≤ R) (hR : R ≤ 1 / 2) {r : ℝ} {P P' : ℝ²} {m s t m' s' t' : ℝ}
    (hP : ‖P‖ ≤ R * L) (hm : |m| ≤ R) (ht : |t| ≤ R)
    (hm' : |m'| ≤ R) (hs' : |s'| ≤ R) (ht' : |t'| ≤ R)
    (dP : ‖P - P'‖ ≤ r * L) (dm : |m - m'| ≤ r) (ds : |s - s'| ≤ r) (dt : |t - t'| ≤ r) :
    |axE d y w₀ w₁ ρ P m s t - axE d y w₀ w₁ ρ P' m' s' t'| ≤ (10 * ε + 25 * R) * r * L ^ 2 := by
  have hL : 0 ≤ L := (norm_nonneg _).trans hd
  have hr : 0 ≤ r := (abs_nonneg _).trans dm
  have hε0 : 0 ≤ ε := (abs_nonneg _).trans hρ
  have hρ2 : |ρ| ≤ 2 := by
    have := abs_le.1 hρ
    rw [abs_le]
    constructor <;> linarith
  have hJ : ‖J d‖ ≤ L := by rwa [Darts.norm_J]
  rw [axE_eq hdy, axE_eq hdy]
  -- the first term
  have t1 :
      |⟪w₀ + m • w₁, y + P - m • d⟫ - ⟪w₀ + m' • w₁, y + P' - m' • d⟫| ≤ 8 * ε * r * L ^ 2 := by
    have a1 : ‖(w₀ + m • w₁) - (w₀ + m' • w₁)‖ ≤ r * (ε * L) := by
      rw [add_sub_add_left_eq_sub, ← sub_smul, norm_smul, Real.norm_eq_abs]
      exact mul_le_mul dm hw₁ (norm_nonneg _) hr
    have a2 : ‖y + P - m • d‖ ≤ 4 * L := by
      have k1 : ‖m • d‖ ≤ R * L := by
        rw [norm_smul, Real.norm_eq_abs]
        exact mul_le_mul hm hd (norm_nonneg _) hR0
      have k2 : R * L ≤ 1 / 2 * L := by gcongr
      linarith [norm_sub_le (y + P) (m • d), norm_add_le y P]
    have a3 : ‖w₀ + m' • w₁‖ ≤ 2 * (ε * L) := by
      have k1 : ‖m' • w₁‖ ≤ 1 / 2 * (ε * L) := by
        rw [norm_smul, Real.norm_eq_abs]
        exact mul_le_mul (hm'.trans hR) hw₁ (norm_nonneg _) (by norm_num)
      have k2 : 0 ≤ ε * L := by positivity
      linarith [norm_add_le w₀ (m' • w₁)]
    have a4 : ‖(y + P - m • d) - (y + P' - m' • d)‖ ≤ 2 * r * L := by
      have k0 : (y + P - m • d) - (y + P' - m' • d) = (P - P') - (m - m') • d := by module
      have k1 : ‖(m - m') • d‖ ≤ r * L := by
        rw [norm_smul, Real.norm_eq_abs]
        exact mul_le_mul dm hd (norm_nonneg _) hr
      rw [k0]
      linarith [norm_sub_le (P - P') ((m - m') • d)]
    refine (inner_diff a1 a2 a3 a4).trans (le_of_eq ?_)
    ring
  -- the products of the parameters
  have b1 : |ρ * t| ≤ 2 * R := by
    rw [abs_mul]
    exact mul_le_mul hρ2 ht (abs_nonneg _) (by norm_num)
  have b1' : |ρ * t'| ≤ 2 * R := by
    rw [abs_mul]
    exact mul_le_mul hρ2 ht' (abs_nonneg _) (by norm_num)
  have b2 : |ρ * t - ρ * t'| ≤ 2 * r := by
    rw [← mul_sub, abs_mul]
    exact mul_le_mul hρ2 dt (abs_nonneg _) (by norm_num)
  have t2 : |(ρ * t * (m - 1 / 2) - s * (1 / 2 + m)) * ⟪J d, P⟫ -
      (ρ * t' * (m' - 1 / 2) - s' * (1 / 2 + m')) * ⟪J d, P'⟫| ≤ 9 * R * r * L ^ 2 := by
    have m1 := abs_le.1 hm
    have m2 := abs_le.1 hm'
    have a0 : |m - 1 / 2| ≤ 1 := by rw [abs_le]; constructor <;> linarith
    have a0' : |1 / 2 + m| ≤ 1 := by rw [abs_le]; constructor <;> linarith
    have a0'' : |m' - 1 / 2| ≤ 1 := by rw [abs_le]; constructor <;> linarith
    have a0''' : |1 / 2 + m'| ≤ 1 := by rw [abs_le]; constructor <;> linarith
    have a1 := mul_diff (b := m - 1 / 2) (b' := m' - 1 / 2) (γ := r) b2 a0 b1' (by
      rwa [sub_sub_sub_cancel_right])
    have a2 := mul_diff (b := 1 / 2 + m) (b' := 1 / 2 + m') (γ := r) ds a0' hs' (by
      rwa [add_sub_add_left_eq_sub])
    have a3 : |(ρ * t * (m - 1 / 2) - s * (1 / 2 + m)) -
        (ρ * t' * (m' - 1 / 2) - s' * (1 / 2 + m'))| ≤ 6 * r := by
      have k0 : (ρ * t * (m - 1 / 2) - s * (1 / 2 + m)) -
          (ρ * t' * (m' - 1 / 2) - s' * (1 / 2 + m')) = (ρ * t * (m - 1 / 2) -
          ρ * t' * (m' - 1 / 2)) - (s * (1 / 2 + m) - s' * (1 / 2 + m')) := by ring
      have k1 : R * r ≤ 1 / 2 * r := by gcongr
      rw [k0]
      linarith [abs_sub (ρ * t * (m - 1 / 2) - ρ * t' * (m' - 1 / 2))
        (s * (1 / 2 + m) - s' * (1 / 2 + m'))]
    have a4 : |ρ * t' * (m' - 1 / 2) - s' * (1 / 2 + m')| ≤ 3 * R := by
      have k1 : |ρ * t' * (m' - 1 / 2)| ≤ 2 * R * 1 := by
        rw [abs_mul]
        exact mul_le_mul b1' a0'' (abs_nonneg _) (by positivity)
      have k2 : |s' * (1 / 2 + m')| ≤ R * 1 := by
        rw [abs_mul]
        exact mul_le_mul hs' a0''' (abs_nonneg _) (by positivity)
      linarith [abs_sub (ρ * t' * (m' - 1 / 2)) (s' * (1 / 2 + m'))]
    have a5 : |⟪J d, P⟫| ≤ L * (R * L) :=
      (abs_real_inner_le_norm _ _).trans (mul_le_mul hJ hP (norm_nonneg _) hL)
    have a6 : |⟪J d, P⟫ - ⟪J d, P'⟫| ≤ L * (r * L) := by
      rw [← inner_sub_right]
      exact (abs_real_inner_le_norm _ _).trans (mul_le_mul hJ dP (norm_nonneg _) hL)
    refine (mul_diff a3 a5 a4 a6).trans (le_of_eq ?_)
    ring
  have t3 : |((ρ * t - s) * m - (ρ - 1) / 2 * t) * ⟪J d, y⟫ -
      ((ρ * t' - s') * m' - (ρ - 1) / 2 * t') * ⟪J d, y⟫| ≤ (12 * R + ε) * r * L ^ 2 := by
    have a1 : |(ρ * t - s) - (ρ * t' - s')| ≤ 3 * r := by
      have k0 : (ρ * t - s) - (ρ * t' - s') = (ρ * t - ρ * t') - (s - s') := by ring
      rw [k0]
      linarith [abs_sub (ρ * t - ρ * t') (s - s')]
    have a2 : |ρ * t' - s'| ≤ 3 * R := by linarith [abs_sub (ρ * t') s']
    have a3 := mul_diff a1 hm a2 dm
    have a4 : |(ρ - 1) / 2 * t - (ρ - 1) / 2 * t'| ≤ ε / 2 * r := by
      rw [← mul_sub, abs_mul, abs_div, abs_two]
      gcongr
    have a5 : |⟪J d, y⟫| ≤ L * (2 * L) :=
      (abs_real_inner_le_norm _ _).trans (mul_le_mul hJ hy (norm_nonneg _) hL)
    have a6 : |((ρ * t - s) * m - (ρ - 1) / 2 * t) - ((ρ * t' - s') * m' - (ρ - 1) / 2 * t')| ≤
        6 * R * r + ε / 2 * r := by
      have k0 : ((ρ * t - s) * m - (ρ - 1) / 2 * t) - ((ρ * t' - s') * m' - (ρ - 1) / 2 * t') =
        ((ρ * t - s) * m - (ρ * t' - s') * m') - ((ρ - 1) / 2 * t - (ρ - 1) / 2 * t') := by ring
      rw [k0]
      linarith [abs_sub ((ρ * t - s) * m - (ρ * t' - s') * m') ((ρ - 1) / 2 * t - (ρ - 1) / 2 * t')]
    rw [← sub_mul, abs_mul]
    calc
      _ ≤ (6 * R * r + ε / 2 * r) * (L * (2 * L)) := mul_le_mul a6 a5 (abs_nonneg _) (by positivity)
      _ = _ := by ring
  have e : ∀ a b c a' b' c' : ℝ, a + b + c - (a' + b' + c') = (a - a') + (b - b') + (c - c') :=
    fun _ _ _ _ _ _ ↦ by
    ring
  rw [e]
  have s1 := abs_add_le (⟪w₀ + m • w₁, y + P - m • d⟫ - ⟪w₀ + m' • w₁, y + P' - m' • d⟫ +
      ((ρ * t * (m - 1 / 2) - s * (1 / 2 + m)) * ⟪J d, P⟫ - (ρ * t' * (m' - 1 / 2) -
      s' * (1 / 2 + m')) * ⟪J d, P'⟫)) (((ρ * t - s) * m - (ρ - 1) / 2 * t) * ⟪J d, y⟫ -
      ((ρ * t' - s') * m' - (ρ - 1) / 2 * t') * ⟪J d, y⟫)
  have s2 := abs_add_le (⟪w₀ + m • w₁, y + P - m • d⟫ - ⟪w₀ + m' • w₁, y + P' - m' • d⟫)
      ((ρ * t * (m - 1 / 2) - s * (1 / 2 + m)) * ⟪J d, P⟫ -
      (ρ * t' * (m' - 1 / 2) - s' * (1 / 2 + m')) * ⟪J d, P'⟫)
  have p1 : 0 ≤ ε * r * L ^ 2 := by positivity
  have p2 : 0 ≤ R * r * L ^ 2 := by positivity
  linarith

end

/-! ### The small terms -/

namespace SiteJet

/-- The small terms at the midpoint of the edge. `g₀` is the value at the first site of the affine
extension, and `g` its gradient. -/
noncomputable def A₀ (r D : ℝ) (a b : SiteJet) (g₀ : ℝ) (g : ℝ²) : ℝ² :=
  (dU a b - D ^ 2 • (b.x - a.x)) - (dW a b / 2) • J (b.x - a.x) +
    (2 * r / (1 + r) * (g₀ - a.f - dE a b + ⟪g - a.p, b.x - a.x⟫ / 2) -
      (1 - r) / (1 + r) * (⟪b.p - a.p, b.x - a.x⟫ / 2)) • (b.p - a.p) -
    (2 * r / (1 + r) * (dE a b - ⟪b.p - a.p, b.x - a.x⟫ / 2)) • (g - a.p)

/-- The small terms which depend on the position of the cut. -/
noncomputable def A₁ (r : ℝ) (a b : SiteJet) (g : ℝ²) : ℝ² :=
  dW a b • J (b.x - a.x) + (2 * r / (1 + r) * ⟪g - a.p, b.x - a.x⟫ + (1 - r) / (1 + r) *
    ⟪b.p - a.p, b.x - a.x⟫) • (b.p - a.p) - (2 * r / (1 + r) * ⟪b.p - a.p, b.x - a.x⟫) • (g - a.p)

/-- **The direction of the strip** at the cut with parameter `m`. -/
theorem axis_form (r : ℝ) (hr : 1 + r ≠ 0) {D D' : ℝ} (hD : D ≠ 0) (a b : SiteJet) (g₀ m s t : ℝ)
    (Z g : ℝ²) : axis r (a.rot (D ^ 2 * s)) (b.rot (D' ^ 2 * t)) (a.x + (1 / 2 + m) • (b.x - a.x))
    (g₀ + (1 / 2 + m) * ⟪g, b.x - a.x⟫) Z g = ((1 - r ^ 2) * D ^ 2) • dirn (b.x - a.x)
    ((D ^ 2)⁻¹ • A₀ r D a b g₀ g) ((D ^ 2)⁻¹ • A₁ r a b g) ((D' / D) ^ 2) m s t := by
  rw [axis_eq r hr, mul_smul (1 - r ^ 2) (D ^ 2)]
  congr 1
  obtain ⟨d, hd⟩ : ∃ d, d = b.x - a.x := ⟨_, rfl⟩
  have e1 : a.x + (1 / 2 + m) • (b.x - a.x) - a.x = (1 / 2 + m) • d := by rw [hd]; module
  have e2 : a.x + (1 / 2 + m) • (b.x - a.x) - b.x = (m - 1 / 2) • d := by rw [hd]; module
  rw [e1, e2, dirn, A₀, A₁, ← hd]
  obtain ⟨u, hu⟩ : ∃ u, u = dU a b := ⟨_, rfl⟩
  obtain ⟨W, hW⟩ : ∃ W, W = dW a b := ⟨_, rfl⟩
  obtain ⟨E, hE⟩ : ∃ E, E = dE a b := ⟨_, rfl⟩
  obtain ⟨p, hp⟩ : ∃ p, p = b.p - a.p := ⟨_, rfl⟩
  obtain ⟨h, hh⟩ : ∃ h, h = g - a.p := ⟨_, rfl⟩
  have hg : g = h + a.p := by rw [hh, sub_add_cancel]
  rw [← hu, ← hW, ← hE, ← hp, ← hh, hg]
  obtain ⟨k, hk⟩ : ∃ k, k = 2 * r / (1 + r) := ⟨_, rfl⟩
  obtain ⟨n, hn⟩ : ∃ n, n = (1 - r) / (1 + r) := ⟨_, rfl⟩
  rw [← hk, ← hn]
  ext i
  simp only [inner_two, PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
  revert i
  refine Fin.forall_fin_two.2 ⟨?_, ?_⟩ <;> simp only [J, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_fin_one, PiLp.smul_apply, smul_eq_mul] <;> field_simp <;> ring

/-- **The bounds for the small terms.** -/
theorem small {r D L e B : ℝ} (hr0 : 0 ≤ r) (hr1 : r ≤ 1)
    (hD : 0 < D) (he : e ≤ 1) (hB : 1 ≤ B) {a b : SiteJet} {g₀ : ℝ}
    {g : ℝ²} (hd : ‖b.x - a.x‖ ≤ L) (hU : ‖dU a b - D ^ 2 • (b.x - a.x)‖ ≤ e * D ^ 2 * L)
    (hW : |dW a b| ≤ e * D ^ 2) (hE : |dE a b| ≤ e * D * L) (hp : ‖b.p - a.p‖ ≤ e * D)
    (hg₀ : |g₀ - a.f| ≤ B * D * L) (hg : ‖g - a.p‖ ≤ B * D) :
    ‖(D ^ 2)⁻¹ • A₀ r D a b g₀ g‖ ≤ 7 * B * e * L ∧ ‖(D ^ 2)⁻¹ • A₁ r a b g‖ ≤ 7 * B * e * L := by
  have hL : 0 ≤ L := (norm_nonneg _).trans hd
  have he0 : 0 ≤ e := by
    have := (norm_nonneg _).trans hp
    exact nonneg_of_mul_nonneg_left this hD
  have hB0 : 0 < B := zero_lt_one.trans_le hB
  obtain ⟨k, hk⟩ : ∃ k, k = 2 * r / (1 + r) := ⟨_, rfl⟩
  obtain ⟨n, hn⟩ : ∃ n, n = (1 - r) / (1 + r) := ⟨_, rfl⟩
  have k1 : |k| ≤ 1 := by
    rw [hk, abs_of_nonneg (by positivity), div_le_one (by positivity)]
    linarith
  have n1 : |n| ≤ 1 := by
    rw [hn, abs_of_nonneg (div_nonneg (by linarith) (by positivity)), div_le_one (by positivity)]
    linarith
  have mk : ∀ {k x X : ℝ}, |k| ≤ 1 → |x| ≤ X → |k * x| ≤ X := fun {k x X} h1 h2 ↦ by
    rw [abs_mul]
    calc _ ≤ 1 * X := mul_le_mul h1 h2 (abs_nonneg _) zero_le_one
      _ = X := one_mul X
  have i1 : |⟪g - a.p, b.x - a.x⟫| ≤ B * D * L :=
    (abs_real_inner_le_norm _ _).trans (mul_le_mul hg hd (norm_nonneg _) (by positivity))
  have i2 : |⟪b.p - a.p, b.x - a.x⟫| ≤ e * D * L :=
    (abs_real_inner_le_norm _ _).trans (mul_le_mul hp hd (norm_nonneg _) (by positivity))
  have half : ∀ x : ℝ, |x / 2| = |x| / 2 := fun x ↦ by rw [abs_div, abs_two]
  have q0 : 0 ≤ D ^ 2 * L := by positivity
  have q4 : 0 ≤ e * (D ^ 2 * L) := by positivity
  have q1 : e * (D ^ 2 * L) ≤ B * e * (D ^ 2 * L) := by
    have : 0 ≤ e * (D ^ 2 * L) := by positivity
    nlinarith
  have q2 : e * e * (D ^ 2 * L) ≤ e * (D ^ 2 * L) := by
    have : 0 ≤ e * (D ^ 2 * L) := by positivity
    nlinarith
  have q3 : e * (D * L) ≤ B * (D * L) := by
    have : 0 ≤ D * L := by positivity
    gcongr
    linarith
  have fin : ∀ v : ℝ², ‖v‖ ≤ 7 * B * e * (D ^ 2 * L) → ‖(D ^ 2)⁻¹ • v‖ ≤ 7 * B * e * L :=
    fun v hv ↦ by
    rw [norm_smul, norm_inv, Real.norm_of_nonneg (by positivity : 0 ≤ D ^ 2),
      inv_mul_le_iff₀ (by positivity)]
    linarith
  have j1 : ‖J (b.x - a.x)‖ ≤ L := by rwa [Darts.norm_J]
  constructor
  · refine fin _ ?_
    rw [A₀, ← hk, ← hn]
    have x1 : |k * (g₀ - a.f - dE a b + ⟪g - a.p, b.x - a.x⟫ / 2)| ≤ 5 / 2 * B * (D * L) := by
      refine mk k1 ?_
      have := half ⟪g - a.p, b.x - a.x⟫
      linarith [abs_add_le (g₀ - a.f - dE a b) (⟪g - a.p, b.x - a.x⟫ / 2),
        abs_sub (g₀ - a.f) (dE a b)]
    have x2 : |n * (⟪b.p - a.p, b.x - a.x⟫ / 2)| ≤ B * (D * L) := by
      refine mk n1 ?_
      have := half ⟪b.p - a.p, b.x - a.x⟫
      have : 0 ≤ e * (D * L) := by positivity
      linarith
    have x3 : |k * (dE a b - ⟪b.p - a.p, b.x - a.x⟫ / 2)| ≤ 3 / 2 * (e * D * L) := by
      refine mk k1 ?_
      have := half ⟪b.p - a.p, b.x - a.x⟫
      linarith [abs_sub (dE a b) (⟪b.p - a.p, b.x - a.x⟫ / 2)]
    have x4 := abs_sub (k * (g₀ - a.f - dE a b + ⟪g - a.p, b.x - a.x⟫ / 2))
        (n * (⟪b.p - a.p, b.x - a.x⟫ / 2))
    have y1 : ‖(dW a b / 2) • J (b.x - a.x)‖ ≤ e * D ^ 2 / 2 * L := by
      rw [norm_smul, Real.norm_eq_abs, half]
      gcongr
    have y2 : ‖(k * (g₀ - a.f - dE a b + ⟪g - a.p, b.x - a.x⟫ / 2) -
        n * (⟪b.p - a.p, b.x - a.x⟫ / 2)) • (b.p - a.p)‖ ≤ 7 / 2 * B * (D * L) * (e * D) := by
      rw [norm_smul, Real.norm_eq_abs]
      exact mul_le_mul (by linarith) hp (norm_nonneg _) (by positivity)
    have y3 : ‖(k * (dE a b - ⟪b.p - a.p, b.x - a.x⟫ / 2)) • (g - a.p)‖ ≤
        3 / 2 * (e * D * L) * (B * D) := by
      rw [norm_smul, Real.norm_eq_abs]
      exact mul_le_mul x3 hg (norm_nonneg _) (by positivity)
    have z1 := norm_sub_le ((dU a b - D ^ 2 • (b.x - a.x)) - (dW a b / 2) • J (b.x - a.x) +
        (k * (g₀ - a.f - dE a b + ⟪g - a.p, b.x - a.x⟫ / 2) - n * (⟪b.p - a.p, b.x - a.x⟫ / 2)) •
        (b.p - a.p)) ((k * (dE a b - ⟪b.p - a.p, b.x - a.x⟫ / 2)) • (g - a.p))
    have z2 := norm_add_le ((dU a b - D ^ 2 • (b.x - a.x)) - (dW a b / 2) • J (b.x - a.x))
        ((k * (g₀ - a.f - dE a b + ⟪g - a.p, b.x - a.x⟫ / 2) - n * (⟪b.p - a.p, b.x - a.x⟫ / 2)) •
        (b.p - a.p))
    have z3 := norm_sub_le (dU a b - D ^ 2 • (b.x - a.x)) ((dW a b / 2) • J (b.x - a.x))
    linarith
  · refine fin _ ?_
    rw [A₁, ← hk, ← hn]
    have x1 := mk k1 i1
    have x2 := mk n1 i2
    have x3 := mk k1 i2
    have x4 := abs_add_le (k * ⟪g - a.p, b.x - a.x⟫) (n * ⟪b.p - a.p, b.x - a.x⟫)
    have y1 : ‖dW a b • J (b.x - a.x)‖ ≤ e * D ^ 2 * L := by
      rw [norm_smul, Real.norm_eq_abs]
      gcongr
    have y2 : ‖(k * ⟪g - a.p, b.x - a.x⟫ + n * ⟪b.p - a.p, b.x - a.x⟫) • (b.p - a.p)‖ ≤
        2 * B * (D * L) * (e * D) := by
      rw [norm_smul, Real.norm_eq_abs]
      exact mul_le_mul (by linarith) hp (norm_nonneg _) (by positivity)
    have y3 : ‖(k * ⟪b.p - a.p, b.x - a.x⟫) • (g - a.p)‖ ≤ e * D * L * (B * D) := by
      rw [norm_smul, Real.norm_eq_abs]
      exact mul_le_mul x3 hg (norm_nonneg _) (by positivity)
    have z1 := norm_sub_le (dW a b • J (b.x - a.x) + (k * ⟪g - a.p, b.x - a.x⟫ +
        n * ⟪b.p - a.p, b.x - a.x⟫) • (b.p - a.p)) ((k * ⟪b.p - a.p, b.x - a.x⟫) • (g - a.p))
    have z2 := norm_add_le (dW a b • J (b.x - a.x))
      ((k * ⟪g - a.p, b.x - a.x⟫ + n * ⟪b.p - a.p, b.x - a.x⟫) • (b.p - a.p))
    linarith

end SiteJet

end Confinement
