/-
Copyright (c) 2026 Sergio Conti, Francesco Maggi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sergio Conti, Francesco Maggi
-/
import Confinement.Mesh.Darts
import Confinement.Mesh.Fan

/-!
# The offset between two sites

[CM], Section 4.4, equation (4.4). For an admissible pair `sjet` contains the data at a point. For
two points at distance much smaller than `β / A` the differences of the data, in the centered gauge
at the first point, are small. The infinitesimal rotation is the one of the centered gauge in
`Admissible.vector_near`, so that no estimate for `∇²V` is needed.
-/

open Set Metric
open scoped RealInnerProductSpace

namespace Confinement

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)

open GFrame (J inner_two)

/-- The data of the pair at the point `x`. The rotation is computed at the distance `t β / A`. -/
noncomputable def sjet (F : ℝ² → ℝ) (V : ℝ² → ℝ²) (R : Region) (t : ℝ) (x : ℝ²) : SiteJet :=
  ⟨x, dvec F x, F x, V x, crot F V x (R.β x) (t * (R.β x / R.A))⟩

/-- The three estimates at two points give an equation for the difference of the rotations. -/
lemma dW_eq (a b : SiteJet) (z v : ℝ²) (f D D' : ℝ) : SiteJet.dW a b • J (z - b.x) =
    (D ^ 2 - D' ^ 2) • (z - b.x) + (v - a.v - (2 * (f - a.f)) • a.p + ⟪a.p, z - a.x⟫ • a.p - a.w •
    J (z - a.x) - D ^ 2 • (z - a.x)) - (v - b.v - (2 * (f - b.f)) • b.p + ⟪b.p, z - b.x⟫ • b.p -
    b.w • J (z - b.x) - D' ^ 2 • (z - b.x)) - (SiteJet.dU a b - D ^ 2 • (b.x - a.x)) -
    (2 * (f - b.f - ⟪b.p, z - b.x⟫ + ⟪b.p - a.p, z - b.x⟫)) • (b.p - a.p) +
    ⟪b.p - a.p, z - b.x⟫ • (b.p - a.p) := by
  ext i
  simp only [SiteJet.dU, SiteJet.dW, inner_two, PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply,
    smul_eq_mul]
  revert i
  refine Fin.forall_fin_two.2 ⟨?_, ?_⟩ <;> simp [J] <;> ring

lemma norm_grad_sub
    (F : ℝ² → ℝ) (x y : ℝ²) : ‖dvec F y - dvec F x‖ ≤ ‖fderiv ℝ F y - fderiv ℝ F x‖ := by
  obtain ⟨v, hv⟩ : ∃ v, v = dvec F y - dvec F x := ⟨_, rfl⟩
  rw [← hv]
  have h1 := (fderiv ℝ F y - fderiv ℝ F x).le_opNorm v
  have h2 : (fderiv ℝ F y - fderiv ℝ F x) v = ‖v‖ ^ 2 := by
    rw [sub_apply, ← inner_grad, ← inner_grad, ← inner_sub_left, ← hv, real_inner_self_eq_norm_sq]
  rw [h2, Real.norm_of_nonneg (sq_nonneg _)] at h1
  rcases (norm_nonneg v).eq_or_lt with h3 | h3
  · rw [← h3]
    exact norm_nonneg _
  · nlinarith

variable {δ Cδ : ℝ} {F : ℝ² → ℝ} {V : ℝ² → ℝ²} {R : Region}

/-- **[CM], (4.4)**, for the data at two points. -/
theorem Admissible.offset (h : Admissible δ Cδ F V R) (hδ : 0 ≤ δ) {x y : ℝ²}
    (hx : x ∈ R.Ω) {t : ℝ} (ht : 0 < t) (ht8 : t ≤ 1 / 8) (hxy : ‖y - x‖ ≤ t / 4 * (R.β x / R.A)) :
    y ∈ R.Ω ∧ |R.β y - R.β x| ≤ t / 4 * R.β x ∧ ‖(sjet F V R t y).p - (sjet F V R t x).p‖ ≤
    4 * t * R.β x ∧ |SiteJet.dE (sjet F V R t x) (sjet F V R t y)| ≤ 4 * t * R.β x *
    (t * (R.β x / R.A)) ∧ ‖SiteJet.dU (sjet F V R t x) (sjet F V R t y) - R.β x ^ 2 • (y - x)‖ ≤
    1000 * (δ + t) * R.β x ^ 2 * (t * (R.β x / R.A)) ∧
    |SiteJet.dW (sjet F V R t x) (sjet F V R t y)| ≤ 20000 * (δ + t) * R.β x ^ 2 := by
  have hA := h.A_pos
  have hD := h.β_pos x hx
  have hDA : 0 < R.β x / R.A := by positivity
  have hy4 : y ∈ closedBall x (t / 4 * (R.β x / R.A)) := by rwa [mem_closedBall, dist_eq_norm]
  have hy1 : y ∈ closedBall x (t * (R.β x / R.A)) :=
    closedBall_subset_closedBall (by gcongr; linarith) hy4
  have hyΩ := h.ball_subset hx (by linarith) hy1
  have hβy := h.near hy4
  have hDy := h.β_pos y hyΩ
  have hp : ‖(sjet F V R t y).p - (sjet F V R t x).p‖ ≤ 4 * t * R.β x :=
    (norm_grad_sub F x y).trans (h.fderiv_near hx (by linarith) hy1)
  have hE : |SiteJet.dE (sjet F V R t x) (sjet F V R t y)| ≤ 4 * t * R.β x * (t * (R.β x / R.A)) :=
    h.scalar_near hx (by linarith) hy1
  have hU : ‖SiteJet.dU (sjet F V R t x) (sjet F V R t y) - R.β x ^ 2 • (y - x)‖ ≤ 1000 * (δ + t) *
      R.β x ^ 2 * (t * (R.β x / R.A)) := h.vector_near hδ hx ht (by linarith) y hy1
  refine ⟨hyΩ, hβy, hp, hE, hU, ?_⟩
  -- a third point
  obtain ⟨r, hr⟩ : ∃ r, r = t * (R.β x / R.A) := ⟨_, rfl⟩
  have hr0 : 0 < r := by
    rw [hr]
    positivity
  have hD1 : R.β y ≤ 33 / 32 * R.β x := by
    have h1 := (abs_le.1 hβy).2
    have h2 : t / 4 * R.β x ≤ 1 / 32 * R.β x :=
      mul_le_mul_of_nonneg_right (by linarith) hD.le
    linarith
  have hD2 : 31 / 32 * R.β x ≤ R.β y := by
    have h1 := (abs_le.1 hβy).1
    have h2 : t / 4 * R.β x ≤ 1 / 32 * R.β x :=
      mul_le_mul_of_nonneg_right (by linarith) hD.le
    linarith
  have hry : t * (R.β y / R.A) ≤ 33 / 32 * r ∧ r / 4 ≤ t * (R.β y / R.A) := by
    have e1 : t * (R.β y / R.A) = t / R.A * R.β y := by ring
    have e2 : r = t / R.A * R.β x := by rw [hr]; ring
    have h1 : 0 < t / R.A := by positivity
    rw [e1, e2]
    constructor
    · calc _ ≤ t / R.A * (33 / 32 * R.β x) := by gcongr
        _ = _ := by ring
    · calc _ ≤ t / R.A * (31 / 32 * R.β x) := by
            have : 0 < t / R.A * R.β x := by positivity
            linarith
        _ ≤ _ := by gcongr
  obtain ⟨z, hz⟩ : ∃ z : ℝ², z = y + (r / 4) • !₂[1, 0] := ⟨_, rfl⟩
  have hzy : z - y = (r / 4) • (!₂[1, 0] : ℝ²) := by rw [hz, add_sub_cancel_left]
  have hzn : ‖z - y‖ = r / 4 := by
    rw [hzy, norm_smul, Real.norm_of_nonneg (by positivity), EuclideanSpace.norm_eq,
      Fin.sum_univ_two]
    simp
  have hzx : ‖z - x‖ ≤ r := by
    have h1 := norm_add_le (z - y) (y - x)
    rw [sub_add_sub_cancel, hzn] at h1
    have h2 : t / 4 * (R.β x / R.A) = r / 4 := by rw [hr]; ring
    linarith
  have m1 : z ∈ closedBall x (t * (R.β x / R.A)) := by rwa [mem_closedBall, dist_eq_norm, ← hr]
  have m2 : z ∈ closedBall y (t * (R.β y / R.A)) := by
    rw [mem_closedBall, dist_eq_norm, hzn]
    exact hry.2
  have e1 := h.vector_near hδ hx ht (by linarith) z m1
  have e2 := h.vector_near hδ hyΩ ht (by linarith) z m2
  have e3 := h.scalar_near hyΩ (by linarith) m2
  have key := dW_eq (sjet F V R t x) (sjet F V R t y) z (V z) (F z) (R.β x) (R.β y)
  have hJ : ‖J (z - y)‖ = r / 4 := by rw [Darts.norm_J, hzn]
  obtain ⟨W, hW⟩ : ∃ W, W = SiteJet.dW (sjet F V R t x) (sjet F V R t y) := ⟨_, rfl⟩
  obtain ⟨P, hP⟩ : ∃ P, P = (sjet F V R t y).p - (sjet F V R t x).p := ⟨_, rfl⟩
  rw [← hW] at key ⊢
  rw [← hP] at key hp
  obtain ⟨X₁, hX₁⟩ :
      ∃ X, X = V z - V x - (2 * (F z - F x)) • dvec F x + ⟪dvec F x, z - x⟫ • dvec F x -
      crot F V x (R.β x) (t * (R.β x / R.A)) • J (z - x) - R.β x ^ 2 • (z - x) := ⟨_, rfl⟩
  obtain ⟨X₂, hX₂⟩ :
      ∃ X, X = V z - V y - (2 * (F z - F y)) • dvec F y + ⟪dvec F y, z - y⟫ • dvec F y -
      crot F V y (R.β y) (t * (R.β y / R.A)) • J (z - y) - R.β y ^ 2 • (z - y) := ⟨_, rfl⟩
  obtain ⟨X₃, hX₃⟩ :
      ∃ X, X = SiteJet.dU (sjet F V R t x) (sjet F V R t y) - R.β x ^ 2 • (y - x) := ⟨_, rfl⟩
  obtain ⟨f, hf⟩ : ∃ f, f = F z - F y - ⟪dvec F y, z - y⟫ := ⟨_, rfl⟩
  have key' : W • J (z - y) = (R.β x ^ 2 - R.β y ^ 2) • (z - y) + X₁ - X₂ - X₃ -
      (2 * (f + ⟪P, z - y⟫)) • P + ⟪P, z - y⟫ • P := by
    rw [hX₁, hX₂, hX₃, hf]
    exact key
  rw [← hX₁, ← hr] at e1
  rw [← hX₂] at e2
  rw [← hX₃, ← hr] at hU
  rw [← hf] at e3
  -- the bounds of the terms
  obtain ⟨D, hDd⟩ : ∃ D, D = R.β x := ⟨_, rfl⟩
  obtain ⟨D', hDd'⟩ : ∃ D', D' = R.β y := ⟨_, rfl⟩
  obtain ⟨r', hr'⟩ : ∃ r', r' = t * (D' / R.A) := ⟨_, rfl⟩
  rw [← hDd] at hD hβy hp e1 hU hD1 hD2 key' ⊢
  rw [← hDd'] at hβy hDy e2 e3 hD1 hD2 key' hry
  rw [← hr'] at e2 e3 hry
  have hr'0 : 0 < r' := by linarith [hry.2]
  have hS : 0 < (δ + t) * D ^ 2 * r := by positivity
  have hT : 0 ≤ δ * D ^ 2 * r := by positivity
  have hT' : 0 < t * D ^ 2 * r := by positivity
  have b0 : |D ^ 2 - D' ^ 2| ≤ t * D ^ 2 := by
    have e : D ^ 2 - D' ^ 2 = -((D' - D) * (D' + D)) := by ring
    rw [e, abs_neg, abs_mul, abs_of_pos (by linarith : 0 < D' + D)]
    calc _ ≤ t / 4 * D * (3 * D) := by gcongr; linarith
      _ ≤ _ := by
        have : 0 < t * D ^ 2 := by positivity
        linarith
  have b1 : ‖(D ^ 2 - D' ^ 2) • (z - y)‖ ≤ t * D ^ 2 * r := by
    rw [norm_smul, hzn, Real.norm_eq_abs]
    calc _ ≤ t * D ^ 2 * (r / 4) := by gcongr
      _ ≤ _ := by linarith
  have b2 : ‖X₂‖ ≤ 1200 * ((δ + t) * D ^ 2 * r) := by
    refine e2.trans ?_
    calc _ ≤ 1000 * (δ + t) * (33 / 32 * D) ^ 2 * (33 / 32 * r) := by
          gcongr
          exact hry.1
      _ = 1000 * (33 / 32) ^ 3 * ((δ + t) * D ^ 2 * r) := by ring
      _ ≤ _ := by gcongr; norm_num
  have b3 : |⟪P, z - y⟫| ≤ t * D * r := by
    refine (abs_real_inner_le_norm _ _).trans ?_
    rw [hzn]
    calc _ ≤ 4 * t * D * (r / 4) := by gcongr
      _ = _ := by ring
  have b4 : |f| ≤ 5 * (t * D * r) := by
    refine e3.trans ?_
    calc _ ≤ 4 * t * (33 / 32 * D) * (33 / 32 * r) := by
          gcongr
          exact hry.1
      _ = 4 * (33 / 32) ^ 2 * (t * D * r) := by ring
      _ ≤ _ := by gcongr; norm_num
  have b5 : ‖(2 * (f + ⟪P, z - y⟫)) • P‖ ≤ 6 * (t * D ^ 2 * r) := by
    rw [norm_smul, Real.norm_eq_abs, abs_mul, abs_two]
    have := abs_add_le f ⟪P, z - y⟫
    calc _ ≤ 2 * (6 * (t * D * r)) * (4 * t * D) := by gcongr; linarith
      _ = 48 * t * (t * D ^ 2 * r) := by ring
      _ ≤ _ := by gcongr; linarith
  have b6 : ‖⟪P, z - y⟫ • P‖ ≤ t * D ^ 2 * r := by
    rw [norm_smul, Real.norm_eq_abs]
    calc _ ≤ t * D * r * (4 * t * D) := by gcongr
      _ = 4 * t * (t * D ^ 2 * r) := by ring
      _ ≤ 1 * (t * D ^ 2 * r) := by gcongr; linarith
      _ = _ := one_mul _
  have b7 : ‖W • J (z - y)‖ ≤ 5000 * ((δ + t) * D ^ 2 * r) := by
    rw [key']
    have c1 := norm_add_le ((D ^ 2 - D' ^ 2) • (z - y) + X₁ - X₂ - X₃ - (2 * (f + ⟪P, z - y⟫)) • P)
        (⟪P, z - y⟫ • P)
    have c2 := norm_sub_le ((D ^ 2 - D' ^ 2) • (z - y) + X₁ - X₂ - X₃) ((2 * (f + ⟪P, z - y⟫)) • P)
    have c3 := norm_sub_le ((D ^ 2 - D' ^ 2) • (z - y) + X₁ - X₂) X₃
    have c4 := norm_sub_le ((D ^ 2 - D' ^ 2) • (z - y) + X₁) X₂
    have c5 := norm_add_le ((D ^ 2 - D' ^ 2) • (z - y)) X₁
    linarith
  rw [norm_smul, hJ, Real.norm_eq_abs] at b7
  refine le_of_mul_le_mul_right ?_ (by positivity : 0 < r / 4)
  linarith

/-! ### The axis of a strip -/

/-- The site with the additional rotation `D² s`. -/
def SiteJet.rot (a : SiteJet) (c : ℝ) : SiteJet := ⟨a.x, a.p, a.f, a.v, a.w + c⟩

/-- **The direction of the strip**, [CM], (4.5), in a form which does not depend on the gauge. `C`
is the cut, `G`, `Z` are the values there and `g` is the gradient of `G` on the side of the
triangle. The axis is the line through `C` orthogonal to this vector. -/
noncomputable def SiteJet.axis (r : ℝ) (a b : SiteJet) (C : ℝ²) (G : ℝ) (Z g : ℝ²) : ℝ² :=
  b.fZ r C G Z - a.fZ r C G Z - (2 * (b.fG r C G - a.fG r C G)) • (r • g + (1 - r) • a.p)

/-- The terms with one factor `1 - r²`. -/
theorem SiteJet.axis_eq (r : ℝ) (hr : 1 + r ≠ 0) (a b : SiteJet) (c c' : ℝ) (C : ℝ²)
    (G : ℝ) (Z g : ℝ²) : SiteJet.axis r (a.rot c) (b.rot c') C G Z g = (1 - r ^ 2) •
    ((2 * r / (1 + r) * (G - a.f - ⟪a.p, C - a.x⟫ - dE a b)) • (b.p - a.p) + ((1 - r) / (1 + r) *
    ⟪b.p - a.p, C - b.x⟫) • (b.p - a.p) + dU a b + dW a b • J (C - b.x) - (2 * r / (1 + r) *
    (dE a b + ⟪b.p - a.p, C - b.x⟫)) • (g - a.p) + (c' • J (C - b.x) - c • J (C - a.x))) := by
  obtain ⟨k, hk⟩ : ∃ k, k = 2 * r / (1 + r) := ⟨_, rfl⟩
  obtain ⟨m, hm⟩ : ∃ m, m = (1 - r) / (1 + r) := ⟨_, rfl⟩
  have hk' : k * (1 + r) = 2 * r := by rw [hk, div_mul_cancel₀ _ hr]
  have hm' : m * (1 + r) = 1 - r := by rw [hm, div_mul_cancel₀ _ hr]
  rw [← hk, ← hm]
  ext i
  simp only [SiteJet.axis, SiteJet.rot, fZ, fG, dE, dU, dW, inner_two, PiLp.add_apply,
    PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
  obtain ⟨X, hX⟩ : ∃ X, X = G - a.f - (a.p 0 * (C 0 - a.x 0) + a.p 1 * (C 1 - a.x 1)) -
    (b.f - a.f - (a.p 0 * (b.x 0 - a.x 0) + a.p 1 * (b.x 1 - a.x 1))) := ⟨_, rfl⟩
  obtain ⟨Y, hY⟩ :
      ∃ Y, Y = (b.p 0 - a.p 0) * (C 0 - b.x 0) + (b.p 1 - a.p 1) * (C 1 - b.x 1) := ⟨_, rfl⟩
  obtain ⟨E, hE⟩ :
      ∃ E, E = b.f - a.f - (a.p 0 * (b.x 0 - a.x 0) + a.p 1 * (b.x 1 - a.x 1)) := ⟨_, rfl⟩
  revert i
  refine Fin.forall_fin_two.2 ⟨?_, ?_⟩ <;> simp only [J, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_fin_one, PiLp.sub_apply] <;> rw [← hX, ← hY, ← hE]
  · linear_combination (exp := 1) (-(1 - r) * (X * (b.p 0 - a.p 0) - (E + Y) * (g 0 - a.p 0))) *
        hk' - (1 - r) * Y * (b.p 0 - a.p 0) * hm' + 2 * r * (1 - r) * (b.p 0 - a.p 0) * (-hX) +
        (2 * r * (1 - r) * (g 0 - a.p 0) - (1 - r) ^ 2 * (b.p 0 - a.p 0)) * hY +
        2 * r * (1 - r) * (g 0 - a.p 0) * hE
  · linear_combination (exp := 1) (-(1 - r) * (X * (b.p 1 - a.p 1) - (E + Y) * (g 1 - a.p 1))) *
        hk' - (1 - r) * Y * (b.p 1 - a.p 1) * hm' + 2 * r * (1 - r) * (b.p 1 - a.p 1) * (-hX) +
        (2 * r * (1 - r) * (g 1 - a.p 1) - (1 - r) ^ 2 * (b.p 1 - a.p 1)) * hY +
        2 * r * (1 - r) * (g 1 - a.p 1) * hE

end Confinement
