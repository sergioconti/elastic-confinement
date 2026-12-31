/-
Copyright (c) 2026 Sergio Conti, Francesco Maggi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sergio Conti, Francesco Maggi
-/
import Confinement.Isotropy.Isotropy
import Confinement.Iteration.Basic
import Confinement.Mesh.Perturb

/-!
# Frames: the centered gauge and the rescaling to unit size

[CM], Sections 4.1 and 4.2. A `GFrame` contains a change of gauge, centered at a point `x`, a length
`l` and a slope `D`. It transforms the values `(f, v)` of a pair at a point `q` into normalized
values at the point `q / l`. Linked points remain linked. For an admissible pair `(F,V)` the
normalized pair is close to `(0, q)`. This is [CM], (4.1), for the values and not for the
derivatives, which suffices for the construction of the mesh. It follows from the three-point lemma.
-/

open Set Metric Filter Topology
open scoped ContDiff RealInnerProductSpace

namespace Confinement

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)

/-- The data of a change of gauge and of a rescaling. -/
structure GFrame where
  /-- the center -/
  x : ℝ²
  /-- the slope at the center -/
  p : ℝ²
  /-- the scalar at the center -/
  f₀ : ℝ
  /-- the vector at the center -/
  v₀ : ℝ²
  /-- the infinitesimal rotation -/
  w : ℝ
  /-- the unit of length -/
  l : ℝ
  /-- the unit of slope -/
  D : ℝ

namespace GFrame

/-- The rotation by a right angle. -/
def J (z : ℝ²) : ℝ² := !₂[-z 1, z 0]

/-- The normalized scalar at the point `q`. -/
noncomputable def S (a : GFrame) (q : ℝ²) (f : ℝ) : ℝ := (f - a.f₀ - ⟪a.p, q - a.x⟫) / (a.l * a.D)

/-- The normalized vector at the point `q`. -/
noncomputable def T (a : GFrame) (q : ℝ²) (f : ℝ) (v : ℝ²) : ℝ² := (a.l * a.D ^ 2)⁻¹ •
    (v - a.v₀ - (2 * (f - a.f₀)) • a.p + ⟪a.p, q - a.x⟫ • a.p - a.w • J (q - a.x)) + a.l⁻¹ • a.x

lemma T_apply (a : GFrame) (q : ℝ²) (f : ℝ) (v : ℝ²) (i : Fin 2) : a.T q f v i =
    (a.l * a.D ^ 2)⁻¹ * (v i - a.v₀ i - 2 * (f - a.f₀) * a.p i + ⟪a.p, q - a.x⟫ * a.p i -
      a.w * J (q - a.x) i) + a.l⁻¹ * a.x i := rfl

lemma inner_two (a b : ℝ²) : ⟪a, b⟫ = a 0 * b 0 + a 1 * b 1 := by
  simp only [PiLp.inner_apply, Fin.sum_univ_two, RCLike.inner_apply, conj_trivial]
  ring

/-- **Links do not depend on the frame.** -/
theorem linked_iff (a : GFrame) (hl : a.l ≠ 0) (hD : a.D ≠ 0) {q v q' v' : ℝ²} {f f' : ℝ} :
    Linked (a.l⁻¹ • q) (a.S q f) (a.T q f v) (a.l⁻¹ • q') (a.S q' f') (a.T q' f' v') ↔
      Linked q f v q' f' v' := by
  have key : ⟪a.T q' f' v' - a.T q f v, a.l⁻¹ • q' - a.l⁻¹ • q⟫ - (a.S q' f' - a.S q f) ^ 2 =
      (a.l ^ 2 * a.D ^ 2)⁻¹ * (⟪v' - v, q' - q⟫ - (f' - f) ^ 2) := by
    rw [inner_two, inner_two]
    simp only [PiLp.sub_apply, T_apply, PiLp.smul_apply, smul_eq_mul, S, J, inner_two,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    field_simp
    ring
  have h0 : (a.l ^ 2 * a.D ^ 2)⁻¹ ≠ 0 := by positivity
  rw [Linked, Linked, ← sub_eq_zero, key, mul_eq_zero, or_iff_right h0, sub_eq_zero]

/-- The inverse of `S`. -/
noncomputable def S' (a : GFrame) (q : ℝ²) (g : ℝ) : ℝ := a.l * a.D * g + a.f₀ + ⟪a.p, q - a.x⟫

/-- The inverse of `T`. -/
noncomputable def T' (a : GFrame) (q : ℝ²) (g : ℝ) (z : ℝ²) : ℝ² :=
  (a.l * a.D ^ 2) • (z - a.l⁻¹ • a.x) + a.v₀ + (2 * (a.S' q g - a.f₀)) • a.p -
    ⟪a.p, q - a.x⟫ • a.p + a.w • J (q - a.x)

lemma S_S' (a : GFrame) (hl : a.l ≠ 0) (hD : a.D ≠ 0) (q : ℝ²) (g : ℝ) : a.S q (a.S' q g) = g := by
  rw [S, S']
  field_simp
  ring

lemma T_T' (a : GFrame) (hl : a.l ≠ 0) (hD : a.D ≠ 0) (q : ℝ²) (g : ℝ) (z : ℝ²) :
    a.T q (a.S' q g) (a.T' q g z) = z := by
  have h : a.l * a.D ^ 2 ≠ 0 := by positivity
  rw [T, T']
  have e : ∀ u v₀ b c d : ℝ², u + v₀ + b - c + d - v₀ - b + c - d = u := fun u v₀ b c d ↦ by abel
  rw [e, smul_smul, inv_mul_cancel₀ h, one_smul, sub_add_cancel]

lemma S_inj (a : GFrame) (hl : a.l ≠ 0) (hD : a.D ≠ 0) {q : ℝ²} {f f' : ℝ}
    (h : a.S q f = a.S q f') : f = f' := by
  rw [S, S, div_left_inj₀ (by positivity)] at h
  linarith

lemma T_inj (a : GFrame) (hl : a.l ≠ 0) (hD : a.D ≠ 0) {q v v' : ℝ²} {f : ℝ}
    (h : a.T q f v = a.T q f v') : v = v' := by
  have h0 : (a.l * a.D ^ 2)⁻¹ ≠ 0 := by positivity
  rw [T, T, add_left_inj, smul_right_inj h0] at h
  simpa using h

/-- Averages: the normalized scalar is affine in `(q, f)`. -/
lemma S_sum (a : GFrame) {ι : Type*} [Fintype ι] {w : ι → ℝ} (hw : ∑ i, w i = 1) (q : ι → ℝ²)
    (f : ι → ℝ) : ∑ i, w i * a.S (q i) (f i) = a.S (∑ i, w i • q i) (∑ i, w i * f i) := by
  have h1 : ∑ i, w i * (f i - a.f₀ - ⟪a.p, q i - a.x⟫) =
      ∑ i, w i * f i - a.f₀ - ⟪a.p, ∑ i, w i • q i - a.x⟫ := by
    simp only [inner_sub_right, inner_sum, real_inner_smul_right, mul_sub, Finset.sum_sub_distrib,
      ← Finset.sum_mul, hw]
    ring
  simp only [S]
  rw [← h1, Finset.sum_div]
  exact Finset.sum_congr rfl fun i _ ↦ by ring

end GFrame

/-! ### The center without a gauge -/

/-- The value `(G, Z)` at the center `c` of a triangle is linked to the three vertices, and `G` is
above the affine interpolation of `F`. This does not depend on the frame. -/
def IsCenter (q : Fin 3 → ℝ²) (F : Fin 3 → ℝ) (V : Fin 3 → ℝ²) (c : ℝ²) (G : ℝ) (Z : ℝ²) : Prop :=
  (∀ i, Linked (q i) (F i) (V i) c G Z) ∧
    ∀ w : Fin 3 → ℝ, ∑ i, w i = 1 → ∑ i, w i • q i = c → ∑ i, w i * F i < G

/-- A vector with given scalar products with two independent vectors. -/
lemma exists_vec {a b : ℝ²} (h : LinearIndependent ℝ ![a, b]) (s t : ℝ) :
    ∃ p : ℝ², ⟪p, a⟫ = s ∧ ⟪p, b⟫ = t := by
  obtain ⟨K, η, hK, hη, H⟩ := exists_gradient h 0
  set m := |s| + |t| + 1 with hm
  have m0 : 0 < m := by positivity
  have hs : ∀ r, |r| ≤ m → |r * (η / 2 / m) - ⟪(0 : ℝ²), a⟫| ≤ η / 2 := fun r hr ↦ by
    rw [inner_zero_left, sub_zero, abs_mul, abs_of_pos (by positivity : 0 < η / 2 / m),
      mul_div_assoc', div_le_iff₀ m0, mul_comm]
    gcongr
  obtain ⟨-, γ, g1, g2, -⟩ := H a b (s * (η / 2 / m)) (t * (η / 2 / m)) (η / 2) (by linarith)
      (by rw [sub_self, norm_zero]; positivity) (by rw [sub_self, norm_zero]; positivity)
      (hs s (by rw [hm]; linarith [abs_nonneg t]))
      (by simpa using hs t (by rw [hm]; linarith [abs_nonneg s]))
  refine ⟨(η / 2 / m)⁻¹ • γ, ?_, ?_⟩
  · rw [real_inner_smul_left, g1]
    field_simp
  · rw [real_inner_smul_left, g2]
    field_simp

/-- There is at most one value at the center. -/
theorem IsCenter.unique {q : Fin 3 → ℝ²} {F : Fin 3 → ℝ} {V : Fin 3 → ℝ²} {c : ℝ²}
    (hq : LinearIndependent ℝ ![q 1 - q 0, q 2 - q 0]) {w : Fin 3 → ℝ} (hw : ∑ i, w i = 1)
    (hc : ∑ i, w i • q i = c) {G G' : ℝ} {Z Z' : ℝ²} (h : IsCenter q F V c G Z)
    (h' : IsCenter q F V c G' Z') : G = G' ∧ Z = Z' := by
  have h1 := h.2 w hw hc
  have h1' := h'.2 w hw hc
  set f := ∑ i, w i * F i with hf
  -- the gradient `p` of the interpolation
  obtain ⟨p, hp1, hp2⟩ := exists_vec hq (F 1 - F 0) (F 2 - F 0)
  have hp : ∀ i, F i = F 0 + ⟪p, q i - q 0⟫ := fun i ↦ by
    fin_cases i
    · simp
    · change F 1 = F 0 + ⟪p, q 1 - q 0⟫
      linarith
    · change F 2 = F 0 + ⟪p, q 2 - q 0⟫
      linarith
  have hfc : f = F 0 + ⟪p, c - q 0⟫ := by
    rw [hf, ← hc]
    have : ∀ i, w i * F i = w i * F 0 + (w i * ⟪p, q i⟫ - w i * ⟪p, q 0⟫) := fun i ↦ by
      rw [hp i, inner_sub_right]
      ring
    simp only [this, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.sum_mul, hw,
      inner_sub_right, inner_sum, real_inner_smul_right]
    ring
  have hi : ∀ i, ⟪Z - Z' - (2 * (G - G')) • p, q i - c⟫ =
      -(2 * 1 * ((G - G') * (G + G' - 2 * f) / 2)) := fun i ↦ by
      have k1 := h.1 i
      have k2 := h'.1 i
      have k3 : F i = f + ⟪p, q i - c⟫ := by
        rw [hp i, hfc, inner_sub_right, inner_sub_right, inner_sub_right]
        ring
      have k4 : ⟪Z - Z', c - q i⟫ = (G - G') * (G + G' - 2 * F i) := by
        rw [show Z - Z' = (Z - V i) - (Z' - V i) by abel, inner_sub_left, k1, k2]
        ring
      have k5 : ⟪Z - Z', q i - c⟫ = -⟪Z - Z', c - q i⟫ := by rw [← inner_neg_right, neg_sub]
      rw [inner_sub_left, real_inner_smul_left, k5, k4, k3]
      ring
  obtain ⟨e1, e2⟩ := center_nondegenerate (R := 1) (q₁ := q 0 - c) (q₂ := q 1 - c) (q₃ := q 2 - c)
    one_ne_zero (by simpa using hq) (hi 0) (hi 1) (hi 2)
  have e3 : G - G' = 0 := by
    have : (G - G') * (G + G' - 2 * f) = 0 := by linarith
    exact (mul_eq_zero.1 this).resolve_right (by linarith)
  refine ⟨by linarith, ?_⟩
  rw [e3, mul_zero, zero_smul, sub_zero] at e2
  exact sub_eq_zero.1 e2

/-- The definition of the center does not depend on the frame. -/
theorem GFrame.isCenter_iff (a : GFrame) (hl : 0 < a.l) (hD : 0 < a.D)
    {q : Fin 3 → ℝ²} {F : Fin 3 → ℝ} {V : Fin 3 → ℝ²} {c : ℝ²} {G : ℝ} {Z : ℝ²} :
    IsCenter (fun i ↦ a.l⁻¹ • q i) (fun i ↦ a.S (q i) (F i)) (fun i ↦ a.T (q i) (F i) (V i))
    (a.l⁻¹ • c) (a.S c G) (a.T c G Z) ↔ IsCenter q F V c G Z := by
  refine and_congr (forall_congr' fun i ↦ a.linked_iff hl.ne' hD.ne') (forall_congr' fun w ↦
    forall_congr' fun hw ↦ ?_)
  have h1 : ∑ i, w i • a.l⁻¹ • q i = a.l⁻¹ • c ↔ ∑ i, w i • q i = c := by
    simp only [smul_comm _ a.l⁻¹, ← Finset.smul_sum]
    exact smul_right_inj (inv_ne_zero hl.ne')
  rw [h1]
  refine forall_congr' fun hc ↦ ?_
  rw [a.S_sum hw, hc]
  have h2 : 0 < a.l * a.D := by positivity
  rw [GFrame.S, GFrame.S, div_lt_div_iff_of_pos_right h2]
  constructor <;> intro h <;> linarith

/-! ### The centered gauge of an admissible pair -/

/-- The gradient as a vector. -/
noncomputable def dvec (F : ℝ² → ℝ) (x : ℝ²) : ℝ² := !₂[fderiv ℝ F x (e 0), fderiv ℝ F x (e 1)]

lemma inner_grad (F : ℝ² → ℝ) (x d : ℝ²) : ⟪dvec F x, d⟫ = fderiv ℝ F x d := by
  rw [clm_expand (fderiv ℝ F x) d, GFrame.inner_two]
  simp only [dvec, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
  ring

section

variable {δ Cδ : ℝ} {F : ℝ² → ℝ} {V : ℝ² → ℝ²} {R : Region} (h : Admissible δ Cδ F V R)

include h

lemma Admissible.near {x y : ℝ²} {t : ℝ} (hy : y ∈ closedBall x (t * (R.β x / R.A))) :
    |R.β y - R.β x| ≤ t * R.β x := by
  have hA := h.A_pos
  have h1 := h.β_lip y x
  rw [mem_closedBall, dist_eq_norm] at hy
  calc _ ≤ R.A * (t * (R.β x / R.A)) := h1.trans (by gcongr)
    _ = _ := by field_simp

lemma Admissible.ball_subset {x : ℝ²} (hx : x ∈ R.Ω) {t : ℝ} (ht : t < 1) :
    closedBall x (t * (R.β x / R.A)) ⊆ R.Ω := by
  intro y hy
  by_contra h0
  have h1 := h.near hy
  have h2 := h.β_pos x hx
  rw [h.β_zero y h0, zero_sub, abs_neg, abs_of_pos h2] at h1
  nlinarith

/-- The slope is almost constant on small balls. -/
lemma Admissible.fderiv_near {x : ℝ²} (hx : x ∈ R.Ω) {t : ℝ} (ht : t < 1) {y : ℝ²}
    (hy : y ∈ closedBall x (t * (R.β x / R.A))) :
    ‖fderiv ℝ F y - fderiv ℝ F x‖ ≤ 4 * t * R.β x := by
  have hA := h.A_pos
  have h0 : 0 ≤ t * (R.β x / R.A) := dist_nonneg.trans hy
  have hseg : segment ℝ y x ⊆ R.Ω := ((convex_closedBall x _).segment_subset hy
    (mem_closedBall_self h0)).trans (h.ball_subset hx ht)
  have hd : ∀ i, ∀ z ∈ R.Ω, DifferentiableAt ℝ (fun x ↦ fderiv ℝ F x (e i)) z := fun i z hz ↦ by
    have h1 : ContDiffAt ℝ ∞ F z := h.smooth_F.contDiffAt (h.isOpen.mem_nhds hz)
    have h2 : ContDiffAt ℝ 1 (fderiv ℝ F) z := h1.fderiv_right (by norm_cast)
    exact (h2.differentiableAt one_ne_zero).clm_apply (differentiableAt_const _)
  have hb : ∀ i, |fderiv ℝ F y (e i) - fderiv ℝ F x (e i)| ≤ 2 * R.A * ‖y - x‖ := fun i ↦ by
    refine seg_le (hd i) (fun z hz ↦ ?_) hseg
    refine (clm_norm_le _).trans ?_
    have h1 := (abs_le_frob (hess F z) i 0).trans (h.hess_le z hz)
    have h2 := (abs_le_frob (hess F z) i 1).trans (h.hess_le z hz)
    simp only [hess] at h1 h2
    linarith
  rw [mem_closedBall, dist_eq_norm] at hy
  refine (clm_norm_le _).trans ?_
  have h3 := hb 0
  have h4 := hb 1
  calc _ ≤ 4 * R.A * ‖y - x‖ := by
        simp only [sub_apply]
        linarith
    _ ≤ 4 * R.A * (t * (R.β x / R.A)) := by gcongr
    _ = _ := by field_simp

lemma Admissible.differentiableAt_F {z : ℝ²} (hz : z ∈ R.Ω) : DifferentiableAt ℝ F z :=
  (h.smooth_F.contDiffAt (h.isOpen.mem_nhds hz)).differentiableAt (by simp)

lemma Admissible.differentiableAt_V {z : ℝ²} (hz : z ∈ R.Ω) : DifferentiableAt ℝ V z :=
  (h.smooth_V.contDiffAt (h.isOpen.mem_nhds hz)).differentiableAt (by simp)

/-- The scalar after subtraction of the affine function. -/
lemma Admissible.scalar_near {x : ℝ²} (hx : x ∈ R.Ω) {t : ℝ} (ht : t < 1) {y : ℝ²}
    (hy : y ∈ closedBall x (t * (R.β x / R.A))) :
    |F y - F x - ⟪dvec F x, y - x⟫| ≤ 4 * t * R.β x * (t * (R.β x / R.A)) := by
  have h0 : 0 ≤ t * (R.β x / R.A) := dist_nonneg.trans hy
  have h1 := (convex_closedBall x (t * (R.β x / R.A))).norm_image_sub_le_of_norm_hasFDerivWithin_le
    (f := fun z ↦ F z - fderiv ℝ F x z) (f' := fun z ↦ fderiv ℝ F z - fderiv ℝ F x)
    (C := 4 * t * R.β x) (fun z hz ↦
      ((h.differentiableAt_F (h.ball_subset hx ht hz)).hasFDerivAt.sub
        (fderiv ℝ F x).hasFDerivAt).hasFDerivWithinAt)
    (fun z hz ↦ h.fderiv_near hx ht hz) (mem_closedBall_self h0) hy
  have h4 : 0 ≤ 4 * t * R.β x := (norm_nonneg _).trans
    (h.fderiv_near hx ht (mem_closedBall_self h0))
  rw [Real.norm_eq_abs] at h1
  rw [mem_closedBall, dist_eq_norm] at hy
  rw [inner_grad, map_sub]
  calc _ = |F y - fderiv ℝ F x y - (F x - fderiv ℝ F x x)| := by congr 1; ring
    _ ≤ _ := h1.trans (by gcongr)

/-- The quadratic form of the defect. -/
lemma Admissible.form_near (hδ : 0 ≤ δ) {z : ℝ²} (hz : z ∈ R.Ω) (d : ℝ²) :
    |fderiv ℝ V z d 0 * d 0 + fderiv ℝ V z d 1 * d 1 - fderiv ℝ F z d ^ 2 -
      R.β z ^ 2 * (d 0 ^ 2 + d 1 ^ 2)| ≤ 2 * δ * R.β z ^ 2 * (d 0 ^ 2 + d 1 ^ 2) := by
  have hb : ∀ i j, |defect F V z i j - if i = j then R.β z ^ 2 else 0| ≤ δ * R.β z ^ 2 := fun i j ↦
    (abs_le_frob (fun i j ↦ defect F V z i j - if i = j then R.β z ^ 2 else 0) i j).trans
      (h.defect_le z hz)
  have hV : ∀ i, fderiv ℝ V z d i = d 0 * fderiv ℝ V z (e 0) i + d 1 * fderiv ℝ V z (e 1) i :=
    fun i ↦ by
      conv_lhs => rw [show d = d 0 • (e 0 : ℝ²) + d 1 • e 1 by ext j; fin_cases j <;> simp [e]]
      simp
  have hF : fderiv ℝ F z d = d 0 * fderiv ℝ F z (e 0) + d 1 * fderiv ℝ F z (e 1) := by
    conv_lhs => rw [show d = d 0 • (e 0 : ℝ²) + d 1 • e 1 by ext j; fin_cases j <;> simp [e]]
    simp
  have k00 := hb 0 0
  have k01 := hb 0 1
  have k11 := hb 1 1
  simp only [defect, ite_true, zero_ne_one, ite_false, sub_zero, Fin.isValue] at k00 k01 k11
  rw [hV, hV, hF]
  generalize fderiv ℝ V z (e 0) 0 = a at *
  generalize fderiv ℝ V z (e 0) 1 = b at *
  generalize fderiv ℝ V z (e 1) 0 = c at *
  generalize fderiv ℝ V z (e 1) 1 = g at *
  generalize fderiv ℝ F z (e 0) = f0 at *
  generalize fderiv ℝ F z (e 1) = f1 at *
  set κ := δ * R.β z ^ 2 with hκ
  have hκ0 : 0 ≤ κ := by positivity
  set s00 := (a + a) / 2 - f0 * f0 - R.β z ^ 2
  set s01 := (b + c) / 2 - f0 * f1
  set s11 := (g + g) / 2 - f1 * f1 - R.β z ^ 2
  have e1 : (d 0 * a + d 1 * c) * d 0 + (d 0 * b + d 1 * g) * d 1 - (d 0 * f0 + d 1 * f1) ^ 2 -
      R.β z ^ 2 * (d 0 ^ 2 + d 1 ^ 2) =
      s00 * d 0 ^ 2 + s01 * (2 * (d 0 * d 1)) + s11 * d 1 ^ 2 := by
    simp only [s00, s01, s11]
    ring
  have e2 : |2 * (d 0 * d 1)| ≤ d 0 ^ 2 + d 1 ^ 2 := by
    rw [abs_le]
    constructor <;> nlinarith [sq_nonneg (d 0 + d 1), sq_nonneg (d 0 - d 1)]
  rw [e1]
  calc _ ≤ |s00| * d 0 ^ 2 + |s01| * |2 * (d 0 * d 1)| + |s11| * d 1 ^ 2 := by
        refine (abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add ?_ ?_)) ?_)
        · rw [abs_mul, abs_of_nonneg (sq_nonneg (d 0))]
        · rw [abs_mul]
        · rw [abs_mul, abs_of_nonneg (sq_nonneg (d 1))]
    _ ≤ κ * d 0 ^ 2 + κ * (d 0 ^ 2 + d 1 ^ 2) + κ * d 1 ^ 2 := by gcongr
    _ = _ := by rw [hκ]; ring

omit h in
lemma scalar_bound {b D t δ n X Y y : ℝ} (hD : 0 ≤ D) (ht : 0 ≤ t) (ht4 : t ≤ 1 / 4) (hδ : 0 ≤ δ)
    (hn : 0 ≤ n) (h1 : -(t * D) ≤ b - D) (h2 : b - D ≤ t * D) (hX : |X| ≤ 2 * δ * b ^ 2 * n)
    (hY : |Y| ≤ 4 * t * D * y) (hy : y ^ 2 = n) :
    |X + Y ^ 2 + (b ^ 2 - D ^ 2) * n| ≤ 20 * (δ + t) * D ^ 2 * n := by
  have htD : 0 ≤ t * D := by positivity
  have htD2 : 0 ≤ t * D ^ 2 := by positivity
  have h3 : t * D ≤ D / 4 := by nlinarith
  have h8 : b ^ 2 ≤ 2 * D ^ 2 := by nlinarith
  have h9 : |b ^ 2 - D ^ 2| ≤ 3 * t * D ^ 2 := by
    rw [abs_le]
    constructor <;> nlinarith
  have h10 : (4 * t * D) ^ 2 ≤ 4 * t * D ^ 2 := by nlinarith
  have h7 : Y ^ 2 ≤ (4 * t * D * y) ^ 2 := sq_le_sq' (abs_le.1 hY).1 (abs_le.1 hY).2
  rw [mul_pow, hy] at h7
  have k1 : 2 * δ * b ^ 2 * n ≤ 2 * δ * (2 * D ^ 2) * n := by gcongr
  have k2 : (4 * t * D) ^ 2 * n ≤ 4 * t * D ^ 2 * n := by gcongr
  have k3 : |(b ^ 2 - D ^ 2) * n| ≤ 3 * t * D ^ 2 * n := by
    rw [abs_mul, abs_of_nonneg hn]
    gcongr
  have k4 : |Y ^ 2| = Y ^ 2 := abs_of_nonneg (sq_nonneg _)
  have k5 :=
    (abs_add_le (X + Y ^ 2) ((b ^ 2 - D ^ 2) * n)).trans (add_le_add_left (abs_add_le X _) _)
  have k6 : 0 ≤ t * D ^ 2 * n := by positivity
  have k7 : 0 ≤ δ * D ^ 2 * n := by positivity
  linarith

/-- The vector field in the gauge with slope zero at `x`, without the infinitesimal rotation and
minus the multiple `D²` of the identity. -/
noncomputable def cfield (F : ℝ² → ℝ) (V : ℝ² → ℝ²) (x : ℝ²) (D : ℝ) (y : ℝ²) : ℝ² :=
  V y - (2 * (F y - F x)) • dvec F x + ⟪dvec F x, y - x⟫ • dvec F x - D ^ 2 • (y - x)

/-- The infinitesimal rotation, computed from the values at `x` and at a second point at distance
`r`. -/
noncomputable def crot (F : ℝ² → ℝ) (V : ℝ² → ℝ²) (x : ℝ²) (D r : ℝ) : ℝ :=
  (cfield F V x D !₂[x 0 + r, x 1] 1 - cfield F V x D x 1) / r

/-- **The centered gauge.** The vector field after the change of gauge is close to a multiple of the
identity. -/
theorem Admissible.vector_near (hδ : 0 ≤ δ) {x : ℝ²} (hx : x ∈ R.Ω)
    {t : ℝ} (ht : 0 < t) (ht4 : t ≤ 1 / 4) : ∀ y ∈ closedBall x (t * (R.β x / R.A)),
    ‖V y - V x - (2 * (F y - F x)) • dvec F x + ⟪dvec F x, y - x⟫ • dvec F x -
    crot F V x (R.β x) (t * (R.β x / R.A)) • GFrame.J (y - x) - R.β x ^ 2 • (y - x)‖ ≤
    1000 * (δ + t) * R.β x ^ 2 * (t * (R.β x / R.A)) := by
  have hA := h.A_pos
  have hβ := h.β_pos x hx
  have hr : 0 < t * (R.β x / R.A) := by positivity
  set p := dvec F x with hp
  set D := R.β x with hD
  set m := 20 * (δ + t) * D ^ 2 with hm
  have hm0 : 0 ≤ m := by positivity
  set W : ℝ² → ℝ² := cfield F V x D with hW'
  have hW : W = fun y ↦ V y - (2 * (F y - F x)) • p + ⟪p, y - x⟫ • p - D ^ 2 • (y - x) := rfl
  have hWd : ∀ z ∈ closedBall x (t * (D / R.A)), HasFDerivAt W (fderiv ℝ V z -
      ((2 : ℝ) • fderiv ℝ F z).smulRight p + (fderiv ℝ F x).smulRight p -
        D ^ 2 • ContinuousLinearMap.id ℝ ℝ²) z := fun z hz ↦ by
    have hzΩ := h.ball_subset hx (by linarith) hz
    have h1 := (h.differentiableAt_V hzΩ).hasFDerivAt
    have h2 := (((h.differentiableAt_F hzΩ).hasFDerivAt.sub_const (F x)).const_mul 2).smul_const p
    have h3 : HasFDerivAt (fun y ↦ ⟪p, y - x⟫ • p) ((fderiv ℝ F x).smulRight p) z := by
      have h4 : HasFDerivAt (fun y ↦ ⟪p, y - x⟫) (fderiv ℝ F x) z := by
        have h5 : (fun y ↦ ⟪p, y - x⟫) = fun y ↦ fderiv ℝ F x y - fderiv ℝ F x x :=
          funext fun y ↦ by rw [hp, inner_grad, map_sub]
        rw [h5]
        exact (fderiv ℝ F x).hasFDerivAt.sub_const _
      exact h4.smul_const p
    have h6 : HasFDerivAt (fun y ↦ D ^ 2 • (y - x)) (D ^ 2 • ContinuousLinearMap.id ℝ ℝ²) z :=
      ((hasFDerivAt_id z).sub_const x).const_smul (D ^ 2)
    exact ((h1.sub h2).add h3).sub h6
  have hform : ∀ z ∈ closedBall x (t * (D / R.A)), ∀ d : ℝ²,
      |fderiv ℝ W z d 0 * d 0 + fderiv ℝ W z d 1 * d 1| ≤ m * (d 0 ^ 2 + d 1 ^ 2) := by
    intro z hz d
    have hzΩ := h.ball_subset hx (by linarith) hz
    have h1 := h.form_near hδ hzΩ d
    have h2 := abs_le.1 (h.near hz)
    have h3 := (fderiv ℝ F z - fderiv ℝ F x).le_of_opNorm_le (h.fderiv_near hx (by linarith) hz) d
    rw [Real.norm_eq_abs, sub_apply] at h3
    have h4 : fderiv ℝ F x d = p 0 * d 0 + p 1 * d 1 := by rw [← inner_grad, GFrame.inner_two]
    have h5 : ‖d‖ ^ 2 = d 0 ^ 2 + d 1 ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
      simp
    have h6 : fderiv ℝ W z d 0 * d 0 + fderiv ℝ W z d 1 * d 1 =
        (fderiv ℝ V z d 0 * d 0 + fderiv ℝ V z d 1 * d 1 - fderiv ℝ F z d ^ 2 -
          R.β z ^ 2 * (d 0 ^ 2 + d 1 ^ 2)) + (fderiv ℝ F z d - fderiv ℝ F x d) ^ 2 +
          (R.β z ^ 2 - D ^ 2) * (d 0 ^ 2 + d 1 ^ 2) := by
      rw [(hWd z hz).fderiv]
      simp only [sub_apply, add_apply, ContinuousLinearMap.smulRight_apply, FunLike.coe_smul,
        Pi.smul_apply, PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
        ContinuousLinearMap.id_apply]
      linear_combination (2 * fderiv ℝ F z d - fderiv ℝ F x d) * h4
    rw [h6, hm]
    exact scalar_bound hβ.le ht.le ht4 hδ (by positivity) h2.1 h2.2 h1 h3 h5
  intro y hy
  have hWx : W x = V x := by simp [hW]
  obtain ⟨h1, h2⟩ := rigid_of_chord (V := W) hm0 hr (fun q hq q' hq' ↦
    chord_of_fderiv (convex_closedBall x _) (fun z hz ↦ (hWd z hz).differentiableAt) hform hq hq')
    (p := !₂[x 0 + t * (D / R.A), x 1]) (by simp) (by simp) hy
  change |W y 0 - (W x 0 - crot F V x D (t * (D / R.A)) * (y 1 - x 1))| ≤ _ at h1
  change |W y 1 - (W x 1 + crot F V x D (t * (D / R.A)) * (y 0 - x 0))| ≤ _ at h2
  rw [hWx] at h1 h2
  generalize crot F V x D (t * (D / R.A)) = w at *
  refine (vec_norm_le _).trans ?_
  have e0 : (V y - V x - (2 * (F y - F x)) • p + ⟪p, y - x⟫ • p - w • GFrame.J (y - x) -
      D ^ 2 • (y - x)) 0 = W y 0 - (V x 0 - w * (y 1 - x 1)) := by
    simp [hW, GFrame.J]
    ring
  have e1 : (V y - V x - (2 * (F y - F x)) • p + ⟪p, y - x⟫ • p - w • GFrame.J (y - x) -
      D ^ 2 • (y - x)) 1 = W y 1 - (V x 1 + w * (y 0 - x 0)) := by
    simp [hW, GFrame.J]
    ring
  rw [e0, e1]
  have h3 : 0 ≤ (δ + t) * D ^ 2 * (t * (D / R.A)) := by positivity
  calc _ ≤ 7 * m * (t * (D / R.A)) + 15 * m * (t * (D / R.A)) := add_le_add h1 h2
    _ = 440 * ((δ + t) * D ^ 2 * (t * (D / R.A))) := by rw [hm]; ring
    _ ≤ _ := by linarith

/-- **The centered frame** at the point `x`, with unit of length `l` and unit of slope `D`. The
infinitesimal rotation is computed at the distance `K l`. -/
noncomputable def cframe (F : ℝ² → ℝ) (V : ℝ² → ℝ²) (K : ℝ) (x : ℝ²) (l D : ℝ) : GFrame :=
  ⟨x, dvec F x, F x, V x, crot F V x D (K * l), l, D⟩

/-- **The normalized pair is close to `(0, q)`**, on the ball with radius `K l` around the center,
if `l` is small compared to `β / A`. -/
theorem Admissible.frame_near (hδ : 0 ≤ δ) {x : ℝ²} (hx : x ∈ R.Ω) {K l : ℝ}
    (hK : 0 < K) (hl : 0 < l) (hKl : K * l * R.A ≤ R.β x / 4) :
    ∀ y ∈ closedBall x (K * l), |(cframe F V K x l (R.β x)).S y (F y)| ≤
    1000 * K * (δ + K * l * R.A / R.β x) ∧ ‖(cframe F V K x l (R.β x)).T y (F y) (V y) - l⁻¹ • y‖ ≤
    1000 * K * (δ + K * l * R.A / R.β x) := by
  have hA := h.A_pos
  have hβ := h.β_pos x hx
  set t := K * l * R.A / R.β x with ht
  have ht0 : 0 < t := by positivity
  have ht4 : t ≤ 1 / 4 := by
    rw [ht, div_le_iff₀ hβ]
    linarith
  have hr : t * (R.β x / R.A) = K * l := by
    rw [ht]
    field_simp
  have hb := h.vector_near hδ hx ht0 ht4
  intro y hy
  rw [← hr] at hy
  constructor
  · have h1 := h.scalar_near hx (by linarith) hy
    rw [hr] at h1
    change |(F y - F x - ⟪dvec F x, y - x⟫) / (l * R.β x)| ≤ _
    rw [abs_div, abs_of_pos (by positivity : 0 < l * R.β x), div_le_iff₀ (by positivity)]
    have h2 : 0 ≤ K * δ * (l * R.β x) := by positivity
    have h3 : 0 ≤ K * t * (l * R.β x) := by positivity
    linarith
  · have h1 := hb y hy
    rw [hr] at h1
    rw [cframe]
    generalize crot F V x (R.β x) (K * l) = w at *
    have e : (GFrame.mk x (dvec F x) (F x) (V x) w l (R.β x)).T y (F y) (V y) - l⁻¹ • y =
        (l * R.β x ^ 2)⁻¹ • (V y - V x - (2 * (F y - F x)) • dvec F x +
        ⟪dvec F x, y - x⟫ • dvec F x - w • GFrame.J (y - x) - R.β x ^ 2 • (y - x)) := by
      rw [GFrame.T]
      ext i
      simp only [PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      field_simp
      ring
    rw [e, norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity), inv_mul_le_iff₀ (by positivity)]
    exact h1.trans (le_of_eq (by ring))

end

end Confinement
