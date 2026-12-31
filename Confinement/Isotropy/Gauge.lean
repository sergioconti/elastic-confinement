/-
Copyright (c) 2026 Sergio Conti, Francesco Maggi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sergio Conti, Francesco Maggi
-/
import Confinement.Isotropy.Average
import Confinement.Propositions

/-!
# Pairs with a defect between two multiples of the identity, and the centered gauge

The input of [CM], Section 5.2, and the choice of the gauge at a point: the slope of the scalar
vanishes, and by the three-point lemma the vector field is small after subtracting an infinitesimal
rigid motion.
-/

open MeasureTheory Set Metric Filter Topology
open scoped ContDiff NNReal

namespace Confinement

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)

/-- The quadratic form `d · S(G,Z) d` of the defect, with `Z` given by its components. -/
noncomputable def qs (G : ℝ² → ℝ) (Z : Fin 2 → ℝ² → ℝ) (y d : ℝ²) : ℝ :=
  fderiv ℝ (Z 0) y d * d 0 + fderiv ℝ (Z 1) y d * d 1 - fderiv ℝ G y d ^ 2

/-- The components of a vector field. -/
def comps (V : ℝ² → ℝ²) (j : Fin 2) (y : ℝ²) : ℝ := V y j

/-- **[CM], (5.4)**: the defect of the pair is between `c₁ β² Id` and `C₁ β² Id` almost everywhere,
and `F` has second derivatives bounded by `A`. The latter is stated as a Lipschitz condition for the
gradient, on segments contained in `Ω`. -/
structure TwoSided (c₁ C₁ : ℝ) (F : ℝ² → ℝ) (V : ℝ² → ℝ²) (R : Region) : Prop where
  isOpen : IsOpen R.Ω
  A_pos : 0 < R.A
  β_pos : ∀ q ∈ R.Ω, 0 < R.β q
  β_zero : ∀ q ∉ R.Ω, R.β q = 0
  β_lip : ∀ q q', |R.β q - R.β q'| ≤ R.A * ‖q - q'‖
  lip_F : ∃ K, LipschitzWith K F
  lip_V : ∃ K, LipschitzWith K V
  diff_F : ∀ q ∈ R.Ω, DifferentiableAt ℝ F q
  hess_F : ∀ q q', segment ℝ q q' ⊆ R.Ω → ‖fderiv ℝ F q - fderiv ℝ F q'‖ ≤ R.A * ‖q - q'‖
  defect : ∀ᵐ q, q ∈ R.Ω → ∀ d : ℝ², c₁ * R.β q ^ 2 * ‖d‖ ^ 2 ≤ qs F (comps V) q d ∧
    qs F (comps V) q d ≤ C₁ * R.β q ^ 2 * ‖d‖ ^ 2

lemma normSq (d : ℝ²) : ‖d‖ ^ 2 = d 0 ^ 2 + d 1 ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
  simp

lemma lip_comps {V : ℝ² → ℝ²} {K : ℝ≥0} (h : LipschitzWith K V) (j : Fin 2) :
    LipschitzWith K (comps V j) := LipschitzWith.of_dist_le_mul fun x y ↦ by
  refine le_trans ?_ (h.dist_le_mul x y)
  rw [Real.dist_eq, dist_eq_norm]
  simpa [comps] using PiLp.norm_apply_le (V x - V y) j

/-- The change of gauge for the scalar. -/
def gF (p : ℝ² →L[ℝ] ℝ) (r : ℝ) (G : ℝ² → ℝ) (y : ℝ²) : ℝ := G y + -(p y + r)

/-- The change of gauge for a component `Z = Zⱼ` of the vector field, with `k = p eⱼ`. -/
def gV (p : ℝ² →L[ℝ] ℝ) (k : ℝ) (E : ℝ² →L[ℝ] ℝ) (s : ℝ) (G Z : ℝ² → ℝ) (y : ℝ²) : ℝ :=
  Z y + -(2 * k) * G y + ((k • p - E) y + -s)

lemma fderiv_gF {p : ℝ² →L[ℝ] ℝ} {r : ℝ} {G : ℝ² → ℝ} {y : ℝ²} (hG : DifferentiableAt ℝ G y) :
    fderiv ℝ (gF p r G) y = fderiv ℝ G y - p := by
  have := hG.hasFDerivAt.add (p.hasFDerivAt.add_const r (x := y)).neg
  rw [show gF p r G = G + -(fun y ↦ p y + r) from rfl, this.fderiv, sub_eq_add_neg]

lemma fderiv_gV {p E : ℝ² →L[ℝ] ℝ} {k s : ℝ} {G Z : ℝ² → ℝ} {y : ℝ²}
    (hG : DifferentiableAt ℝ G y) (hZ : DifferentiableAt ℝ Z y) :
    fderiv ℝ (gV p k E s G Z) y = fderiv ℝ Z y - (2 * k) • fderiv ℝ G y + k • p - E := by
  have h := (hZ.hasFDerivAt.add (hG.hasFDerivAt.const_mul (-(2 * k)))).add
    ((k • p - E).hasFDerivAt.add_const (-s) (x := y))
  have h2 : HasFDerivAt (gV p k E s G Z) _ y := h
  rw [h2.fderiv, neg_smul]
  abel

/-- The defect does not depend on the gauge. -/
lemma qs_gauge {p : ℝ² →L[ℝ] ℝ} {E : Fin 2 → ℝ² →L[ℝ] ℝ} {r : ℝ} {s : Fin 2 → ℝ} {G : ℝ² → ℝ}
    {Z : Fin 2 → ℝ² → ℝ} {y : ℝ²} (hG : DifferentiableAt ℝ G y)
    (hZ : ∀ j, DifferentiableAt ℝ (Z j) y) (hE : ∀ d : ℝ², E 0 d * d 0 + E 1 d * d 1 = 0) (d : ℝ²) :
    qs (gF p r G) (fun j ↦ gV p (p (e j)) (E j) (s j) G (Z j)) y d = qs G Z y d := by
  have hp : p d = d 0 * p (e 0) + d 1 * p (e 1) := by
    conv_lhs => rw [show d = d 0 • (e 0 : ℝ²) + d 1 • e 1 by ext j; fin_cases j <;> simp [e]]
    simp
  simp only [qs]
  rw [fderiv_gF hG, fderiv_gV hG (hZ 0), fderiv_gV hG (hZ 1)]
  simp only [add_apply, sub_apply, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul]
  linear_combination (2 * fderiv ℝ G y d - p d) * hp - hE d

section

variable {c₁ C₁ : ℝ} {F : ℝ² → ℝ} {V : ℝ² → ℝ²} {R : Region} (h : TwoSided c₁ C₁ F V R)

include h

/-- The scale `l = β / A` is `1`-Lipschitz. -/
lemma TwoSided.scale_lip (x y : ℝ²) : |R.β x / R.A - R.β y / R.A| ≤ ‖x - y‖ := by
  have := h.A_pos
  rw [← sub_div, abs_div, abs_of_pos this, div_le_iff₀ this, mul_comm]
  exact h.β_lip x y

lemma TwoSided.near {x y : ℝ²} {t : ℝ} (hy : y ∈ closedBall x (t * (R.β x / R.A))) :
    |R.β y - R.β x| ≤ t * R.β x := by
  have hA := h.A_pos
  have h1 := h.β_lip y x
  rw [mem_closedBall, dist_eq_norm] at hy
  calc _ ≤ R.A * (t * (R.β x / R.A)) := h1.trans (by gcongr)
    _ = _ := by field_simp

lemma TwoSided.ball_subset {x : ℝ²} (hx : x ∈ R.Ω) {t : ℝ} (ht : t < 1) :
    closedBall x (t * (R.β x / R.A)) ⊆ R.Ω := by
  intro y hy
  by_contra h0
  have h1 := h.near hy
  have h2 := h.β_pos x hx
  rw [h.β_zero y h0, zero_sub, abs_neg, abs_of_pos h2] at h1
  nlinarith

lemma TwoSided.fderiv_near {x : ℝ²} (hx : x ∈ R.Ω) {t : ℝ} (ht : t < 1) {y : ℝ²}
    (hy : y ∈ closedBall x (t * (R.β x / R.A))) :
    ‖fderiv ℝ F y - fderiv ℝ F x‖ ≤ t * R.β x := by
  have hA := h.A_pos
  have h0 : 0 ≤ t * (R.β x / R.A) := dist_nonneg.trans hy
  have h1 := h.hess_F y x (((convex_closedBall x _).segment_subset hy
    (mem_closedBall_self h0)).trans (h.ball_subset hx ht))
  rw [mem_closedBall, dist_eq_norm] at hy
  calc _ ≤ R.A * (t * (R.β x / R.A)) := h1.trans (by gcongr)
    _ = _ := by field_simp

/-- The scalar in the centered gauge. -/
lemma TwoSided.gF_le {x : ℝ²} (hx : x ∈ R.Ω) {t : ℝ} (ht : t < 1) {y : ℝ²}
    (hy : y ∈ closedBall x (t * (R.β x / R.A))) :
    |gF (fderiv ℝ F x) (F x - fderiv ℝ F x x) F y| ≤ t ^ 2 * (R.β x * (R.β x / R.A)) := by
  have h0 : 0 ≤ t * (R.β x / R.A) := dist_nonneg.trans hy
  have h1 := (convex_closedBall x (t * (R.β x / R.A))).norm_image_sub_le_of_norm_hasFDerivWithin_le
    (f := gF (fderiv ℝ F x) (F x - fderiv ℝ F x x) F) (f' := fun z ↦ fderiv ℝ F z - fderiv ℝ F x)
    (C := t * R.β x) (fun z hz ↦ by
      have hd := h.diff_F z (h.ball_subset hx ht hz)
      have h2 : DifferentiableAt ℝ (gF (fderiv ℝ F x) (F x - fderiv ℝ F x x) F) z := by
        unfold gF; fun_prop
      rw [← fderiv_gF hd]
      exact h2.hasFDerivAt.hasFDerivWithinAt)
    (fun z hz ↦ h.fderiv_near hx ht hz) (mem_closedBall_self h0) hy
  have h3 : gF (fderiv ℝ F x) (F x - fderiv ℝ F x x) F x = 0 := by simp [gF]
  rw [h3, sub_zero, Real.norm_eq_abs] at h1
  rw [mem_closedBall, dist_eq_norm] at hy
  have h4 : 0 ≤ t * R.β x := (norm_nonneg _).trans
    (h.fderiv_near hx ht (mem_closedBall_self h0))
  calc _ ≤ t * R.β x * (t * (R.β x / R.A)) := h1.trans (by gcongr)
    _ = _ := by ring

/-- The form of the symmetrized gradient in the centered gauge. -/
lemma TwoSided.form {x : ℝ²} {E : Fin 2 → ℝ² →L[ℝ] ℝ} {s : Fin 2 → ℝ}
    (hE : ∀ d : ℝ², E 0 d * d 0 + E 1 d * d 1 = 0) :
    ∀ᵐ y, y ∈ R.Ω → ∀ d : ℝ²,
      fderiv ℝ (gV (fderiv ℝ F x) (fderiv ℝ F x (e 0)) (E 0) (s 0) F (comps V 0)) y d * d 0 +
        fderiv ℝ (gV (fderiv ℝ F x) (fderiv ℝ F x (e 1)) (E 1) (s 1) F (comps V 1)) y d * d 1 =
      qs F (comps V) y d + ((fderiv ℝ F y - fderiv ℝ F x) d) ^ 2 := by
  obtain ⟨K, hK⟩ := h.lip_V
  filter_upwards [(lip_comps hK 0).ae_differentiableAt, (lip_comps hK 1).ae_differentiableAt]
    with y h0 h1 hy d
  have hd := h.diff_F y hy
  have h2 := qs_gauge (p := fderiv ℝ F x) (r := 0) (s := s) hd
    (fun j ↦ by fin_cases j; exacts [h0, h1]) hE d
  rw [← h2, qs, fderiv_gF hd]
  ring

/-- **The centered gauge** of the vector field, by the three-point lemma. -/
theorem TwoSided.exists_gauge (hc : 0 ≤ c₁) (hC : 0 ≤ C₁) {x : ℝ²} (hx : x ∈ R.Ω) {t : ℝ}
    (ht : 0 < t) (ht4 : t ≤ 1 / 4) : ∃ (E : Fin 2 → ℝ² →L[ℝ] ℝ) (s : Fin 2 → ℝ),
      (∀ d : ℝ², E 0 d * d 0 + E 1 d * d 1 = 0) ∧ ∀ j, ∀ y ∈ closedBall x (t * (R.β x / R.A)),
        |gV (fderiv ℝ F x) (fderiv ℝ F x (e j)) (E j) (s j) F (comps V j) y| ≤
          15 * (9 / 4 * C₁ + 1) * t * (R.β x ^ 2 * (R.β x / R.A)) := by
  have hA := h.A_pos
  have hβ := h.β_pos x hx
  have hr : 0 < t * (R.β x / R.A) := by positivity
  set p := fderiv ℝ F x with hp
  set W : Fin 2 → ℝ² → ℝ := fun j ↦ gV p (p (e j)) 0 0 F (comps V j) with hW
  set m := (9 / 4 * C₁ + 1) * R.β x ^ 2 with hm
  obtain ⟨KF, hKF⟩ := h.lip_F
  obtain ⟨KV, hKV⟩ := h.lip_V
  have hWl : ∃ K, ∀ j, LipschitzWith K (W j) := by
    have h1 : ∀ j, ∃ K, LipschitzWith K (W j) := fun j ↦ by
      have h2 : LipschitzWith (Real.nnabs (-(2 * p (e j))) * KF) fun y ↦ -(2 * p (e j)) * F y :=
        LipschitzWith.of_dist_le_mul fun y z ↦ by
          rw [Real.dist_eq, ← mul_sub, abs_mul, NNReal.coe_mul, Real.coe_nnabs, mul_assoc]
          exact mul_le_mul_of_nonneg_left (hKF.dist_le_mul y z) (abs_nonneg _)
      exact ⟨_, ((lip_comps hKV j).add h2).add
        ((p (e j) • p - 0).lipschitzWith.add (LipschitzWith.const (-0)))⟩
    choose K hK using h1
    exact ⟨max (K 0) (K 1), fun j ↦ by
      fin_cases j
      exacts [(hK 0).weaken (le_max_left _ _), (hK 1).weaken (le_max_right _ _)]⟩
  obtain ⟨K, hK⟩ := hWl
  have hform := h.form (x := x) (E := 0) (s := 0) (by simp)
  have hae : ∀ d : ℝ², ∀ᵐ y, y ∈ closedBall x (2 * t * (R.β x / R.A)) →
      |fderiv ℝ (W 0) y d * d 0 + fderiv ℝ (W 1) y d * d 1| ≤ m * (d 0 ^ 2 + d 1 ^ 2) := by
    intro d
    filter_upwards [hform, h.defect] with y h1 h2 hy
    have hyΩ := h.ball_subset hx (by linarith) hy
    have h3 := h1 hyΩ d
    change fderiv ℝ (W 0) y d * d 0 + fderiv ℝ (W 1) y d * d 1 = _ at h3
    rw [h3, ← normSq]
    obtain ⟨h4, h5⟩ := h2 hyΩ d
    have h6 := abs_le.1 (h.near hy)
    have h7 := h.fderiv_near hx (by linarith) hy
    have h8 : |(fderiv ℝ F y - fderiv ℝ F x) d| ≤ R.β x * ‖d‖ :=
      (ContinuousLinearMap.le_opNorm _ d).trans
        (mul_le_mul_of_nonneg_right (h7.trans (by nlinarith)) (norm_nonneg d))
    have h9 := sq_le_sq' (abs_le.1 h8).1 (abs_le.1 h8).2
    have hβy := h.β_pos y hyΩ
    have h10 : R.β y ^ 2 ≤ 9 / 4 * R.β x ^ 2 := by
      have : R.β y ≤ 3 / 2 * R.β x := by nlinarith
      nlinarith
    rw [abs_of_nonneg (add_nonneg (le_trans (by positivity) h4) (sq_nonneg _))]
    calc _ ≤ C₁ * (9 / 4 * R.β x ^ 2) * ‖d‖ ^ 2 + (R.β x * ‖d‖) ^ 2 :=
          add_le_add (h5.trans (by gcongr)) h9
      _ = _ := by rw [hm]; ring_nf
  obtain ⟨w, b, hb⟩ := exists_rigid_of_chord (V := fun y ↦ !₂[W 0 y, W 1 y]) (c := x) (m := m)
    (R := t * (R.β x / R.A)) (by positivity) hr fun q hq q' hq' ↦ by
      simpa using chord_of_ae hK (r := 2 * t * (R.β x / R.A)) (by linarith) hae hq hq'
  refine ⟨![-(w • EuclideanSpace.proj 1), w • EuclideanSpace.proj 0],
    ![b 0 + w * x 1, b 1 - w * x 0], fun d ↦ by simp; ring, fun j y hy ↦ ?_⟩
  obtain ⟨h1, h2⟩ := hb y hy
  have hpos : 0 ≤ m * (t * (R.β x / R.A)) := by positivity
  have hrhs : 15 * (9 / 4 * C₁ + 1) * t * (R.β x ^ 2 * (R.β x / R.A)) =
      15 * m * (t * (R.β x / R.A)) := by rw [hm]; ring
  rw [hrhs]
  fin_cases j
  · refine le_trans (le_of_eq ?_) (h1.trans (by linarith))
    simp [W, gV]
    ring_nf
  · refine le_trans (le_of_eq ?_) h2
    simp [W, gV]
    ring_nf

end

end Confinement
