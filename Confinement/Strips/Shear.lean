/-
Copyright (c) 2026 Sergio Conti, Francesco Maggi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sergio Conti, Francesco Maggi
-/
import Confinement.Iteration.Basic
import Confinement.Iteration.Glue
import Confinement.Strips.Change
import Confinement.Strips.Twice

/-!
# Lemma 6.3

[CM], Lemma 6.3, for an arbitrary pair `(F, V)` with a defect between two multiples of `β² Id` in an
open set `Ω`, which is exact in `U ∖ Ω` and has a scalar with second derivatives bounded by `A` in
`U`. We apply Lemma 5.3 in `Ω`, change the coordinates, and apply Lemma 5.3 again. After the first
step the defect, extended by zero, is Lipschitz, so the vector has bounded second derivatives in `U`
(`Adm.twice`), and this is needed for the second derivatives in the new coordinates.
-/

open Set MeasureTheory Filter Topology Metric
open scoped NNReal ENNReal ContDiff

namespace Confinement

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)

lemma defect_form {F : ℝ² → ℝ} {V : ℝ² → ℝ²} {q : ℝ²} (hV : DifferentiableAt ℝ V q) (d : ℝ²) :
    qs F (comps V) q d = (defect F V q 0 0 * d 0 + defect F V q 0 1 * d 1) * d 0 +
    (defect F V q 1 0 * d 0 + defect F V q 1 1 * d 1) * d 1 := by
  rw [qs, fderiv_comps hV, fderiv_comps hV, clm_expand (fderiv ℝ F q) d]
  have h : ∀ j, fderiv ℝ V q d j = fderiv ℝ V q (e 0) j * d 0 + fderiv ℝ V q (e 1) j * d 1 :=
    fun j ↦ by
    rw [← fderiv_comps hV, ← fderiv_comps hV, ← fderiv_comps hV,
      clm_expand (fderiv ℝ (comps V j) q) d]
    ring
  rw [h, h]
  simp only [defect]
  ring

lemma form_le {M : Fin 2 → Fin 2 → ℝ} {m : ℝ} (h : ∀ i j, |M i j| ≤ m) (d : ℝ²) :
    |(M 0 0 * d 0 + M 0 1 * d 1) * d 0 + (M 1 0 * d 0 + M 1 1 * d 1) * d 1| ≤ 2 * m * ‖d‖ ^ 2 := by
  have hm : 0 ≤ m := (abs_nonneg _).trans (h 0 0)
  have key : ∀ i j, |M i j * (d i * d j)| ≤ m * (|d i| * |d j|) := fun i j ↦ by
    rw [abs_mul, abs_mul]
    have := h i j
    gcongr
  have e : (M 0 0 * d 0 + M 0 1 * d 1) * d 0 + (M 1 0 * d 0 + M 1 1 * d 1) * d 1 =
      M 0 0 * (d 0 * d 0) + M 0 1 * (d 0 * d 1) + (M 1 0 * (d 1 * d 0) + M 1 1 * (d 1 * d 1)) := by
    ring
  rw [e]
  refine (abs_add_le _ _).trans ((add_le_add (abs_add_le _ _) (abs_add_le _ _)).trans ?_)
  have h1 := add_le_add (add_le_add (key 0 0) (key 0 1)) (add_le_add (key 1 0) (key 1 1))
  refine h1.trans ?_
  rw [normSq, ← sq_abs (d 0), ← sq_abs (d 1)]
  nlinarith [mul_nonneg hm (sq_nonneg (|d 0| - |d 1|))]

namespace Adm

variable {D : ℝ} {F : ℝ² → ℝ} {V : ℝ² → ℝ²} {R : Region}

lemma diff {δ : ℝ} (H : Admissible δ D F V R) {q : ℝ²} (hq : q ∈ R.Ω) :
    DifferentiableAt ℝ F q ∧ DifferentiableAt ℝ V q ∧ ∀ j, DifferentiableAt ℝ (comps V j) q := by
  have h1 := (H.smooth_F.contDiffAt (H.isOpen.mem_nhds hq)).differentiableAt (by simp)
  have h2 := (H.smooth_V.contDiffAt (H.isOpen.mem_nhds hq)).differentiableAt (by simp)
  exact ⟨h1, h2, fun j ↦
    ((EuclideanSpace.proj j : ℝ² →L[ℝ] ℝ).hasFDerivAt.comp q h2.hasFDerivAt).differentiableAt⟩

/-- The defect is between two multiples of the identity. -/
lemma two (H : Admissible (1 / 4) D F V R) {q : ℝ²} (hq : q ∈ R.Ω) (d : ℝ²) :
    1 / 2 * R.β q ^ 2 * ‖d‖ ^ 2 ≤ qs F (comps V) q d ∧
    qs F (comps V) q d ≤ 3 / 2 * R.β q ^ 2 * ‖d‖ ^ 2 := by
  have h1 := form_le (fun i j ↦ (abs_le_frob _ i j).trans (H.defect_le q hq)) d
  have h2 := defect_form (F := F) (diff H hq).2.1 d
  have e1 : (if (0 : Fin 2) = 1 then R.β q ^ 2 else 0) = 0 := ite_eq_right (by decide)
  have e2 : (if (1 : Fin 2) = 0 then R.β q ^ 2 else 0) = 0 := ite_eq_right (by decide)
  simp only [ite_true, e1, e2] at h1
  have h3 := abs_le.1 h1
  rw [normSq] at h3 ⊢
  constructor <;> nlinarith [h3.1, h3.2]

open Classical in
/-- The defect, extended by zero. -/
noncomputable def ext (F : ℝ² → ℝ) (V : ℝ² → ℝ²) (R : Region) (i j : Fin 2) (q : ℝ²) : ℝ :=
  if q ∈ R.Ω then defect F V q i j else 0

/-- **The extension of the defect is Lipschitz.** -/
lemma ext_lip (H : Admissible (1 / 4) D F V R) (hD : 0 ≤ D) {B : ℝ}
    (hB0 : 0 ≤ B) (hB : ∀ q, R.β q ≤ B) (i j : Fin 2) (x y : ℝ²) :
    |ext F V R i j x - ext F V R i j y| ≤ (2 + D) * B * R.A * ‖x - y‖ := by
  have hA := H.A_pos
  have hβ : ∀ q, 0 ≤ R.β q := fun q ↦ by
    by_cases hq : q ∈ R.Ω
    exacts [(H.β_pos q hq).le, (H.β_zero q hq).ge]
  have h : LipschitzWith ((2 + D) * B * R.A).toNNReal (ext F V R i j) := by
    refine lip_ext (Ω := R.Ω) (l := fun q ↦ R.β q / R.A) (fun x y ↦ ?_) (fun q hq ↦ ?_)
        (by positivity) (fun q hq ↦ ?_) (fun q hq ↦ ?_) fun x y hxy ↦ ?_
    · rw [← sub_div, abs_div, abs_of_pos hA, div_le_iff₀ hA, mul_comm]
      exact H.β_lip x y
    · simp only [H.β_zero q hq, zero_div]
    · rw [ext, ite_eq_right hq]
    · rw [ext, ite_eq_left hq, Real.norm_eq_abs]
      have h1 := (abs_le_frob _ i j).trans (H.defect_le q hq)
      have h2 : |defect F V q i j| ≤ 2 * R.β q ^ 2 := by
        have h3 := abs_le.1 h1
        have h4 := sq_nonneg (R.β q)
        rw [abs_le]
        split_ifs at h3 <;> constructor <;> linarith [h3.1, h3.2]
      have h5 : (2 + D) * B * R.A * (R.β q / R.A) = (2 + D) * (B * R.β q) := by field_simp
      rw [h5]
      calc _ ≤ 2 * (R.β q * R.β q) := by rw [← sq]; exact h2
        _ ≤ (2 + D) * (B * R.β q) := by
          have := hB q
          have := hβ q
          gcongr
          linarith
    · have hx := hxy (left_mem_segment ℝ x y)
      have hy := hxy (right_mem_segment ℝ x y)
      rw [ext, ext, ite_eq_left hx, ite_eq_left hy, Real.norm_eq_abs]
      have hd : ∀ z ∈ R.Ω, DifferentiableAt ℝ (fun z ↦ defect F V z i j) z := fun z hz ↦ by
        have hn := H.isOpen.mem_nhds hz
        have s1 : ContDiffAt ℝ 1 (fderiv ℝ F) z := (H.smooth_F.contDiffAt hn).fderiv_right (by simp)
        have s2 : ContDiffAt ℝ 1 (fderiv ℝ V) z := (H.smooth_V.contDiffAt hn).fderiv_right (by simp)
        have d1 := s1.differentiableAt one_ne_zero
        have d2 := s2.differentiableAt one_ne_zero
        have p : ∀ i j : Fin 2, DifferentiableAt ℝ (fun z ↦ fderiv ℝ V z (e i) j) z := fun i j ↦ by
          have h3 : DifferentiableAt ℝ (fun z ↦ fderiv ℝ V z (e i)) z :=
            d2.clm_apply (differentiableAt_const _)
          exact ((EuclideanSpace.proj j : ℝ² →L[ℝ] ℝ).hasFDerivAt.comp
            z h3.hasFDerivAt).differentiableAt
        have q' : ∀ i : Fin 2, DifferentiableAt ℝ (fun z ↦ fderiv ℝ F z (e i)) z :=
          fun i ↦ d1.clm_apply (differentiableAt_const _)
        have h4 :
            DifferentiableAt ℝ (fun z ↦ (fderiv ℝ V z (e i) j + fderiv ℝ V z (e j) i) / 2) z := by
          simpa only [div_eq_mul_inv] using ((p i j).fun_add (p j i)).mul_const (2 : ℝ)⁻¹
        exact h4.sub ((q' i).mul (q' j))
      refine seg_le hd (fun z hz ↦ (H.fderiv_defect_le z hz i j).trans ?_) hxy
      exact mul_le_mul_of_nonneg_right (mul_le_mul (by linarith) (hB z) (hβ z) (by linarith)) hA.le
  have := h.dist_le_mul x y
  rwa [Real.coe_toNNReal _ (by positivity), Real.dist_eq, dist_eq_norm] at this

/-- **The vector has bounded second derivatives** in `U`. -/
theorem twice (H : Admissible (1 / 4) D F V R) (hD : 0 ≤ D) {B : ℝ}
    (hB0 : 0 ≤ B) (hB : ∀ q, R.β q ≤ B) {K : ℝ≥0} (hF : LipschitzWith K F)
    (hV : ∀ j, LipschitzWith K (comps V j)) {U : Set ℝ²} (hU : IsOpen U) {A : ℝ} (hA : 0 ≤ A)
    (hFU : ∀ q ∈ U, (∀ᶠ z in 𝓝 q, DifferentiableAt ℝ F z) ∧ Lp A (fderiv ℝ F) q)
    (hex : ∀ᵐ q, q ∈ U → q ∉ R.Ω → ∀ d, qs F (comps V) q d = 0) {q : ℝ²} (hq : q ∈ U) (j : Fin 2) :
    (∀ᶠ z in 𝓝 q, DifferentiableAt ℝ (comps V j) z) ∧
    Lp (12000 * (2 * ((2 + D) * B * R.A) + 2 * K * A)) (fderiv ℝ (comps V j)) q := by
  have hAR := H.A_pos
  obtain ⟨ρ, hρ, hball⟩ := nhds_basis_closedBall.mem_iff.1 (hU.mem_nhds hq)
  obtain ⟨S, hS⟩ : ∃ S, S = ext F V R := ⟨_, rfl⟩
  have hSl := ext_lip H hD hB0 hB
  rw [← hS] at hSl
  have hFl : ∀ y ∈ closedBall q ρ, ∀ z
      ∈ closedBall q ρ, ‖fderiv ℝ F y - fderiv ℝ F z‖ ≤ A * ‖y - z‖ := fun y hy z hz ↦
      lp_segment fun p hp ↦ (hFU p (hball ((convex_closedBall q ρ).segment_subset hz hy hp))).2
  have hFn : ∀ y, ‖fderiv ℝ F y‖ ≤ K := fun y ↦ norm_fderiv_le_of_lipschitz ℝ hF
  refine lp_of_sym hV (by positivity) hρ (N :=
    fun y d ↦ ((S 0 0 y * d 0 + S 0 1 y * d 1) * d 0 + (S 1 0 y * d 0 + S 1 1 y * d 1) * d 1) +
      fderiv ℝ F y d ^ 2) (fun z _ ↦ ?_) (fun y hy z hz d ↦ ?_) ?_ j
  · refine ⟨![S 0 0 z • co 0 + S 0 1 z • co 1 + fderiv ℝ F z (e 0) • fderiv ℝ F z,
      S 1 0 z • co 0 + S 1 1 z • co 1 + fderiv ℝ F z (e 1) • fderiv ℝ F z], fun d ↦ ?_⟩
    change _ = (S 0 0 z * d 0 + S 0 1 z * d 1 + fderiv ℝ F z (e 0) * fderiv ℝ F z d) * d 0 +
      (S 1 0 z * d 0 + S 1 1 z * d 1 + fderiv ℝ F z (e 1) * fderiv ℝ F z d) * d 1
    have := clm_expand (fderiv ℝ F z) d
    linear_combination fderiv ℝ F z d * this
  · have h1 := form_le (M := fun i j ↦ S i j y - S i j z) (fun i j ↦ hSl i j y z) d
    have h2 := (fderiv ℝ F y - fderiv ℝ F z).le_of_opNorm_le (hFl y hy z hz) d
    have h3 := (fderiv ℝ F y).le_of_opNorm_le (hFn y) d
    have h4 := (fderiv ℝ F z).le_of_opNorm_le (hFn z) d
    rw [Real.norm_eq_abs] at h2 h3 h4
    rw [sub_apply] at h2
    have h5 : |fderiv ℝ F y d ^ 2 - fderiv ℝ F z d ^ 2| ≤ A * ‖y - z‖ * ‖d‖ * (2 * K * ‖d‖) := by
      rw [show fderiv ℝ F y d ^ 2 - fderiv ℝ F z d ^ 2 =
        (fderiv ℝ F y d - fderiv ℝ F z d) * (fderiv ℝ F y d + fderiv ℝ F z d) by ring, abs_mul]
      exact mul_le_mul h2 ((abs_add_le _ _).trans (by linarith)) (abs_nonneg _) (by positivity)
    have h6 := (abs_add_le _ _).trans (add_le_add h1 h5)
    refine le_trans (le_of_eq (congrArg abs ?_)) (h6.trans (le_of_eq ?_))
    · ring
    · ring
  · filter_upwards [hex] with y h1 hy d
    have hyU := hball hy
    by_cases hyΩ : y ∈ R.Ω
    · have h2 := defect_form (F := F) (diff H hyΩ).2.1 d
      have e : ∀ i j, S i j y = defect F V y i j := fun i j ↦ by rw [hS, ext, ite_eq_left hyΩ]
      rw [qs] at h2
      simp only [e]
      linarith
    · have h2 := h1 hyU hyΩ d
      have e : ∀ i j, S i j y = 0 := fun i j ↦ by rw [hS, ext, ite_eq_right hyΩ]
      rw [qs] at h2
      simp only [e]
      linarith

/-- Pairs which agree outside of `Ω` are exact at the same points. -/
lemma exact_congr {F' : ℝ² → ℝ} {V' : ℝ² → ℝ²} {Ω U : Set ℝ²} (hΩ : IsOpen Ω)
    {K K' : ℝ≥0} (hF : LipschitzWith K F) (hV : LipschitzWith K V)
    (hF' : LipschitzWith K' F') (hV' : LipschitzWith K' V') (h : ∀ q ∉ Ω, F' q = F q ∧ V' q = V q)
    (hex : ∀ᵐ q, q ∈ U → q ∉ Ω → ∀ d, qs F (comps V) q d = 0) :
    ∀ᵐ q, q ∈ U → q ∉ Ω → ∀ d, qs F' (comps V') q d = 0 := by
  have hm := hΩ.measurableSet.compl
  have h1 := ae_fderiv_eq_zero (hF'.sub hF) hm fun x hx ↦ by simp [(h x hx).1]
  have h2 := ae_all_iff.2 fun j ↦ ae_fderiv_eq_zero ((lip_comps hV' j).sub (lip_comps hV j))
      hm fun x hx ↦ by simp [comps, (h x hx).2]
  filter_upwards [hex, h1, h2, hF.ae_differentiableAt, hF'.ae_differentiableAt,
    ae_all_iff.2 fun j ↦ (lip_comps hV j).ae_differentiableAt,
    ae_all_iff.2 fun j ↦ (lip_comps hV' j).ae_differentiableAt] with q a1 a2 a3 b1 b2 b3 b4 hU hq d
  have e1 := a2 hq
  have e2 := fun j ↦ a3 j hq
  rw [fderiv_fun_sub b2 b1, sub_eq_zero] at e1
  have e3 : ∀ j, fderiv ℝ (comps V' j) q = fderiv ℝ (comps V j) q := fun j ↦ by
    have := e2 j
    rwa [fderiv_fun_sub (b4 j) (b3 j), sub_eq_zero] at this
  rw [qs, e1, e3, e3]
  exact a1 hU hq d

end Adm

/-- **The conclusion of Lemma 6.3.** The map `Φ` is (6.10) for the pair `(F₁, V₁)`, which is equal
to `(F, V)` outside of `Ω`. -/
structure Sheared (δ C Cδ a c : ℝ) (F : ℝ² → ℝ) (V : ℝ² → ℝ²)
    (R : Region) (U : Set ℝ²) (F₁ : ℝ² → ℝ) (V₁ : ℝ² → ℝ²) (Φ : ℝ² ≃ₜ ℝ²)
    (g : ℝ² → ℝ) (v : ℝ² → ℝ²) (R' : Region) : Prop where
  off : ∀ Q ∉ R.Ω, F₁ Q = F Q ∧ V₁ Q = V Q
  map : ∀ Q, Φ Q = Chg.map a c F₁ V₁ Q
  bilip : ∀ P Q, 1 / 2 * ‖P - Q‖ ≤ ‖Φ P - Φ Q‖ ∧ ‖Φ P - Φ Q‖ ≤ 2 * ‖P - Q‖
  /-- outside of the teeth the pair is given by the inverse of (6.6) -/
  pair : ∀ Q ∉ R.Ω, g (Φ Q) = Chg.sc c F V Q ∧ v (Φ Q) = Chg.ve a V Q
  adm : Admissible δ Cδ g v R'
  region : R'.Ω = Φ '' R.Ω
  A_le : R'.A ≤ Cδ * R.A
  β_le : ∀ Q, R'.β (Φ Q) ≤ C * R.β Q
  lip_g : LipschitzWith C.toNNReal g
  lip_v : LipschitzWith C.toNNReal v
  hess : ∀ Q ∈ U, (∀ᶠ x in 𝓝 (Φ Q), DifferentiableAt ℝ g x) ∧ Lp (Cδ * R.A) (fderiv ℝ g) (Φ Q)
  exact : ∀ᵐ x, x ∈ Φ '' U → x ∉ Φ '' R.Ω → ∀ d, qs g (comps v) x d = 0
  volume_le : volume R'.Ω ≤ 4 * volume R.Ω

/-- **[CM], Lemma 6.3.** The constants `C` and `η` do not depend on `δ`. -/
theorem shear {c₁ C₁ : ℝ} (hc : 0 < c₁) (hC₁ : 0 ≤ C₁) (K : ℝ≥0) : ∃ C η : ℝ, 0 < C ∧ 0 < η ∧
    ∀ δ : ℝ, 0 < δ → ∃ Cδ : ℝ, 0 < Cδ ∧ ∀ (F : ℝ² → ℝ) (V : ℝ² → ℝ²) (R : Region) (U : Set ℝ²)
    (a c : ℝ), TwoSided c₁ C₁ F V R → LipschitzWith K F → LipschitzWith K V → (∀ q, R.β q ≤ 1) →
    IsOpen U → R.Ω ⊆ U → (∀ q ∈ U, (∀ᶠ z in 𝓝 q, DifferentiableAt ℝ F z) ∧ Lp R.A (fderiv ℝ F) q) →
    (∀ᵐ q, q ∈ U → q ∉ R.Ω → ∀ d, qs F (comps V) q d = 0) → |a| + |c| ≤ η →
    ∃ F₁ V₁ Φ g v R', Sheared δ C Cδ a c F V R U F₁ V₁ Φ g v R' := by
  obtain ⟨C₀, hC₀, iso₁⟩ := isotropy hc hC₁
  obtain ⟨D₁, hD₁, H₁⟩ := iso₁ (1 / 4) (by norm_num)
  obtain ⟨C₂, hC₂, iso₂⟩ := isotropy (c₁ := 1 / 8) (C₁ := 6) (by norm_num) (by norm_num)
  have hK : (0 : ℝ) ≤ K := K.2
  obtain ⟨Kr, hKr⟩ : ∃ Kr : ℝ, Kr = K + C₀ * (2 * K + 2) := ⟨_, rfl⟩
  have hKr0 : 0 ≤ Kr := by rw [hKr]; positivity
  obtain ⟨E₁, hE₁⟩ : ∃ E : ℝ, E = 12000 * (2 * ((2 + D₁) * C₀ * D₁) + 2 * Kr * (1 + D₁)) := ⟨_, rfl⟩
  have hE₁0 : 0 ≤ E₁ := by rw [hE₁]; positivity
  obtain ⟨E₂, hE₂⟩ : ∃ E : ℝ, E = 4 * (1 + 4 * Kr) * ((1 + D₁) + E₁) + 2 * D₁ := ⟨_, rfl⟩
  have hE₂1 : 1 ≤ E₂ := by
    have : 0 ≤ 4 * (1 + 4 * Kr) * ((1 + D₁) + E₁) := by positivity
    rw [hE₂]
    linarith
  obtain ⟨C, hCdef⟩ : ∃ C : ℝ,
      C = C₂ * C₀ + (4 * Kr + C₂ * C₀) + (6 * Kr + C₂ * (6 * Kr + C₀ * (4 * Kr + C₀))) := ⟨_, rfl⟩
  have hC00 : 0 < C₂ * C₀ := by positivity
  have q1 : 0 ≤ 4 * Kr + C₂ * C₀ := by positivity
  have q2 : 0 ≤ 6 * Kr + C₂ * (6 * Kr + C₀ * (4 * Kr + C₀)) := by positivity
  refine ⟨C, 1 / (4 * (1 + 2 * Kr)), by linarith, by positivity, fun δ hδ ↦ ?_⟩
  obtain ⟨D₂, hD₂, H₂⟩ := iso₂ δ hδ
  refine ⟨2 * D₂ * E₂, by positivity, fun F V R U a c h hF hV hβ hU hΩU hFU hex hac ↦ ?_⟩
  -- the first step
  obtain ⟨F₁, V₁, R₁, adm₁, r1, r2, r3, r4, -, r6, r7, r8⟩ := H₁ F V R h
  have hA := h.A_pos
  have hβ0 : ∀ q, 0 ≤ R.β q := fun q ↦ by
    by_cases hq : q ∈ R.Ω
    exacts [(h.β_pos q hq).le, (h.β_zero q hq).ge]
  have hβ₁ : ∀ q, R₁.β q ≤ C₀ := fun q ↦ (r3 q).1.trans (by have := hβ q; nlinarith)
  have hβ₁0 : ∀ q, 0 ≤ R₁.β q := fun q ↦ by
    by_cases hq : q ∈ R₁.Ω
    exacts [(adm₁.β_pos q hq).le, (adm₁.β_zero q hq).ge]
  have dF : ∀ P Q, |F₁ P - F₁ Q| ≤ Kr * ‖P - Q‖ := fun P Q ↦ by
    have h1 : LipschitzWith C₀.toNNReal fun x ↦ F₁ x - F x := by
      refine lipschitzWith_of_nnNorm_fderiv_le (𝕜 := ℝ) (fun x ↦ (r6 x).1) fun x ↦ ?_
      rw [← NNReal.coe_le_coe, coe_nnNorm, Real.coe_toNNReal _ (by linarith)]
      refine (r6 x).2.trans ?_
      have := hβ x
      nlinarith
    have h2 := h1.dist_le_mul P Q
    have h3 := hF.dist_le_mul P Q
    rw [Real.coe_toNNReal _ (by linarith)] at h2
    rw [Real.dist_eq, dist_eq_norm] at h2 h3
    have e1 : F₁ P - F₁ Q = (F₁ P - F P - (F₁ Q - F Q)) + (F P - F Q) := by ring
    rw [e1]
    refine (abs_add_le _ _).trans ((add_le_add h2 h3).trans ?_)
    rw [← add_mul]
    refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
    rw [hKr]
    nlinarith [mul_nonneg (by linarith : 0 ≤ C₀) hK]
  have dV : ∀ P Q, ‖V₁ P - V₁ Q‖ ≤ Kr * ‖P - Q‖ := fun P Q ↦ by
    have h1 := (r8 K K 1 hV (fun q _ ↦ norm_fderiv_le_of_lipschitz ℝ hF) hβ).dist_le_mul P Q
    have h3 := hV.dist_le_mul P Q
    rw [Real.coe_toNNReal _ (by positivity)] at h1
    rw [dist_eq_norm, dist_eq_norm] at h1 h3
    have e1 : V₁ P - V₁ Q = (V₁ P - V P - (V₁ Q - V Q)) + (V P - V Q) := by abel
    rw [e1]
    refine (norm_add_le _ _).trans ((add_le_add h1 h3).trans ?_)
    rw [← add_mul]
    refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
    rw [hKr]
    linarith
  have lF₁ : LipschitzWith Kr.toNNReal F₁ := LipschitzWith.of_dist_le_mul fun P Q ↦ by
    rw [Real.coe_toNNReal _ hKr0]
    exact dF P Q
  have lV₁ : LipschitzWith Kr.toNNReal V₁ := LipschitzWith.of_dist_le_mul fun P Q ↦ by
    rw [Real.coe_toNNReal _ hKr0, dist_eq_norm, dist_eq_norm]
    exact dV P Q
  have hFU₁ : ∀ q ∈ U,
      (∀ᶠ z in 𝓝 q, DifferentiableAt ℝ F₁ z) ∧ Lp ((1 + D₁) * R.A) (fderiv ℝ F₁) q := fun q hq ↦ by
    obtain ⟨u1, u2⟩ := hFU q hq
    have e1 : F₁ = fun x ↦ F x + (F₁ x - F x) := funext fun x ↦ by ring
    have u3 : Lp (D₁ * R.A) (fderiv ℝ fun x ↦ F₁ x - F x) q := .of_forall fun z ↦ by
      have := r7.dist_le_mul z q
      rwa [Real.coe_toNNReal _ (by positivity), dist_eq_norm, dist_eq_norm] at this
    refine ⟨?_, ((u2.add u3).mono (le_of_eq (by ring))).congr ?_⟩
    · filter_upwards [u1] with z hz
      rw [e1]
      exact hz.add (r6 z).1
    · filter_upwards [u1] with z hz
      conv_lhs => rw [e1]
      exact fderiv_fun_add hz (r6 z).1
  have hex₁ := Adm.exact_congr (U := U) h.isOpen hF hV lF₁ lV₁ r4 hex
  have tw := fun q (hq : q ∈ U) j ↦ Adm.twice adm₁ (by linarith) (by linarith) hβ₁ lF₁ (fun j ↦
      lip_comps lV₁ j) hU (A := (1 + D₁) * R.A) (by positivity) hFU₁ (by rw [r1]; exact hex₁) hq j
  have tw' : ∀ q ∈ U, ∀ j, (∀ᶠ z in 𝓝 q, DifferentiableAt ℝ (comps V₁ j) z) ∧
      Lp (E₁ * R.A) (fderiv ℝ (comps V₁ j)) q := fun q hq j ↦ by
    obtain ⟨t1, t2⟩ := tw q hq j
    refine ⟨t1, t2.mono (le_of_eq ?_)⟩
    rw [r2, hE₁, Real.coe_toNNReal _ hKr0]
    ring
  -- the change of coordinates
  have hS : Chg.Sma a c F₁ V₁ Kr := by
    have h1 : 1 / (4 * (1 + 2 * Kr)) ≤ 1 / 4 := one_div_le_one_div_of_le (by norm_num) (by linarith)
    have h2 := abs_nonneg a
    have h3 := abs_nonneg c
    refine ⟨hKr0, dF, dV, by linarith, by linarith, ?_⟩
    calc |a| + |c| * (2 * Kr) ≤ (|a| + |c|) * (1 + 2 * Kr) := by nlinarith [mul_nonneg h2 hKr0]
      _ ≤ 1 / (4 * (1 + 2 * Kr)) * (1 + 2 * Kr) := by gcongr
      _ = 1 / 4 := by field_simp
      _ ≤ _ := by norm_num
  obtain ⟨Φ, hΦ, hb⟩ := hS.exists_homeo
  obtain ⟨g, hg⟩ : ∃ g, g = Chg.g c F₁ V₁ Φ := ⟨_, rfl⟩
  obtain ⟨v, hv⟩ : ∃ v, v = Chg.v a V₁ Φ := ⟨_, rfl⟩
  have dat : ∀ Q ∈ U, DifferentiableAt ℝ F₁ Q ∧ ∀ j, DifferentiableAt ℝ (comps V₁ j) Q := fun Q hQ ↦
    ⟨(hFU₁ Q hQ).1.self_of_nhds, fun j ↦ (tw' Q hQ j).1.self_of_nhds⟩
  have hsymm : ∀ x y, ‖Φ.symm x - Φ.symm y‖ ≤ 2 * ‖x - y‖ := fun x y ↦ by
    have := (hb (Φ.symm x) (Φ.symm y)).1
    rw [Φ.apply_symm_apply, Φ.apply_symm_apply] at this
    linarith
  have lg : LipschitzWith (4 * Kr).toNNReal g := LipschitzWith.of_dist_le_mul fun x y ↦ by
    rw [Real.coe_toNNReal _ (by positivity), dist_eq_norm, dist_eq_norm, hg]
    have e1 : Chg.g c F₁ V₁ Φ x - Chg.g c F₁ V₁ Φ y =
        (F₁ (Φ.symm x) - F₁ (Φ.symm y)) + c / 2 * (V₁ (Φ.symm x) 0 - V₁ (Φ.symm y) 0) := by
      rw [Chg.g, Chg.g, Chg.sc, Chg.sc]
      ring
    rw [e1]
    refine (norm_add_le _ _).trans ?_
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, abs_div, abs_two]
    have b2 := dF (Φ.symm x) (Φ.symm y)
    have b3 := hS.V' (Φ.symm x) (Φ.symm y) 0
    have b4 : |c| / 2 * |V₁ (Φ.symm x) 0 - V₁ (Φ.symm y) 0| ≤ 1 * (Kr * ‖Φ.symm x - Φ.symm y‖) := by
      have := hS.c1
      gcongr
      linarith
    have b5 : Kr * ‖Φ.symm x - Φ.symm y‖ ≤ Kr * (2 * ‖x - y‖) := by
      have := hsymm x y
      gcongr
    linarith
  have lv : LipschitzWith (6 * Kr).toNNReal v := LipschitzWith.of_dist_le_mul fun x y ↦ by
    rw [Real.coe_toNNReal _ (by positivity), dist_eq_norm, dist_eq_norm, hv]
    refine (vec_norm_le _).trans ?_
    change |V₁ (Φ.symm x) 0 - V₁ (Φ.symm y) 0| +
      |(V₁ (Φ.symm x) 1 + a * V₁ (Φ.symm x) 0) - (V₁ (Φ.symm y) 1 + a * V₁ (Φ.symm y) 0)| ≤ _
    have b2 := hS.V' (Φ.symm x) (Φ.symm y) 0
    have b3 := hS.V' (Φ.symm x) (Φ.symm y) 1
    have e1 : (V₁ (Φ.symm x) 1 + a * V₁ (Φ.symm x) 0) - (V₁ (Φ.symm y) 1 + a * V₁ (Φ.symm y) 0) =
        (V₁ (Φ.symm x) 1 - V₁ (Φ.symm y) 1) + a * (V₁ (Φ.symm x) 0 - V₁ (Φ.symm y) 0) := by ring
    rw [e1]
    have b4 :=
      abs_add_le (V₁ (Φ.symm x) 1 - V₁ (Φ.symm y) 1) (a * (V₁ (Φ.symm x) 0 - V₁ (Φ.symm y) 0))
    rw [abs_mul] at b4
    have b6 : |a| * |V₁ (Φ.symm x) 0 - V₁ (Φ.symm y) 0| ≤ 1 * (Kr * ‖Φ.symm x - Φ.symm y‖) := by
      have := hS.a1
      gcongr
    have b5 : Kr * ‖Φ.symm x - Φ.symm y‖ ≤ Kr * (2 * ‖x - y‖) := by
      have := hsymm x y
      gcongr
    linarith
  have hessg : ∀ Q ∈ U,
      (∀ᶠ x in 𝓝 (Φ Q), DifferentiableAt ℝ g x) ∧ Lp (E₂ * R.A) (fderiv ℝ g) (Φ Q) := fun Q hQ ↦ by
    obtain ⟨t1, t2⟩ := Chg.hess hΦ hb hS (A := (1 + D₁) * R.A) (A' := E₁ * R.A) (by positivity)
        (by positivity) (hFU₁ Q hQ).1 (fun j ↦ (tw' Q hQ j).1) (hFU₁ Q hQ).2 (tw' Q hQ 0).2
    rw [hg]
    refine ⟨t1, t2.mono ?_⟩
    rw [hE₂]
    have : 0 ≤ 2 * D₁ * R.A := by positivity
    linarith
  -- every direction is an image
  have surj : ∀ Q ∈ U, ∀ d', ∃ d, Chg.dm a c F₁ V₁ Q d = d' ∧ ‖d‖ ≤ 2 * ‖d'‖ ∧ ‖d'‖ ≤ 2 * ‖d‖ :=
    fun Q hQ d' ↦ by
    have hbd := Chg.dm_bounds hΦ hb (dat Q hQ).1 ((dat Q hQ).2 0)
    have hinj : Function.Injective (Chg.dm a c F₁ V₁ Q : ℝ² →ₗ[ℝ] ℝ²) := by
      rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
      intro d hd0
      have h1 := (hbd d).1
      rw [show Chg.dm a c F₁ V₁ Q d = 0 from hd0, norm_zero] at h1
      exact norm_le_zero_iff.1 (by linarith)
    obtain ⟨d, rfl⟩ := LinearMap.injective_iff_surjective.1 hinj d'
    have h2 := hbd d
    change 1 / 2 * ‖d‖ ≤ ‖(Chg.dm a c F₁ V₁ Q : ℝ² →ₗ[ℝ] ℝ²) d‖ ∧ ‖(Chg.dm a c F₁ V₁ Q :
      ℝ² →ₗ[ℝ] ℝ²) d‖ ≤ _ at h2
    exact ⟨d, rfl, by linarith [h2.1], h2.2⟩
  -- the assumptions of the second step
  have two : TwoSided (1 / 8) 6 g v ⟨Φ '' R.Ω, fun x ↦ R₁.β (Φ.symm x), E₂ * R.A⟩ := by
    refine ⟨Φ.isOpenMap _ h.isOpen, by positivity, ?_, fun x hx ↦ ?_, fun x y ↦ ?_, ⟨_, lg⟩,
      ⟨_, lv⟩, ?_, fun x y hxy ↦ ?_, .of_forall ?_⟩
    · rintro _ ⟨Q, hQ, rfl⟩
      change 0 < R₁.β (Φ.symm (Φ Q))
      rw [Φ.symm_apply_apply]
      exact adm₁.β_pos Q (by rwa [r1])
    · refine adm₁.β_zero _ fun hx' ↦ hx ⟨Φ.symm x, by rwa [r1] at hx', Φ.apply_symm_apply x⟩
    · refine (adm₁.β_lip _ _).trans ?_
      have h1 := hsymm x y
      have h2 : 0 ≤ 4 * (1 + 4 * Kr) * ((1 + D₁) + E₁) := by positivity
      rw [r2]
      calc D₁ * R.A * ‖Φ.symm x - Φ.symm y‖ ≤ D₁ * R.A * (2 * ‖x - y‖) := by gcongr
        _ = 2 * D₁ * (R.A * ‖x - y‖) := by ring
        _ ≤ E₂ * (R.A * ‖x - y‖) := by gcongr; linarith
        _ = _ := by ring
    · rintro _ ⟨Q, hQ, rfl⟩
      exact (hessg Q (hΩU hQ)).1.self_of_nhds
    · refine lp_segment fun z hz ↦ ?_
      rw [segment_symm] at hz
      obtain ⟨Q, hQ, rfl⟩ := hxy hz
      exact (hessg Q (hΩU hQ)).2
    · rintro _ ⟨Q, hQ, rfl⟩ d'
      obtain ⟨d, rfl, d1, d2⟩ := surj Q (hΩU hQ) d'
      have p := (Chg.pull hΦ hb (dat Q (hΩU hQ)).1 (dat Q (hΩU hQ)).2).2.2.2 d
      rw [← hg, ← hv] at p
      rw [p]
      change 1 / 8 * R₁.β (Φ.symm (Φ Q)) ^ 2 * _ ≤ _ ∧ _ ≤ 6 * R₁.β (Φ.symm (Φ Q)) ^ 2 * _
      rw [Φ.symm_apply_apply]
      obtain ⟨t1, t2⟩ := Adm.two adm₁ (by rwa [r1] : Q ∈ R₁.Ω) d
      have n1 : ‖d‖ ^ 2 ≤ (2 * ‖Chg.dm a c F₁ V₁ Q d‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) d1 2
      have n2 : ‖Chg.dm a c F₁ V₁ Q d‖ ^ 2 ≤ (2 * ‖d‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) d2 2
      have n3 := mul_le_mul_of_nonneg_left n1 (sq_nonneg (R₁.β Q))
      have n4 := mul_le_mul_of_nonneg_left n2 (sq_nonneg (R₁.β Q))
      constructor <;> linarith
  -- the second step
  obtain ⟨g', v', R', adm₂, s1, s2, s3, s4, -, s6, s7, s8⟩ := H₂ g v _ two
  have hA₂ : 0 < E₂ * R.A := by positivity
  have hex₂ : ∀ᵐ x, x ∈ Φ '' U → x ∉ Φ '' R.Ω → ∀ d, qs g (comps v) x d = 0 := by
    rw [ae_iff] at hex₁ ⊢
    refine measure_mono_null ?_ (nonpos_iff_eq_zero.1
      ((Chg.volume_image (fun P Q ↦ (hb P Q).2) _).trans_eq (by rw [hex₁, mul_zero])))
    intro x hx
    by_contra hcon
    refine hx ?_
    rintro ⟨Q, hQ, rfl⟩ hQΩ d'
    obtain ⟨d, rfl, -, -⟩ := surj Q hQ d'
    have p := (Chg.pull hΦ hb (dat Q hQ).1 (dat Q hQ).2).2.2.2 d
    rw [← hg, ← hv] at p
    rw [p]
    by_contra hne
    exact hcon ⟨Q, fun hall ↦ hne (hall hQ (fun h ↦ hQΩ ⟨Q, h, rfl⟩) d), rfl⟩
  have lg' : LipschitzWith C.toNNReal g' := by
    refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
    have h1 : LipschitzWith (C₂ * C₀).toNNReal fun x ↦ g' x - g x := by
      refine lipschitzWith_of_nnNorm_fderiv_le (𝕜 := ℝ) (fun x ↦ (s6 x).1) fun x ↦ ?_
      rw [← NNReal.coe_le_coe, coe_nnNorm, Real.coe_toNNReal _ (by linarith)]
      refine (s6 x).2.trans ?_
      have := hβ₁ (Φ.symm x)
      change C₂ * R₁.β (Φ.symm x) ≤ _
      gcongr
    have h2 := h1.dist_le_mul x y
    have h3 := lg.dist_le_mul x y
    rw [Real.coe_toNNReal _ (by positivity)] at h2 h3
    rw [Real.coe_toNNReal _ (by linarith)]
    rw [Real.dist_eq] at h2 h3 ⊢
    have e1 : g' x - g' y = (g' x - g x - (g' y - g y)) + (g x - g y) := by ring
    rw [e1]
    refine (abs_add_le _ _).trans ((add_le_add h2 h3).trans ?_)
    rw [← add_mul]
    exact mul_le_mul_of_nonneg_right (by linarith) dist_nonneg
  have lv' : LipschitzWith C.toNNReal v' := by
    refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
    have h1 := s8 (6 * Kr).toNNReal (4 * Kr) C₀ lv (fun q _ ↦ by
      have := norm_fderiv_le_of_lipschitz ℝ lg (x₀ := q)
      rwa [Real.coe_toNNReal _ (by positivity)] at this) fun q ↦ hβ₁ _
    have h2 := h1.dist_le_mul x y
    have h3 := lv.dist_le_mul x y
    rw [Real.coe_toNNReal (6 * Kr) (by positivity)] at h2 h3
    rw [Real.coe_toNNReal _ (by positivity)] at h2
    rw [Real.coe_toNNReal _ (by linarith)]
    rw [dist_eq_norm] at h2 h3 ⊢
    have e1 : v' x - v' y = (v' x - v x - (v' y - v y)) + (v x - v y) := by abel
    rw [e1]
    refine (norm_add_le _ _).trans ((add_le_add h2 h3).trans ?_)
    rw [← add_mul]
    exact mul_le_mul_of_nonneg_right (by linarith) dist_nonneg
  refine ⟨F₁, V₁, Φ, g', v', R', r4, hΦ, hb, fun Q hQ ↦ ?_, ?_, s1, ?_, fun Q ↦ ?_, lg',
    lv', fun Q hQ ↦ ?_, ?_, ?_⟩
  · have hQ' : Φ Q ∉ Φ '' R.Ω := fun ⟨P, hP, hPQ⟩ ↦ hQ (Φ.injective hPQ ▸ hP)
    obtain ⟨t1, t2⟩ := s4 (Φ Q) hQ'
    obtain ⟨t3, t4⟩ := r4 Q hQ
    rw [t1, t2, hg, hv, Chg.g, Chg.v, Φ.symm_apply_apply, Chg.sc, Chg.ve, t3, t4]
    exact ⟨rfl, rfl⟩
  · refine { adm₂
        with fderiv_defect_le := fun q hq i j ↦ (adm₂.fderiv_defect_le q hq i j).trans ?_ }
    have h1 := (adm₂.β_pos q hq).le
    have h2 := adm₂.A_pos.le
    gcongr
    nlinarith [mul_le_mul_of_nonneg_left hE₂1 (by linarith : 0 ≤ D₂)]
  · rw [s2]
    change D₂ * (E₂ * R.A) ≤ _
    have : 0 ≤ D₂ * E₂ * R.A := by positivity
    linarith
  · refine (s3 (Φ Q)).1.trans ?_
    change C₂ * R₁.β (Φ.symm (Φ Q)) ≤ _
    rw [Φ.symm_apply_apply]
    have := (r3 Q).1
    have h0 := hβ0 Q
    calc C₂ * R₁.β Q ≤ C₂ * (C₀ * R.β Q) := by gcongr
      _ = C₂ * C₀ * R.β Q := by ring
      _ ≤ _ := by gcongr; linarith
  · obtain ⟨t1, t2⟩ := hessg Q hQ
    have e1 : g' = fun x ↦ g x + (g' x - g x) := funext fun x ↦ by ring
    have u3 : Lp (D₂ * (E₂ * R.A)) (fderiv ℝ fun x ↦ g' x - g x) (Φ Q) := .of_forall fun z ↦ by
      have := s7.dist_le_mul z (Φ Q)
      rwa [Real.coe_toNNReal _ (by positivity), dist_eq_norm, dist_eq_norm] at this
    refine ⟨?_, ((t2.add u3).mono ?_).congr ?_⟩
    · filter_upwards [t1] with z hz
      rw [e1]
      exact hz.add (s6 z).1
    · have : 1 * (E₂ * R.A) ≤ D₂ * (E₂ * R.A) := by gcongr
      linarith
    · filter_upwards [t1] with z hz
      conv_lhs => rw [e1]
      exact fderiv_fun_add hz (s6 z).1
  · exact Adm.exact_congr (Φ.isOpenMap _ h.isOpen)
      (lg.weaken (Real.toNNReal_le_toNNReal (by linarith : 4 * Kr ≤ 6 * Kr))) lv lg' lv' s4 hex₂
  · rw [s1]
    exact Chg.volume_image (fun P Q ↦ (hb P Q).2) _

end Confinement
