/-
Copyright (c) 2026 Sergio Conti, Francesco Maggi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sergio Conti, Francesco Maggi
-/
import Confinement.Isotropy.Cover
import Confinement.Isotropy.Gauge
import Confinement.Isotropy.Decompose

/-!
# Corrugations, at one point

[CM], proof of Lemma 5.3: the defect after one corrugation, computed at a point, and the estimates
for the oscillating functions at the variable scale.
-/

open Set Metric Filter Topology
open scoped ContDiff

namespace Confinement

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)

/-- The linear function `d ↦ v · d`. -/
noncomputable def dotL (v : ℝ²) : ℝ² →L[ℝ] ℝ :=
  v 0 • EuclideanSpace.proj 0 + v 1 • EuclideanSpace.proj 1

@[simp] lemma dotL_apply (v d : ℝ²) : dotL v d = dot v d := by simp [dotL, dot]

lemma abs_dot_le (v d : ℝ²) : |dot v d| ≤ ‖v‖ * ‖d‖ := by
  refine abs_le_of_sq_le_sq ?_ (by positivity)
  rw [mul_pow, normSq, normSq, dot]
  nlinarith [sq_nonneg (v 0 * d 1 - v 1 * d 0)]

/-- The oscillating function `(h / Λ) sin (Λ v · y / h)`, with `h = hh i`. -/
noncomputable def osc (Λ : ℝ) (v : ℝ²) (i : Idx) (y : ℝ²) : ℝ :=
  hh i / Λ * Real.sin (Λ / hh i * dotL v y)

lemma hasFDerivAt_osc {Λ : ℝ} (hΛ : 0 < Λ) (v : ℝ²) (i : Idx) (y : ℝ²) :
    HasFDerivAt (osc Λ v i) (Real.cos (Λ / hh i * dotL v y) • dotL v) y := by
  have hi := hh_pos i
  have h := (((dotL v).hasFDerivAt (x := y)).const_mul (Λ / hh i)).sin.const_mul (hh i / Λ)
  refine (h.congr_fderiv ?_ : HasFDerivAt (osc Λ v i) _ y)
  rw [smul_smul, smul_smul]
  congr 1
  field_simp

lemma abs_osc_le {Λ : ℝ} (hΛ : 0 < Λ) (v : ℝ²) (i : Idx) (y : ℝ²) : |osc Λ v i y| ≤ hh i / Λ := by
  have hi := hh_pos i
  rw [osc, abs_mul, abs_of_pos (by positivity)]
  exact mul_le_of_le_one_right (by positivity) (Real.abs_sin_le_one _)

/-- The function with twice the frequency. -/
lemma osc_two {Λ : ℝ} (v : ℝ²) (i : Idx) (y : ℝ²) :
    osc (2 * Λ) v i y = osc Λ v i y * Real.cos (Λ / hh i * dotL v y) := by
  simp only [osc]
  rw [show 2 * Λ / hh i * dotL v y = 2 * (Λ / hh i * dotL v y) by ring, Real.sin_two_mul]
  by_cases h : Λ = 0
  · simp [h]
  · field_simp

/-- The corrugated scalar. The number `√2` is in `a`. -/
noncomputable def cG (G a σ : ℝ² → ℝ) (y : ℝ²) : ℝ := G y + √2 * (a y * σ y)

/-- The corrugated vector field. -/
noncomputable def cZ (G : ℝ² → ℝ) (Z : Fin 2 → ℝ² → ℝ) (v : ℝ²) (a σ σ' : ℝ² → ℝ) (j : Fin 2)
    (y : ℝ²) : ℝ :=
  Z j y + 2 * √2 * (a y * σ y) * fderiv ℝ G y (e j) + v j * (a y ^ 2 * σ' y)

section

variable {G a σ σ' : ℝ² → ℝ} {Z : Fin 2 → ℝ² → ℝ} {v y : ℝ²} {S co : ℝ} {a' : ℝ² →L[ℝ] ℝ}
  {g : Fin 2 → ℝ² →L[ℝ] ℝ}

lemma fderiv_cG (hG : DifferentiableAt ℝ G y) (ha : HasFDerivAt a a' y)
    (hσ : HasFDerivAt σ (co • dotL v) y) (hS : σ y = S) (d : ℝ²) :
    fderiv ℝ (cG G a σ) y d = fderiv ℝ G y d + √2 * (a y * (co * dot v d) + S * a' d) := by
  have h : HasFDerivAt (cG G a σ) _ y := hG.hasFDerivAt.add ((ha.mul hσ).const_mul (√2))
  rw [h.fderiv, hS]
  simp
  ring

lemma fderiv_cZ (hg : ∀ j, HasFDerivAt (fun y ↦ fderiv ℝ G y (e j)) (g j) y)
    (hZ : ∀ j, DifferentiableAt ℝ (Z j) y) (ha : HasFDerivAt a a' y)
    (hσ : HasFDerivAt σ (co • dotL v) y) (hσ' : HasFDerivAt σ' ((2 * co ^ 2 - 1) • dotL v) y)
    (hS : σ y = S) (hS' : σ' y = S * co) (j : Fin 2) (d : ℝ²) :
    fderiv ℝ (cZ G Z v a σ σ' j) y d = fderiv ℝ (Z j) y d +
      2 * √2 * ((a y * (co * dot v d) + S * a' d) * fderiv ℝ G y (e j) + a y * S * g j d) +
      v j * (a y ^ 2 * ((2 * co ^ 2 - 1) * dot v d) + 2 * a y * a' d * (S * co)) := by
  have h : HasFDerivAt (cZ G Z v a σ σ' j) _ y := ((hZ j).hasFDerivAt.add
    (((ha.mul hσ).const_mul (2 * √2)).mul (hg j))).add (((ha.pow 2).mul hσ').const_mul (v j))
  rw [h.fderiv]
  simp only [add_apply, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, dotL_apply, hS, hS',
    Pi.mul_apply]
  push_cast
  ring

/-- **[CM], proof of Lemma 5.3**, the exact formula for the new defect. -/
theorem qs_corrugate (hG : DifferentiableAt ℝ G y)
    (hg : ∀ j, HasFDerivAt (fun y ↦ fderiv ℝ G y (e j)) (g j) y)
    (hZ : ∀ j, DifferentiableAt ℝ (Z j) y) (ha : HasFDerivAt a a' y)
    (hσ : HasFDerivAt σ (co • dotL v) y) (hσ' : HasFDerivAt σ' ((2 * co ^ 2 - 1) • dotL v) y)
    (hS : σ y = S) (hS' : σ' y = S * co) (d : ℝ²) :
    qs (cG G a σ) (cZ G Z v a σ σ') y d = qs G Z y d - (a y * dot v d) ^ 2 +
      S * (2 * √2 * a y * (g 0 d * d 0 + g 1 d * d 1) - 2 * a y * co * dot v d * a' d -
        2 * S * a' d ^ 2) := by
  have hd : fderiv ℝ G y d = d 0 * fderiv ℝ G y (e 0) + d 1 * fderiv ℝ G y (e 1) := by
    conv_lhs => rw [show d = d 0 • (e 0 : ℝ²) + d 1 • e 1 by ext j; fin_cases j <;> simp [e]]
    simp
  have h2 : √2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  simp only [qs]
  rw [fderiv_cG hG ha hσ hS, fderiv_cZ hg hZ ha hσ hσ' hS hS', fderiv_cZ hg hZ ha hσ hσ' hS hS']
  have hdot : dot v d = v 0 * d 0 + v 1 * d 1 := rfl
  linear_combination (-(2 * √2 * (a y * (co * dot v d) + S * a' d))) * hd -
    (a y * (co * dot v d) + S * a' d) ^ 2 * h2 -
    (a y ^ 2 * ((2 * co ^ 2 - 1) * dot v d) + 2 * a y * a' d * (S * co)) * hdot

end

/-! ### Estimates at the variable scale -/

section

variable {I : Type*} {x : I → ℝ²}

/-- The function `y - x`. -/
lemma sym_id {l : I → ℝ} (hl : ∀ i, 0 < l i) : Sym x l l fun i y ↦ y - x i where
  smooth i := by fun_prop
  bound n := by
    refine ⟨1, zero_le_one, fun i ↦ ?_⟩
    have hi := hl i
    have h1 : fderiv ℝ (fun y ↦ y - x i) = fun _ ↦ ContinuousLinearMap.id ℝ ℝ² := by
      ext1 y
      rw [fderiv_sub_const, fderiv_fun_id]
    match n with
    | 0 => simpa using hi.le
    | 1 =>
      rw [norm_iteratedFDeriv_one, h1, one_mul, pow_one, div_self hi.ne']
      exact ContinuousLinearMap.norm_id_le
    | n + 2 =>
      rw [← norm_iteratedFDeriv_fderiv, h1, iteratedFDeriv_const_of_ne (by lia)]
      simp only [Pi.zero_apply, norm_zero]
      positivity

lemma sym_osc (i : I → Idx) {l : I → ℝ} (hl : ∀ j, 0 < l j) (h14 : ∀ j, 14 * hh (i j) ≤ l j)
    (h46 : ∀ j, l j ≤ 46 * hh (i j)) {Λ : ℝ} (hΛ : 0 < Λ) (v : ℝ²) :
    Sym x l l fun j ↦ osc Λ v (i j) := by
  have h1 : Sym x l (fun _ ↦ 1) fun j y ↦ (Λ / hh (i j)) • dotL v (y - x j) := by
    refine ((sym_id hl).clm (dotL v)).const_smul hl
      (K := 46 * Λ) (by positivity) fun j ↦ ?_
    have hj := hh_pos (i j)
    rw [abs_of_pos (by positivity), mul_one, div_mul_eq_mul_div, div_le_iff₀ hj]
    nlinarith [h46 j]
  have hz : ∀ j, (Λ / hh (i j)) • dotL v (x j - x j) ∈ ({0} : Set ℝ) := fun j ↦ by
    rw [sub_self, map_zero, smul_zero]; rfl
  have hs := h1.comp (φ := Real.sin) isOpen_univ Real.contDiff_sin.contDiffOn isCompact_singleton
    (subset_univ _) hl hz
  have hc := h1.comp (φ := Real.cos) isOpen_univ Real.contDiff_cos.contDiffOn isCompact_singleton
    (subset_univ _) hl hz
  have h2 := (hs.const_smul hl (w' := fun _ ↦ 1)
    (c := fun j ↦ Real.cos (Λ / hh (i j) * dotL v (x j))) zero_le_one fun j ↦ by
      simpa using Real.abs_cos_le_one _).add
    (hc.const_smul hl (w' := fun _ ↦ 1)
    (c := fun j ↦ Real.sin (Λ / hh (i j) * dotL v (x j))) zero_le_one fun j ↦ by
      simpa using Real.abs_sin_le_one _)
  have h3 := h2.const_smul hl (w' := l)
    (c := fun j ↦ hh (i j) / Λ) (K := Λ⁻¹) (by positivity) fun j ↦ by
      have hj := hh_pos (i j)
      rw [abs_of_pos (by positivity), mul_one, div_eq_inv_mul]
      gcongr
      linarith [h14 j]
  refine h3.congr fun j ↦ .of_forall fun y ↦ ?_
  have h4 : Λ / hh (i j) * dotL v y =
      Λ / hh (i j) * dotL v (y - x j) + Λ / hh (i j) * dotL v (x j) := by
    rw [map_sub]; ring
  simp only [osc, smul_eq_mul]
  rw [h4, Real.sin_add]
  ring

variable {l : I → ℝ² → ℝ} (hl : ∀ a x y, |l a x - l a y| ≤ ‖x - y‖) (hx : ∀ a, 0 < l a (x a))

include hl hx

/-- The product of a cutoff function and an oscillating function. -/
theorem sym_part_osc (c : Col) {Λ : ℝ} (hΛ : 0 < Λ) (v : ℝ²) :
    Sym x (fun a ↦ l a (x a)) (fun a ↦ l a (x a)) fun a y ↦
      part (l a) c y * glueC (l a) c (osc Λ v) y := by
  have hx1 : ∀ p : {p : I × Idx // Near (l p.1) p.2 (x p.1)}, 0 < l p.1.1 (x p.1.1) :=
    fun p ↦ hx p.1.1
  have h1 := sym_osc (x := fun p : {p : I × Idx // Near (l p.1) p.2 (x p.1)} ↦ x p.1.1)
    (fun p ↦ p.1.2) hx1 (fun p ↦ (p.2.bounds (hl p.1.1)).1)
    (fun p ↦ (p.2.bounds (hl p.1.1)).2) hΛ v
  have h2 := sym_cut (fun p : {p : I × Idx // Near (l p.1) p.2 (x p.1)} ↦ x p.1.1)
    (fun p ↦ p.1.2) hx1 fun p ↦ (p.2.bounds (hl p.1.1)).2
  have h3 := h2.mul hx1 (fun _ ↦ zero_le_one) h1
  simp only [one_mul] at h3
  have h4 := Sym.glueC hl hx (fun a ↦ (hx a).le) c (g := fun _ i y ↦ cut i y * osc Λ v i y)
    (fun a i y h ↦ by rw [cut_zero h, zero_mul]) h3
  have h5 := h4.mul hx (fun a ↦ (hx a).le) (sym_inv hl hx)
  simp only [mul_one] at h5
  refine h5.congr fun a ↦ .of_forall fun y ↦ ?_
  simp only [part, div_eq_mul_inv]
  unfold glueC
  split_ifs
  · ring
  · ring

end

end Confinement
