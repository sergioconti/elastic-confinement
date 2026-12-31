/-
Copyright (c) 2026 Sergio Conti, Francesco Maggi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sergio Conti, Francesco Maggi
-/
import Confinement.Strips.Piece
import Confinement.Strips.FieldFam

/-!
# The pieces of a strip in the original coordinates

[CM], Lemma 6.4. The inverse of (6.6) is applied to a smooth piece of the strip, in the units of the
junction. The parameters are `θ = (φ, z, ẑ, m, γ)`. For `θ = 0` we obtain the reference strip. For
small `θ` the scalar and the vector are smooth functions of `θ` and of the point (`exists_piece`).
So all derivatives are uniformly bounded, and close to those of the reference strip.
-/

open Set Filter MeasureTheory intervalIntegral Topology Metric
open scoped ContDiff

namespace Confinement.Pc

open Six

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)

/-- All parameters. -/
abbrev Th : Type := Pr × (ℝ × ℝ)

variable (a b c : ℝ) (ψ₀ : ℝ → ℝ)

/-- The point, the scalar and the vector, as functions of the parameter of the ruling and of the
second coordinate. -/
noncomputable def pt₀ (θ : Th) (q : ℝ²) : ℝ :=
  T θ.1 q - θ.2.1 * q 1 + θ.2.2 * L a b c ψ₀ θ.1 none q + θ.2.2 ^ 2 / 4 * L a b c ψ₀ θ.1 (some 0) q
noncomputable def pt (θ : Th) (q : ℝ²) : ℝ² := !₂[pt₀ a b c ψ₀ θ q, q 1]
noncomputable def gg (θ : Th) (q : ℝ²) : ℝ :=
  L a b c ψ₀ θ.1 none q + θ.2.2 / 2 * L a b c ψ₀ θ.1 (some 0) q
noncomputable def v₁ (θ : Th) (q : ℝ²) : ℝ :=
  L a b c ψ₀ θ.1 (some 1) q + θ.2.1 * L a b c ψ₀ θ.1 (some 0) q
noncomputable def vv (θ : Th) (q : ℝ²) : ℝ² := !₂[L a b c ψ₀ θ.1 (some 0) q, v₁ a b c ψ₀ θ q]

variable {a b c ψ₀}

lemma smooth_vec {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {f g : E → ℝ}
    (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) : ContDiff ℝ ∞ fun x ↦ (!₂[f x, g x] : ℝ²) := by
  refine contDiff_euclidean.2 fun i ↦ ?_
  fin_cases i
  · exact hf
  · exact hg

section smooth

lemma sm1 : ContDiff ℝ ∞ fun x : Th × ℝ² ↦ x.1.2.1 :=
  contDiff_fst.comp (contDiff_snd.comp contDiff_fst)
lemma sm2 : ContDiff ℝ ∞ fun x : Th × ℝ² ↦ x.1.2.2 :=
  contDiff_snd.comp (contDiff_snd.comp contDiff_fst)
lemma smY : ContDiff ℝ ∞ fun x : Th × ℝ² ↦ x.2 1 := (co 1).contDiff.comp contDiff_snd
lemma smP : ContDiff ℝ ∞ fun x : Th × ℝ² ↦ (x.1.1, x.2) :=
  (contDiff_fst.comp contDiff_fst).prodMk contDiff_snd
lemma smL (H : LB ψ₀) (k : Option (Fin 2)) :
    ContDiff ℝ ∞ fun x : Th × ℝ² ↦ L a b c ψ₀ x.1.1 k x.2 := ContDiff.comp (g :=
    fun x : Pr × ℝ² ↦ L a b c ψ₀ x.1 k x.2) (f := fun x : Th × ℝ² ↦ (x.1.1, x.2)) (smooth_L H k) smP
lemma smT : ContDiff ℝ ∞ fun x : Th × ℝ² ↦ T x.1.1 x.2 := ContDiff.comp (g :=
    fun x : Pr × ℝ² ↦ T x.1 x.2) (f := fun x : Th × ℝ² ↦ (x.1.1, x.2)) smooth_T smP

lemma smooth_pt₀ (H : LB ψ₀) : ContDiff ℝ ∞ fun x : Th × ℝ² ↦ pt₀ a b c ψ₀ x.1 x.2 :=
  ((smT.sub (sm1.mul smY)).add (sm2.mul (smL H none))).add
    (((sm2.pow 2).div_const 4).mul (smL H (some 0)))
lemma smooth_pt (H : LB ψ₀) : ContDiff ℝ ∞ fun x : Th × ℝ² ↦ pt a b c ψ₀ x.1 x.2 :=
  smooth_vec (smooth_pt₀ H) smY
lemma smooth_gg (H : LB ψ₀) : ContDiff ℝ ∞ fun x : Th × ℝ² ↦ gg a b c ψ₀ x.1 x.2 :=
  (smL H none).add ((sm2.div_const 2).mul (smL H (some 0)))
lemma smooth_v₁ (H : LB ψ₀) : ContDiff ℝ ∞ fun x : Th × ℝ² ↦ v₁ a b c ψ₀ x.1 x.2 :=
  (smL H (some 1)).add (sm1.mul (smL H (some 0)))
lemma smooth_vv (H : LB ψ₀) : ContDiff ℝ ∞ fun x : Th × ℝ² ↦ vv a b c ψ₀ x.1 x.2 :=
  smooth_vec (smL H (some 0)) (smooth_v₁ H)

end smooth

lemma ql_nil (s : ℝ) : ql 0 s = 0 := by simp [ql]

lemma T_zero (q : ℝ²) : T 0 q = q 0 := by simp [T, τ, z, ql_nil]

/-- For `θ = 0` the map is the identity. -/
lemma pt_zero (q : ℝ²) : pt a b c ψ₀ 0 q = q := by
  ext i
  fin_cases i
  · simp [pt, pt₀, T_zero]
  · simp [pt]

/-! ### The derivatives in the coordinates on the rulings -/

/-- The derivatives of the three functions in direction `d`, where `x = dT d`. -/
noncomputable def D (a b c : ℝ) (ψ₀ : ℝ → ℝ) (u : Pr) (k : Option (Fin 2)) (q d : ℝ²) : ℝ :=
  I₀ a b c ψ₀ u k (q 0) * dT u q d + I₁ a b c ψ₀ u k (q 0) * d 1

lemma hasFDerivAt_vec {f g : ℝ² → ℝ} {f' g' : ℝ² →L[ℝ] ℝ} {q : ℝ²} (hf : HasFDerivAt f f' q)
    (hg : HasFDerivAt g g' q) : DifferentiableAt ℝ (fun x ↦ (!₂[f x, g x] : ℝ²)) q ∧
    ∀ d, fderiv ℝ (fun x ↦ (!₂[f x, g x] : ℝ²)) q d = !₂[f' d, g' d] := by
  have h : DifferentiableAt ℝ (fun x ↦ (!₂[f x, g x] : ℝ²)) q := by
    refine differentiableAt_euclidean.2 fun i ↦ ?_
    fin_cases i
    · exact hf.differentiableAt
    · exact hg.differentiableAt
  refine ⟨h, fun d ↦ ?_⟩
  have h0 : HasFDerivAt f _ q := (co 0).hasFDerivAt.comp q h.hasFDerivAt
  have h1 : HasFDerivAt g _ q := (co 1).hasFDerivAt.comp q h.hasFDerivAt
  ext i
  fin_cases i
  · exact (congrArg (fun A : ℝ² →L[ℝ] ℝ ↦ A d) (hf.unique h0)).symm
  · exact (congrArg (fun A : ℝ² →L[ℝ] ℝ ↦ A d) (hg.unique h1)).symm

/-- **All derivatives** are determined by the coefficients on the ruling. -/
theorem derivs (H : LB ψ₀) (θ : Th) (q d : ℝ²) :
    fderiv ℝ (pt a b c ψ₀ θ) q d = !₂[dT θ.1 q d - θ.2.1 * d 1 + θ.2.2 * D a b c ψ₀ θ.1 none q d +
    θ.2.2 ^ 2 / 4 * D a b c ψ₀ θ.1 (some 0) q d, d 1] ∧ fderiv ℝ (gg a b c ψ₀ θ) q d =
    D a b c ψ₀ θ.1 none q d + θ.2.2 / 2 * D a b c ψ₀ θ.1 (some 0) q d ∧
    fderiv ℝ (vv a b c ψ₀ θ) q d = !₂[D a b c ψ₀ θ.1 (some 0) q d,
    D a b c ψ₀ θ.1 (some 1) q d + θ.2.1 * D a b c ψ₀ θ.1 (some 0) q d] := by
  have hL := fun k ↦ hasFDerivAt_L (a := a) (b := b) (c := c) H θ.1 k q
  have h1 := hasFDerivAt_co 1 q
  have p : HasFDerivAt (pt₀ a b c ψ₀ θ) _ q :=
    (((hasFDerivAt_T θ.1 q).sub (h1.const_mul θ.2.1)).add ((hL none).const_mul θ.2.2)).add
      ((hL (some 0)).const_mul (θ.2.2 ^ 2 / 4))
  have g : HasFDerivAt (gg a b c ψ₀ θ) _ q := (hL none).add ((hL (some 0)).const_mul (θ.2.2 / 2))
  have w : HasFDerivAt (v₁ a b c ψ₀ θ) _ q := (hL (some 1)).add ((hL (some 0)).const_mul θ.2.1)
  refine ⟨((hasFDerivAt_vec p h1).2 d).trans ?_, ?_,
    ((hasFDerivAt_vec (hL (some 0)) w).2 d).trans ?_⟩
  · simp [D, mul_add]
  · rw [g.fderiv]
    simp [D, mul_add]
  · simp [D, mul_add]

/-- The quadratic form vanishes. -/
theorem form_zero (H : LB ψ₀) (θ : Th) (q d : ℝ²) :
    fderiv ℝ (vv a b c ψ₀ θ) q d 0 * fderiv ℝ (pt a b c ψ₀ θ) q d 0 + fderiv ℝ (vv a b c ψ₀ θ) q d
    1 * fderiv ℝ (pt a b c ψ₀ θ) q d 1 - fderiv ℝ (gg a b c ψ₀ θ) q d ^ 2 = 0 := by
  obtain ⟨h1, h2, h3⟩ := derivs (a := a) (b := b) (c := c) H θ q d
  rw [h1, h2, h3]
  have := exact_coef (a := a) (b := b) (c := c) H θ.1 (dT θ.1 q d) (d 1) (q 0)
  simp only [D, Matrix.cons_val_zero, Matrix.cons_val_one]
  linear_combination this

/-! ### The fields as functions of the point -/

variable (a b c ψ₀) in
/-- **[CM], Lemma 6.4.** The scalar `G` and the vector `V` of the piece in the original coordinates.
-/
abbrev IsPiece (K : Set ℝ²) (ρ r : ℝ) (G : Th × ℝ² → ℝ) (V : Th × ℝ² → ℝ²) : Prop :=
  Field (fun x : Th × ℝ² ↦ pt a b c ψ₀ x.1 x.2) (fun x ↦ gg a b c ψ₀ x.1 x.2)
    (fun x ↦ vv a b c ψ₀ x.1 x.2) K ρ r G V

theorem exists_piece (H : LB ψ₀) {K : Set ℝ²}
    (hK : IsCompact K) : ∃ ρ r G V, IsPiece a b c ψ₀ K ρ r G V :=
  exists_field (smooth_pt H) (smooth_gg H) (smooth_vv H) pt_zero (form_zero H) hK

end Confinement.Pc
