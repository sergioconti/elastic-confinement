/-
Copyright (c) 2026 Sergio Conti, Francesco Maggi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sergio Conti, Francesco Maggi
-/
import Confinement.Strips.Adjust
import Confinement.Strips.Tent

/-!
# Gluing the corrections of the two sides

[CM], Section 6.2, the transport to the cap. The corrections `Adj.g`, `Adj.u` of the two sides of
the crease are glued with a cutoff `cf ε` in `|y| < ε / 4`. This file contains the estimates for the
cutoff and the definition of the transported pair `Th.tG`, `Th.tV`.
-/

open Set MeasureTheory Filter Topology
open scoped NNReal

namespace Confinement

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)

open Bx

/-- The cutoff: `1` for `y ≥ ε / 4` and `0` for `y ≤ - ε / 4`. -/
noncomputable def cf (ε : ℝ) (q : ℝ²) : ℝ := rd₁ (ε / 4) (q 1)
noncomputable def cf' (ε : ℝ) (q : ℝ²) : ℝ := rd₂ (ε / 4) (q 1)

section

variable {ε : ℝ} (hε : 0 < ε)
include hε

lemma cf_mem (q : ℝ²) : |cf ε q| ≤ 1 ∧ |cf' ε q| ≤ 4 / ε := by
  have hr : 0 < ε / 4 := by positivity
  obtain ⟨a1, a2⟩ := rd₁_mem hr (q 1)
  obtain ⟨b1, b2, -⟩ := rd₂_mem hr (q 1)
  refine ⟨by rwa [cf, abs_of_nonneg a1], ?_⟩
  rw [cf', abs_of_nonneg b1]
  exact b2.trans (le_of_eq (by field_simp))

lemma cf_top {q : ℝ²} (h : ε / 4 ≤ q 1) : cf ε q = 1 := (rd_right (by positivity) h).2.1
lemma cf_bot {q : ℝ²} (h : q 1 ≤ -(ε / 4)) : cf ε q = 0 := (rd_left (by positivity) h).2.1

omit hε in lemma hasFDerivAt_cf (q : ℝ²) : HasFDerivAt (cf ε) (cf' ε q • co 1) q :=
  HasDerivAt.comp_hasFDerivAt (f := fun z : ℝ² ↦ z 1) q (rd₁_deriv (ε / 4) (q 1))
    (hasFDerivAt_co 1 q)

lemma cf_lp (q : ℝ²) : Lp (4 / ε) (cf ε) q ∧ Lp (64 / ε ^ 2) (cf' ε) q := by
  have hr : 0 < ε / 4 := by positivity
  have h1 : ∀ z : ℝ², |z 1 - q 1| ≤ ‖z - q‖ := fun z ↦ PiLp.norm_apply_le (z - q) 1
  constructor
  · refine .of_forall fun z ↦ ?_
    have := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (f := rd₁ (ε / 4))
        (f' := rd₂ (ε / 4)) (C := 4 / ε) (s := univ) (x := q 1) (y := z 1)
        (fun x _ ↦ (rd₁_deriv (ε / 4) x).hasDerivWithinAt) (fun x _ ↦ by
        obtain ⟨b1, b2, -⟩ := rd₂_mem hr x
        rw [Real.norm_eq_abs, abs_of_nonneg b1]
        exact b2.trans (le_of_eq (by field_simp))) convex_univ (mem_univ _) (mem_univ _)
    refine this.trans ?_
    rw [Real.norm_eq_abs]
    have := h1 z
    gcongr
  · refine .of_forall fun z ↦ ?_
    have hp : ∀ x y : ℝ, |pp x - pp y| ≤ |x - y| := fun x y ↦ abs_max_sub_max_le_abs x y 0
    have a1 := hp (z 1 + ε / 4) (q 1 + ε / 4)
    have a2 := hp (z 1 + 0) (q 1 + 0)
    have a3 := hp (z 1 - ε / 4) (q 1 - ε / 4)
    rw [add_sub_add_right_eq_sub] at a1 a2
    rw [sub_sub_sub_cancel_right] at a3
    have a0 := h1 z
    have e : cf' ε z - cf' ε q = ((pp (z 1 + ε / 4) - pp (q 1 + ε / 4)) - 2 *
        (pp (z 1 + 0) - pp (q 1 + 0)) + (pp (z 1 - ε / 4) - pp (q 1 - ε / 4))) / (ε / 4) ^ 2 := by
      rw [cf', cf', rd₂, rd₂]
      ring
    rw [Real.norm_eq_abs, e, abs_div, abs_of_pos (by positivity : 0 < (ε / 4) ^ 2),
      div_le_iff₀ (by positivity)]
    have e2 : 64 / ε ^ 2 * ‖z - q‖ * (ε / 4) ^ 2 = 4 * ‖z - q‖ := by
      field_simp
      ring
    rw [e2]
    refine (abs_add_le _ _).trans ((add_le_add (abs_sub _ _) le_rfl).trans ?_)
    rw [abs_mul, abs_two]
    linarith

/-- The glued function is Lipschitz if the difference is small. -/
lemma blend_lp {L : ℝ} (hL : 0 < L) {f₁ f₂ : ℝ² → ℝ} {q : ℝ²} (h1 : Lp L f₁ q) (h2 : Lp L f₂ q)
    (hb : |f₁ q - f₂ q| ≤ 2 * L * ε) : Lp (12 * L) (fun z ↦ f₂ z + cf ε z * (f₁ z - f₂ z)) q := by
  have h3 :=
    Lp.smul (cf_lp hε q).1 (h1.sub h2) (by positivity) (by positivity) (cf_mem hε q).1 hb hL
  refine (h2.add h3).mono (le_of_eq ?_)
  field_simp
  ring

lemma blend_eq {f₁ f₂ : ℝ² → ℝ} {ν : ℝ} (hν : ν = 1 ∨ ν = -1)
    {q : ℝ²} (h : ε / 4 ≤ ν * q 1 ∨ f₁ q = f₂ q) :
    f₂ q + cf ε q * (f₁ q - f₂ q) = if ν = 1 then f₁ q else f₂ q := by
  rcases h with h | h
  · rcases hν with rfl | rfl
    · rw [cf_top hε (by linarith), ite_eq_left rfl]
      ring
    · rw [cf_bot hε (by linarith), ite_eq_right (by norm_num)]
      ring
  · rw [h]
    simp

end

/-- Points with a prescribed second coordinate, or first one. -/
lemma dist_vert (q : ℝ²) (y : ℝ) : ‖q - !₂[q 0, y]‖ ≤ |q 1 - y| := by
  refine (vec_norm_le _).trans (le_of_eq ?_)
  change |q 0 - q 0| + |q 1 - y| = _
  simp

lemma dist_hor (q : ℝ²) (x : ℝ) : ‖q - !₂[x, q 1]‖ ≤ |q 0 - x| := by
  refine (vec_norm_le _).trans (le_of_eq ?_)
  change |q 0 - x| + |q 1 - q 1| = _
  simp

/-- The open rectangle. -/
def box (a b : ℝ) : Set ℝ² := {q | |q 0| < a ∧ |q 1| < b}

lemma isOpen_box (a b : ℝ) : IsOpen (box a b) :=
  (isOpen_lt (co 0).continuous.abs continuous_const).inter
    (isOpen_lt (co 1).continuous.abs continuous_const)

lemma abs_comb {x y a s t : ℝ} (hx : |x| < a) (hy : |y| < a) (hs : 0 ≤ s) (ht : 0 ≤ t)
    (hst : s + t = 1) : |s * x + t * y| < a := by
  have :=
    (convex_ball (0 : ℝ) a) (x := x) (by simpa using hx) (y := y) (by simpa using hy) hs ht hst
  simpa using this

lemma convex_box (a b : ℝ) : Convex ℝ (box a b) := fun _ hx _ hy _ _ hs ht hst ↦
  ⟨abs_comb hx.1 hy.1 hs ht hst, abs_comb hx.2 hy.2 hs ht hst⟩

/-- A function which vanishes outside of the middle and is Lipschitz is small. -/
lemma mid_small {f : ℝ² → ℝ} {L a b w : ℝ} (hL : 0 ≤ L) (hw : 0 < w) (hwa : w < a)
    (h : ∀ q ∈ box a b, Lp L f q) (h0 : ∀ q : ℝ², |q 1| < b → w / 4 ≤ |q 0| → f q = 0) {q : ℝ²}
    (hq : |q 1| < b) : |f q| ≤ L * w := by
  by_cases hx : w / 4 ≤ |q 0|
  · rw [h0 q hq hx, abs_zero]
    positivity
  have hx' := abs_lt.1 (not_le.1 hx)
  have h1 : (!₂[-(w / 4), q 1] : ℝ²) ∈ box a b := ⟨by
    change |-(w / 4)| < a
    rw [abs_neg, abs_of_pos (by positivity)]
    linarith, hq⟩
  have h2 := lp_segment fun z hz ↦
      h z ((convex_box a b).segment_subset h1 ⟨(not_le.1 hx).trans (by linarith), hq⟩ hz)
  rw [h0 !₂[-(w / 4), q 1] hq (by
    change w / 4 ≤ |-(w / 4)|
    rw [abs_neg]
    exact le_abs_self _), sub_zero] at h2
  refine h2.trans ?_
  gcongr
  refine (dist_hor q _).trans (abs_le.2 ⟨by linarith, by linarith⟩)

namespace Th

variable {k : Cst} (T : Th k) (n : ℕ) (P : ℝ → Six.Par) (G : ℝ² → ℝ) (V : Fin 2 → ℝ² → ℝ)

/-- The unperturbed strip on the side `ν`, the correction of the scalar, its gradient, and the
correction of the vector. -/
noncomputable def eF (ν : ℝ) : ℝ² → ℝ := Edge.G n T.d ν T.σ T.w₀ T.l 0
noncomputable def eg (ν : ℝ) : ℝ² → ℝ := Adj.g n T.d ν T.σ T.w₀ T.l (P ν)
noncomputable def ep (ν : ℝ) (j : Fin 2) : ℝ² → ℝ := Adj.p n T.σ T.w₀ T.l (P ν) j
noncomputable def eu (ν : ℝ) (j : Fin 2) : ℝ² → ℝ := Adj.u n T.d ν T.σ T.w₀ T.l (P ν) j
noncomputable def ev (ν : ℝ) (j : Fin 2) (q : ℝ²) : ℝ :=
  T.eu n P ν j q + 2 * (G q - T.eF n ν q) * T.ep n P ν j q

/-- **The transported pair.** -/
noncomputable def tG (q : ℝ²) : ℝ :=
  G q + (T.eg n P (-1) q + cf T.ε q * (T.eg n P 1 q - T.eg n P (-1) q))
noncomputable def tV (j : Fin 2) (q : ℝ²) : ℝ :=
  V j q + (T.ev n P G (-1) j q + cf T.ε q * (T.ev n P G 1 j q - T.ev n P G (-1) j q))

/-- The assumptions on the parameters: they are small, and on the right the corrections of the two
sides are the same change of gauge. -/
structure Dt (S μ : ℝ) (a : Fin 2 → ℝ) (a' : ℝ) (m : Fin 2 → ℝ² → ℝ) : Prop where
  hy : ∀ ν, ν = 1 ∨ ν = -1 → Sd.Hy S μ (4 / T.l) (P ν)
  sm : S * μ * (4 / T.l) ≤ T.ε
  gg :
    ∀ ν, ν = 1 ∨ ν = -1 → ∀ q : ℝ², |q 1| < 4 * T.ε → T.w₀ / 4 ≤ q 0 → (∀ j, T.ep n P ν j q = a j) ∧
    T.eg n P ν q = a 0 * q 0 + a 1 * q 1 + a' ∧ ∀ j, T.eu n P ν j q = 2 * a j * T.eF n ν q + m j q

end Th

end Confinement
