/-
Copyright (c) 2026 Sergio Conti, Francesco Maggi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sergio Conti, Francesco Maggi
-/
import Confinement.Strips.BoxTent
import Confinement.Strips.Fold

/-!
# From the box to the tooth

[CM], Section 6.1. A pair in the coordinates `(X, η)` of a box gives a pair in the tooth, by an
affine change of coordinates, a change of gauge and scaling: `Fr.lG`, `Fr.lV`. The defect is
multiplied by `λ²`, up to the change of coordinates (`Fr.qs_lift`). The rounded crease of
`Fold.lean` is the image of the crease of `BoxCrease.lean`, at all points where the profile is
quadratic (`Fr.ident_H`, `Fr.ident_Z`).
-/

open Set Filter Topology

namespace Confinement

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)

namespace Bx

/-- The data of a box: the slope `d` of the crease, the sign `σ` of the teeth, the orientation `θ`
of `η`, the scales, the center `t₀` with the values `A₀`, `A₁`, `Ψ₀` of the profile and its
functions, and the affine width `ε (o₀ + o₁ X)`. -/
structure Fr where
  d : ℝ
  σ : ℝ
  θ : ℝ
  l : ℝ
  ε : ℝ
  t₀ : ℝ
  A₀ : ℝ
  A₁ : ℝ
  Ψ₀ : ℝ
  o₀ : ℝ
  o₁ : ℝ
  hσ : σ = 1 ∨ σ = -1
  hθ : θ = 1 ∨ θ = -1
  hl : 0 < l
  hε : 0 < ε

namespace Fr

variable (F : Fr)

/-- The half width of the tooth. -/
def w₀ : ℝ := F.ε * F.l

/-- The height of the old crease at the center of the box, and the slope of the new line. -/
def b : ℝ := F.d * (F.A₀ - F.t₀ * F.A₁)
noncomputable def k : ℝ := F.t₀ * F.o₁ / F.l

/-- The gradient of the affine part. -/
noncomputable def p₀ : ℝ := F.b * F.o₁ / F.l
def p₁ : ℝ := F.d * F.A₁

/-- The infinitesimal rigid motion. -/
noncomputable def ϖ : ℝ := F.θ * F.d ^ 2 * F.o₁ * (F.A₀ * F.A₁ - F.Ψ₀ - F.t₀) / F.l ^ 3
noncomputable def κ₀ : ℝ := F.d ^ 2 * F.o₁ * F.o₀ * F.A₀ * (F.A₀ - F.A₁ * F.t₀) / F.l ^ 4
noncomputable def κ₁ : ℝ := -(F.θ * F.d ^ 2 * F.o₀ * (F.A₁ ^ 2 * F.t₀ - F.Ψ₀ - F.t₀)) / F.l ^ 3

/-- The coordinates in the box. -/
noncomputable def X (q : ℝ²) : ℝ := q 0 / F.w₀
noncomputable def η (q : ℝ²) : ℝ := F.θ * (q 1 - F.t₀ * (F.ε * (F.o₀ + F.o₁ * F.X q))) / F.w₀
noncomputable def loc (q : ℝ²) : ℝ² := !₂[F.X q, F.η q]

/-- The pair in the tooth. -/
noncomputable def lG (g : ℝ² → ℝ) (q : ℝ²) : ℝ :=
  F.b * (F.ε * (F.o₀ + F.o₁ * F.X q)) + F.p₁ * q 1 + F.σ * (F.w₀ * F.l) * g (F.loc q)

/-- The second component without the gauge. -/
noncomputable def u₁ (v : Fin 2 → ℝ² → ℝ) (q : ℝ²) : ℝ :=
  F.θ * (F.w₀ * F.l ^ 2 * (v 1 (F.loc q) + F.κ₁ - F.ϖ * F.X q))

noncomputable def lV (g : ℝ² → ℝ) (v : Fin 2 → ℝ² → ℝ) (j : Fin 2) (q : ℝ²) : ℝ :=
  if j = 0 then F.w₀ * F.l ^ 2 * (v 0 (F.loc q) + F.κ₀ + F.ϖ * F.η q) - F.k * F.u₁ v q +
      2 * (F.lG g q - F.b * F.ε * F.o₀) * F.p₀ - F.p₀ * (F.p₀ * q 0 + F.p₁ * q 1)
    else F.u₁ v q + 2 * (F.lG g q - F.b * F.ε * F.o₀) * F.p₁ - F.p₁ * (F.p₀ * q 0 + F.p₁ * q 1)

variable {F}

lemma w₀_pos : 0 < F.w₀ := mul_pos F.hε F.hl

lemma θθ : F.θ * F.θ = 1 := by rcases F.hθ with h | h <;> rw [h] <;> norm_num
lemma σσ : F.σ * F.σ = 1 := by rcases F.hσ with h | h <;> rw [h] <;> norm_num

/-- The linear part of the change of coordinates, multiplied by `w₀`. -/
noncomputable def lin (F : Fr) : ℝ² →L[ℝ] ℝ² :=
  (co 0).smulRight (!₂[1, 0] : ℝ²) + (F.θ • co 1 - (F.θ * F.k) • co 0).smulRight (!₂[0, 1] : ℝ²)

lemma lin_apply (d : ℝ²) : F.lin d = !₂[d 0, F.θ * (d 1 - F.k * d 0)] := by
  ext j
  revert j
  refine Fin.forall_fin_two.2 ⟨?_, ?_⟩
  · simp [lin]
  · simp [lin]
    ring

lemma hasFDerivAt_X (q : ℝ²) : HasFDerivAt F.X ((1 / F.w₀) • co 0) q := by
  refine ((hasFDerivAt_co 0 q).mul_const (1 / F.w₀)).congr_of_eventuallyEq (.of_forall fun y ↦ ?_)
  change y 0 / F.w₀ = y 0 * (1 / F.w₀)
  ring

lemma hasFDerivAt_η (q : ℝ²) :
    HasFDerivAt F.η ((1 / F.w₀) • (F.θ • co 1 - (F.θ * F.k) • co 0)) q := by
  have hw : F.w₀ ≠ 0 := w₀_pos.ne'
  have hl : F.l ≠ 0 := F.hl.ne'
  have hε : F.ε ≠ 0 := F.hε.ne'
  have h := ((hasFDerivAt_co 1 q).sub ((((hasFDerivAt_X (F := F) q).const_mul F.o₁).const_add
      F.o₀).const_mul (F.t₀ * F.ε))).const_mul (F.θ / F.w₀)
  refine (h.congr_fderiv ?_).congr_of_eventuallyEq (.of_forall fun y ↦ ?_)
  · ext v
    simp [k, w₀]
    field_simp
  · change F.θ * (y 1 - F.t₀ * (F.ε * (F.o₀ + F.o₁ * F.X y))) / F.w₀ =
      F.θ / F.w₀ * (y 1 - F.t₀ * F.ε * (F.o₀ + F.o₁ * F.X y))
    ring

lemma hasFDerivAt_loc (q : ℝ²) : HasFDerivAt F.loc ((1 / F.w₀) • F.lin) q := by
  refine (((hasFDerivAt_X (F := F) q).smul_const (!₂[1, 0] : ℝ²)).add
      ((hasFDerivAt_η (F := F) q).smul_const (!₂[0, 1] : ℝ²))).congr_fderiv ?_
      |>.congr_of_eventuallyEq (.of_forall fun y ↦ ?_)
  · ext v j
    simp [lin]
    ring
  · ext j
    revert j
    refine Fin.forall_fin_two.2 ⟨?_, ?_⟩ <;> simp [loc]

lemma comp_loc {f : ℝ² → ℝ} {q : ℝ²} (h : DifferentiableAt ℝ f (F.loc q)) :
    HasFDerivAt (fun q ↦ f (F.loc q)) ((1 / F.w₀) • (fderiv ℝ f (F.loc q)).comp F.lin) q :=
  (h.hasFDerivAt.comp q (hasFDerivAt_loc q)).congr_fderiv (by ext v; simp)

/-- The derivatives of the pair. -/
lemma hasFDerivAt_lG {g : ℝ² → ℝ} {q : ℝ²} (h : DifferentiableAt ℝ g (F.loc q)) :
    HasFDerivAt (F.lG g)
    (F.p₀ • co 0 + F.p₁ • co 1 + (F.σ * F.l) • (fderiv ℝ g (F.loc q)).comp F.lin) q := by
  have hw : F.w₀ ≠ 0 := w₀_pos.ne'
  have hl : F.l ≠ 0 := F.hl.ne'
  have hε : F.ε ≠ 0 := F.hε.ne'
  refine ((((((hasFDerivAt_X (F := F) q).const_mul F.o₁).const_add F.o₀).const_mul (F.b * F.ε)).add
      ((hasFDerivAt_co 1 q).const_mul F.p₁)).add ((comp_loc h).const_mul
      (F.σ * (F.w₀ * F.l)))).congr_fderiv ?_ |>.congr_of_eventuallyEq (.of_forall fun y ↦ ?_)
  · ext v
    simp [p₀, w₀]
    field_simp
  · simp only [lG, Pi.add_apply]
    ring

lemma hasFDerivAt_u₁ {v : Fin 2 → ℝ² → ℝ} {q : ℝ²} (h : DifferentiableAt ℝ (v 1) (F.loc q)) :
    HasFDerivAt (F.u₁ v) ((F.θ * F.l ^ 2) • ((fderiv ℝ (v 1) (F.loc q)).comp F.lin - F.ϖ • co 0))
    q := by
  have hw : F.w₀ ≠ 0 := w₀_pos.ne'
  refine ((((comp_loc h).add_const F.κ₁).sub ((hasFDerivAt_X (F := F) q).const_mul F.ϖ)).const_mul
    (F.θ * (F.w₀ * F.l ^ 2))).congr_fderiv ?_ |>.congr_of_eventuallyEq (.of_forall fun y ↦ ?_)
  · ext v
    simp
    field_simp
  · simp only [u₁, Pi.sub_apply]
    ring

lemma hasFDerivAt_lV {g : ℝ² → ℝ} {v : Fin 2 → ℝ² → ℝ} {q : ℝ²} (h : DifferentiableAt ℝ g (F.loc q))
    (hv : ∀ j, DifferentiableAt ℝ (v j) (F.loc q)) : HasFDerivAt (F.lV g v 0)
    (F.l ^ 2 • ((fderiv ℝ (v 0) (F.loc q)).comp F.lin + F.ϖ • (F.θ • co 1 - (F.θ * F.k) • co 0)) -
    F.k • ((F.θ * F.l ^ 2) • ((fderiv ℝ (v 1) (F.loc q)).comp F.lin - F.ϖ • co 0)) +
    (2 * F.p₀) • (F.p₀ • co 0 + F.p₁ • co 1 + (F.σ * F.l) • (fderiv ℝ g (F.loc q)).comp F.lin) -
    F.p₀ • (F.p₀ • co 0 + F.p₁ • co 1)) q ∧ HasFDerivAt (F.lV g v 1) ((F.θ * F.l ^ 2) •
    ((fderiv ℝ (v 1) (F.loc q)).comp F.lin - F.ϖ • co 0) + (2 * F.p₁) • (F.p₀ • co 0 + F.p₁ • co 1 +
    (F.σ * F.l) • (fderiv ℝ g (F.loc q)).comp F.lin) - F.p₁ • (F.p₀ • co 0 + F.p₁ • co 1)) q := by
  have hw : F.w₀ ≠ 0 := w₀_pos.ne'
  have hG := (hasFDerivAt_lG h).sub_const (F.b * F.ε * F.o₀)
  have hu := hasFDerivAt_u₁ (hv 1)
  have hp : HasFDerivAt (fun q : ℝ² ↦ F.p₀ * q 0 + F.p₁ * q 1) (F.p₀ • co 0 + F.p₁ • co 1) q :=
    ((hasFDerivAt_co 0 q).const_mul F.p₀).add ((hasFDerivAt_co 1 q).const_mul F.p₁)
  constructor
  · refine (((((((comp_loc (hv 0)).add_const F.κ₀).add ((hasFDerivAt_η (F := F) q).const_mul
        F.ϖ)).const_mul (F.w₀ * F.l ^ 2)).sub (hu.const_mul F.k)).add (hG.const_mul (2 * F.p₀))).sub
        (hp.const_mul F.p₀)).congr_fderiv ?_ |>.congr_of_eventuallyEq (.of_forall fun y ↦ ?_)
    · ext v
      simp
      field_simp
    · simp only [lV, Pi.add_apply, Pi.sub_apply, ite_true]
      ring
  · refine ((hu.add (hG.const_mul (2 * F.p₁))).sub (hp.const_mul F.p₁)).congr_of_eventuallyEq
      (.of_forall fun y ↦ ?_)
    simp only [lV, Pi.add_apply, Pi.sub_apply, show (1 : Fin 2) ≠ 0 from by decide, ite_false]
    ring

/-- **The defect in the tooth.** -/
theorem qs_lift {g : ℝ² → ℝ} {v : Fin 2 → ℝ² → ℝ} {q : ℝ²} (h : DifferentiableAt ℝ g (F.loc q))
    (hv : ∀ j, DifferentiableAt ℝ (v j) (F.loc q)) (d : ℝ²) :
    qs (F.lG g) (F.lV g v) q d = F.l ^ 2 * qs g v (F.loc q) (F.lin d) := by
  obtain ⟨h0, h1⟩ := hasFDerivAt_lV h hv
  rw [qs, qs, h0.fderiv, h1.fderiv, (hasFDerivAt_lG h).fderiv]
  have e0 : F.lin d 0 = d 0 := by rw [lin_apply]; rfl
  have e1 : F.lin d 1 = F.θ * (d 1 - F.k * d 0) := by rw [lin_apply]; rfl
  simp only [add_apply, sub_apply, smul_apply, ContinuousLinearMap.comp_apply, smul_eq_mul, e0, e1]
  simp
  linear_combination (-(F.l ^ 2 * fderiv ℝ g (F.loc q) (F.lin d) ^ 2)) * σσ (F := F)

/-! ### The rounded crease -/

/-- The profile is quadratic at `t`, with center `t₀` and curvature `s σ / d`. -/
def Quad (F : Fr) (s : ℝ) (A Ψ : ℝ → ℝ) (t : ℝ) : Prop :=
  A t = F.A₀ + F.A₁ * (t - F.t₀) + s * F.σ * (t - F.t₀) ^ 2 / (2 * F.d) ∧
    Ψ t = F.Ψ₀ + (F.A₁ ^ 2 - 1) * (t - F.t₀) + F.A₁ * s * F.σ * (t - F.t₀) ^ 2 / F.d +
    (t - F.t₀) ^ 3 / (3 * F.d ^ 2)

/-- The crease in the box belongs to the data of the frame. -/
structure Fits (F : Fr) (T : Tn) : Prop where
  ε : T.ε = F.ε
  w : T.w₀ = F.w₀
  t₀ : T.t₀ = F.θ * F.t₀
  β : T.β = F.σ * F.b / F.l
  δ₀ : T.δ₀ = F.d ^ 2 * (F.A₀ ^ 2 - F.t₀ ^ 2 - F.t₀ * F.Ψ₀) / F.l ^ 3
  δ₁ : T.δ₁ = F.d ^ 2 * (2 * F.A₀ * F.A₁ - F.t₀ - F.Ψ₀ - F.t₀ * F.A₁ ^ 2) * F.θ / F.l ^ 2
  o₀ : F.o₀ = 1 + T.z - (T.sl + T.sr) * T.w₀ / 2
  o₁ : F.o₁ = (T.sl - T.sr) * T.w₀ / 2

/-- The width in the tooth. -/
noncomputable def ξ (F : Fr) (T : Tn) (x : ℝ) : ℝ := F.ε * T.ω (x / F.w₀)
noncomputable def ξ₁ (F : Fr) (T : Tn) (x : ℝ) : ℝ := T.ω₁ (x / F.w₀) / F.l

variable {T : Tn} {A Ψ : ℝ → ℝ} {s : ℝ} {q : ℝ²}

/-- The relations between the coordinates. `S` is the variable of `Cr`. -/
lemma rel (hT : F.Fits T) (hω : T.ω (F.X q) ≠ 0) :
    T.ω (F.X q) = F.o₀ + F.o₁ * F.X q + F.l * T.r (F.X q) ∧ T.ω₁ (F.X q) =
    F.o₁ + F.l * T.r₁ (F.X q) ∧ q 0 = F.ε * F.l * F.X q ∧ q 1 = F.t₀ * (F.ε * T.ω (F.X q)) +
    F.θ * (F.ε * F.l) * T.cr.S (F.loc q) ∧ F.η q = T.cr.S (F.loc q) + F.θ * F.t₀ * T.r (F.X q) ∧
    Fold.τ (F.ξ T) q - F.t₀ = F.θ * T.cr.S (F.loc q) * F.l * (T.ω (F.X q))⁻¹ := by
  have hw : F.w₀ ≠ 0 := w₀_pos.ne'
  have hl : F.l ≠ 0 := F.hl.ne'
  have hε : F.ε ≠ 0 := F.hε.ne'
  have hb : T.ωb (F.X q) = F.o₀ + F.o₁ * F.X q := by rw [Tn.ωb, hT.o₀, hT.o₁]
  have e1 : T.ω (F.X q) = F.o₀ + F.o₁ * F.X q + F.l * T.r (F.X q) := by
    rw [Tn.r, hb, hT.ε, hT.w, w₀]
    field_simp
    ring
  have e2 : T.ω₁ (F.X q) = F.o₁ + F.l * T.r₁ (F.X q) := by
    rw [Tn.r₁, hT.o₁, hT.ε, hT.w, w₀]
    field_simp
    ring
  have e3 : q 0 = F.ε * F.l * F.X q := by
    rw [X, w₀]
    field_simp
  have hη : F.η q = T.cr.S (F.loc q) + F.θ * F.t₀ * T.r (F.X q) := by
    change F.η q = F.η q - T.t₀ * T.r (F.X q) + _
    rw [hT.t₀]
    ring
  have e4 : q 1 = F.t₀ * (F.ε * (F.o₀ + F.o₁ * F.X q)) + F.θ * (F.ε * F.l) * F.η q := by
    rw [η, w₀]
    field_simp
    linear_combination (-(q 1 - F.t₀ * F.ε * (F.o₀ + F.o₁ * F.X q))) * θθ (F := F)
  have e5 : q 1 = F.t₀ * (F.ε * T.ω (F.X q)) + F.θ * (F.ε * F.l) * T.cr.S (F.loc q) := by
    rw [e4, hη, e1]
    linear_combination (F.ε * F.l * F.t₀ * T.r (F.X q)) * θθ (F := F)
  refine ⟨e1, e2, e3, e5, hη, ?_⟩
  change q 1 / (F.ε * T.ω (F.X q)) - F.t₀ = _
  rw [e5]
  field_simp
  ring

/-- **The scalar of the rounded crease.** -/
theorem ident_H (hd : F.d ≠ 0) (hT : F.Fits T) (hω : T.ω (F.X q) ≠ 0)
    (hQ : F.Quad s A Ψ (Fold.τ (F.ξ T) q)) : Fold.H F.d (F.ξ T) A q = F.lG (T.cr.g s) q := by
  obtain ⟨e1, e2, e3, e4, e5, e6⟩ := rel hT hω
  have hl : F.l ≠ 0 := F.hl.ne'
  have hε : F.ε ≠ 0 := F.hε.ne'
  rw [Fold.H, hQ.1, e6, lG, Cr.g]
  change F.d * (F.ε * T.ω (F.X q) * _) =
    _ + _ + _ * (T.β * T.r (F.X q) + s * (T.cr.S (F.loc q) ^ 2 * (T.ω (F.X q))⁻¹ / 2))
  rw [e4, hT.β, p₁, w₀, b]
  generalize T.cr.S (F.loc q) = S at *
  generalize T.ω (F.X q) = ω at *
  generalize T.r (F.X q) = r at *
  have hb : F.o₀ + F.o₁ * F.X q = ω - F.l * r := by linarith
  rw [hb]
  field_simp
  rcases F.hσ with h | h <;> rcases F.hθ with h' | h' <;> rw [h, h'] <;> ring

/-- **The vector of the rounded crease.** -/
theorem ident_Z (hd : F.d ≠ 0) (hs : s = 1 ∨ s = -1) (hT : F.Fits T) (hω : T.ω (F.X q) ≠ 0)
    (hQ : F.Quad s A Ψ (Fold.τ (F.ξ T) q)) (j : Fin 2) : Fold.Z F.d (F.ξ T) (F.ξ₁ T) A Ψ j q =
    F.lV (T.cr.g s) (fun j ↦ if j = 0 then T.cr.v₀ s else T.cr.v₁) j q := by
  have hH := ident_H hd hT hω hQ
  obtain ⟨e1, e2, e3, e4, e5, e6⟩ := rel hT hω
  have hl : F.l ≠ 0 := F.hl.ne'
  have hε : F.ε ≠ 0 := F.hε.ne'
  have ht : Fold.τ (F.ξ T) q = F.t₀ + F.θ * T.cr.S (F.loc q) * F.l * (T.ω (F.X q))⁻¹ := by linarith
  have hG : F.lG (T.cr.g s) q =
      F.d * (F.ε * T.ω (F.X q) * (F.A₀ + F.A₁ * (F.θ * T.cr.S (F.loc q) * F.l * (T.ω (F.X q))⁻¹) +
      s * F.σ * (F.θ * T.cr.S (F.loc q) * F.l * (T.ω (F.X q))⁻¹) ^ 2 / (2 * F.d))) := by
    rw [← hH, Fold.H, hQ.1, e6]
    rfl
  have hu : F.u₁ (fun j ↦ if j = 0 then T.cr.v₀ s else T.cr.v₁) q = F.θ * (F.ε * F.l * F.l ^ 2 *
      (T.cr.S (F.loc q) ^ 3 * (T.ω (F.X q))⁻¹ ^ 2 / 3 - T.δ₁ * T.r (F.X q) + F.κ₁ - F.ϖ * F.X q)) :=
    rfl
  have hv :
      T.cr.v₀ s (F.loc q) = s * T.β * (T.r₁ (F.X q) * (T.cr.S (F.loc q) ^ 2 * (T.ω (F.X q))⁻¹)) -
      T.t₀ * (T.r₁ (F.X q) * (T.cr.S (F.loc q) ^ 3 * (T.ω (F.X q))⁻¹ ^ 2)) / 3 - T.ω₁ (F.X q) *
      (T.cr.S (F.loc q) ^ 4 * (T.ω (F.X q))⁻¹ ^ 3) / 12 + (T.β ^ 2 * (T.r (F.X q) * T.r₁ (F.X q)) +
      T.δ₀ * (T.ωb (F.X q) * T.r₁ (F.X q) - (T.sl - T.sr) * T.w₀ / 2 * T.r (F.X q))) +
      F.η q * (T.δ₁ * T.r₁ (F.X q)) := rfl
  have hb' : T.ωb (F.X q) = F.o₀ + F.o₁ * F.X q := by rw [Tn.ωb, hT.o₀, hT.o₁]
  rw [← hT.o₁, hb'] at hv
  revert j
  refine Fin.forall_fin_two.2 ⟨?_, ?_⟩
  · simp only [Fold.Z, lV, ite_true, Fold.Dp]
    rw [hu, hv, hG, hQ.1, hQ.2, e6, ht]
    change F.d ^ 2 * (F.ε * T.ω (F.X q) * (T.ω₁ (F.X q) / F.l) * _) = _
    rw [e4, e3, e5, e2, hT.β, hT.δ₀, hT.δ₁, hT.t₀, p₁, p₀, k, w₀, b, ϖ, κ₀, κ₁]
    generalize T.cr.S (F.loc q) = S at *
    generalize T.ω (F.X q) = ω at *
    generalize T.r (F.X q) = r at *
    generalize T.r₁ (F.X q) = r₁ at *
    generalize F.X q = X at *
    have hb : F.o₀ = ω - F.l * r - F.o₁ * X := by linarith
    rw [hb]
    field_simp
    rcases F.hσ with h | h <;> rcases F.hθ with h' | h' <;> rcases hs with rfl | rfl <;>
      rw [h, h'] <;> ring
  · simp only [Fold.Z, lV, show (1 : Fin 2) ≠ 0 from by decide, ite_false]
    rw [hu, hG, hQ.2, e6]
    change F.d ^ 2 * (q 1 + F.ε * T.ω (F.X q) * _) = _
    rw [e4, e3, hT.δ₁, p₁, p₀, b, ϖ, κ₁]
    generalize T.cr.S (F.loc q) = S at *
    generalize T.ω (F.X q) = ω at *
    generalize T.r (F.X q) = r at *
    generalize F.X q = X at *
    have hb : F.o₀ = ω - F.l * r - F.o₁ * X := by linarith
    rw [hb]
    field_simp
    rcases F.hσ with h | h <;> rcases F.hθ with h' | h' <;> rcases hs with rfl | rfl <;>
      rw [h, h'] <;> ring

end Fr

end Bx

end Confinement
