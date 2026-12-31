/-
Copyright (c) 2026 Sergio Conti, Francesco Maggi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sergio Conti, Francesco Maggi
-/
import Confinement.Strips.Strip

/-!
# The smooth pieces of a strip

[CM], Lemma 6.4. Between two knots the density of the strip is `c + χ q₁` with a constant `c`. We
use this density also outside of the interval between the knots. The result is an exact pair which
is defined everywhere and depends smoothly on all parameters.

The variables are `v`, the parameter of the ruling, and `Y`, the second coordinate, measured from
the center of the junction. The first coordinate is `T = v + ẑ(v) + z(v) Y`. The three scalar
functions are `∫ D(s) (T(v) - T(s)) ds`, with `D = ψ` for the scalar and `D = 2 ψ pⱼ` for the
components of the vector.
-/

open Set Filter MeasureTheory intervalIntegral Topology
open scoped ContDiff

namespace Confinement

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)

/-- Smooth functions of a parameter and of a real variable, with separated variables. -/
def SFam {U : Type*} [NormedAddCommGroup U] [NormedSpace ℝ U] (G : U → ℝ → ℝ) : Prop :=
  ∃ (ι : Type) (_ : Fintype ι) (m : ι → U → ℝ) (h : ι → ℝ → ℝ),
    (∀ k, ContDiff ℝ ∞ (m k)) ∧ (∀ k, ContDiff ℝ ∞ (h k)) ∧ ∀ u s, G u s = ∑ k, m k u * h k s

namespace SFam

variable {U : Type*} [NormedAddCommGroup U] [NormedSpace ℝ U] {G G' : U → ℝ → ℝ}

lemma of_fun {h : ℝ → ℝ} (H : ContDiff ℝ ∞ h) : SFam fun (_ : U) s ↦ h s := ⟨Unit,
    inferInstance, fun _ _ ↦ 1, fun _ ↦ h, fun _ ↦ contDiff_const, fun _ ↦ H, fun u s ↦ by simp⟩

lemma coef {m : U → ℝ} (H : ContDiff ℝ ∞ m) : SFam fun u (_ : ℝ) ↦ m u := ⟨Unit,
    inferInstance, fun _ ↦ m, fun _ _ ↦ 1, fun _ ↦ H, fun _ ↦ contDiff_const, fun u s ↦ by simp⟩

lemma add (H : SFam G) (H' : SFam G') : SFam fun u s ↦ G u s + G' u s := by
  obtain ⟨ι, _, m, h, h1, h2, h3⟩ := H
  obtain ⟨ι', _, m', h', h1', h2', h3'⟩ := H'
  refine ⟨ι ⊕ ι', inferInstance, Sum.elim m m', Sum.elim h h', ?_, ?_, fun u s ↦ ?_⟩
  · rintro (k | k)
    exacts [h1 k, h1' k]
  · rintro (k | k)
    exacts [h2 k, h2' k]
  · simp [h3, h3', Fintype.sum_sum_type]

lemma mul (H : SFam G) (H' : SFam G') : SFam fun u s ↦ G u s * G' u s := by
  obtain ⟨ι, _, m, h, h1, h2, h3⟩ := H
  obtain ⟨ι', _, m', h', h1', h2', h3'⟩ := H'
  refine ⟨ι × ι', inferInstance, fun k u ↦ m k.1 u * m' k.2 u, fun k s ↦ h k.1 s * h' k.2 s,
    fun k ↦ (h1 _).mul (h1' _), fun k ↦ (h2 _).mul (h2' _), fun u s ↦ ?_⟩
  change G u s * G' u s = _
  rw [h3, h3', Finset.sum_mul_sum, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  ring

lemma neg (H : SFam G) : SFam fun u s ↦ -G u s := by
  have := (coef (U := U) (m := fun _ ↦ -1) contDiff_const).mul H
  simpa using this

lemma prim (H : SFam G) (a : ℝ) : SFam fun u s ↦ ∫ t in a..s, G u t := by
  obtain ⟨ι, _, m, h, h1, h2, h3⟩ := H
  refine ⟨ι, inferInstance, m, fun k s ↦ ∫ t in a..s, h k t, h1, fun k ↦ ?_, fun u s ↦ ?_⟩
  · have hd : ∀ s, HasDerivAt (fun s ↦ ∫ t in a..s, h k t) (h k s) s :=
      fun s ↦ integral_hasDerivAt_right ((h2 k).continuous.intervalIntegrable _ _)
        ((h2 k).continuous.stronglyMeasurableAtFilter _ _) (h2 k).continuous.continuousAt
    refine contDiff_infty_iff_deriv.2 ⟨fun s ↦ (hd s).differentiableAt, ?_⟩
    rw [show deriv (fun s ↦ ∫ t in a..s, h k t) = h k from funext fun s ↦ (hd s).deriv]
    exact h2 k
  · simp only [h3]
    rw [intervalIntegral.integral_finsetSum fun k _ ↦
      ((h2 k).continuous.intervalIntegrable _ _).const_mul _]
    exact Finset.sum_congr rfl fun k _ ↦ intervalIntegral.integral_const_mul _ _

lemma smooth (H : SFam G) : ContDiff ℝ ∞ fun x : U × ℝ ↦ G x.1 x.2 := by
  obtain ⟨ι, _, m, h, h1, h2, h3⟩ := H
  simp only [h3]
  exact ContDiff.sum fun k _ ↦ ((h1 k).comp contDiff_fst).mul ((h2 k).comp contDiff_snd)

lemma right (H : SFam G) (u : U) : ContDiff ℝ ∞ (G u) :=
  H.smooth.comp (contDiff_const.prodMk contDiff_id)

lemma cont (H : SFam G) (u : U) : Continuous (G u) := (H.right u).continuous

end SFam

namespace Pc

open Six

/-- The parameters: the coefficients of `φ`, `z` and `ẑ`. -/
abbrev Pr : Type := Six.Par × (Fin 3 → ℝ)

variable (a b c : ℝ) (ψ₀ : ℝ → ℝ)

/-- The density of the strip, and the one of the smooth piece. -/
noncomputable def ψa (u : Pr) (s : ℝ) : ℝ := ψ ψ₀ u.1 s
noncomputable def ψe (u : Pr) (s : ℝ) : ℝ := c + ql u.1.1 s

/-- The slope of the ruling, and its position at `Y = 0`. -/
noncomputable def z (u : Pr) (s : ℝ) : ℝ := ql u.1.2 s
noncomputable def τ (u : Pr) (s : ℝ) : ℝ := s + ql u.2 s

/-- A primitive, with different densities to the left and to the right of `b`. -/
noncomputable def pr (f g : ℝ → ℝ) (v : ℝ) : ℝ := (∫ s in a..b, f s) + ∫ s in b..v, g s

/-- The gradient of the scalar, for the strip and for the smooth piece. -/
noncomputable def pa (u : Pr) (j : Fin 2) (v : ℝ) : ℝ :=
  if j = 0 then ∫ s in a..v, ψa ψ₀ u s else -∫ s in a..v, ψa ψ₀ u s * z u s
noncomputable def pe (u : Pr) (j : Fin 2) (v : ℝ) : ℝ := if j = 0 then pr a b (ψa ψ₀ u) (ψe c u) v
    else -pr a b (fun s ↦ ψa ψ₀ u s * z u s) (fun s ↦ ψe c u s * z u s) v

/-- The densities; `none` is the scalar, `some j` are the components of the vector. -/
noncomputable def da (u : Pr) : Option (Fin 2) → ℝ → ℝ
  | none => ψa ψ₀ u
  | some j => fun s ↦ 2 * ψa ψ₀ u s * pa a ψ₀ u j s
noncomputable def de (u : Pr) : Option (Fin 2) → ℝ → ℝ
  | none => ψe c u
  | some j => fun s ↦ 2 * ψe c u s * pe a b c ψ₀ u j s

/-- The coefficients of the affine function on a ruling. -/
noncomputable def I₀ (u : Pr) (k : Option (Fin 2)) : ℝ → ℝ := pr a b (da a ψ₀ u k) (de a b c ψ₀ u k)
noncomputable def I₁ (u : Pr) (k : Option (Fin 2)) (v : ℝ) : ℝ :=
  -pr a b (fun s ↦ da a ψ₀ u k s * z u s) (fun s ↦ de a b c ψ₀ u k s * z u s) v
noncomputable def I₂ (u : Pr) (k : Option (Fin 2)) (v : ℝ) : ℝ :=
  -pr a b (fun s ↦ da a ψ₀ u k s * τ u s) (fun s ↦ de a b c ψ₀ u k s * τ u s) v

/-- The first coordinate of a point on a ruling. -/
noncomputable def T (u : Pr) (q : ℝ²) : ℝ := τ u (q 0) + z u (q 0) * q 1

/-- The three functions. -/
noncomputable def L (u : Pr) (k : Option (Fin 2)) (q : ℝ²) : ℝ :=
  I₀ a b c ψ₀ u k (q 0) * T u q + I₁ a b c ψ₀ u k (q 0) * q 1 + I₂ a b c ψ₀ u k (q 0)

variable {a b c ψ₀}

/-! ### Smoothness -/

lemma sf_ql {f : Pr → Fin 3 → ℝ} (hf : ContDiff ℝ ∞ f) : SFam fun u s ↦ ql (f u) s := by
  have h : ∀ i, ContDiff ℝ ∞ fun u ↦ f u i := fun i ↦ (contDiff_pi.1 hf) i
  exact (SFam.of_fun χ_smooth).mul
    (((SFam.coef (h 0)).add ((SFam.coef (h 1)).mul (.of_fun contDiff_id))).add
    ((SFam.coef (h 2)).mul (.of_fun (contDiff_id.pow 2))))

lemma f_ql {f : Pr → Fin 3 → ℝ} (hf : ContDiff ℝ ∞ f) : Fam fun u s ↦ ql (f u) s := by
  have h : ∀ i, ContDiff ℝ ∞ fun u ↦ f u i := fun i ↦ (contDiff_pi.1 hf) i
  exact (Fam.of_fun (.of_continuous χ_smooth.continuous)).mul
    (((Fam.coef (h 0)).add ((Fam.coef (h 1)).mul (.of_fun (.of_continuous continuous_id)))).add
    ((Fam.coef (h 2)).mul (.of_fun (.of_continuous (continuous_pow 2)))))

lemma c11 : ContDiff ℝ ∞ fun u : Pr ↦ u.1.1 := contDiff_fst.comp contDiff_fst
lemma c12 : ContDiff ℝ ∞ fun u : Pr ↦ u.1.2 := contDiff_snd.comp contDiff_fst

lemma sf_pr {f g : Pr → ℝ → ℝ} (hf : Fam f) (hg : SFam g) : SFam fun u ↦ pr a b (f u) (g u) :=
  (SFam.coef ((hf.prim a).contDiff b)).add (hg.prim b)

lemma sf_z : SFam z := sf_ql c12
lemma sf_τ : SFam τ := (SFam.of_fun contDiff_id).add (sf_ql contDiff_snd)
lemma f_z : Fam z := f_ql c12
lemma f_τ : Fam τ := (Fam.of_fun (.of_continuous continuous_id)).add (f_ql contDiff_snd)
lemma f_ψa (H : LB ψ₀) : Fam (ψa ψ₀) := (Fam.of_fun H).add (f_ql c11)
lemma sf_ψe : SFam (ψe c) := (SFam.of_fun contDiff_const).add (sf_ql c11)

lemma fneg {G : Pr → ℝ → ℝ} (H : Fam G) : Fam fun u s ↦ -G u s := by
  have := (Fam.coef (U := Pr) (m := fun _ ↦ -1) contDiff_const).mul H
  simpa using this

lemma f_pa (H : LB ψ₀) (j : Fin 2) : Fam fun u ↦ pa a ψ₀ u j := by
  fin_cases j
  · exact (f_ψa H).prim a
  · exact fneg (((f_ψa H).mul f_z).prim a)

lemma sf_pe (H : LB ψ₀) (j : Fin 2) : SFam fun u ↦ pe a b c ψ₀ u j := by
  fin_cases j
  · exact sf_pr (f_ψa H) sf_ψe
  · exact (sf_pr ((f_ψa H).mul f_z) (sf_ψe.mul sf_z)).neg

lemma f_da (H : LB ψ₀) (k : Option (Fin 2)) : Fam fun u ↦ da a ψ₀ u k := by
  rcases k with _ | j
  · exact f_ψa H
  · exact ((Fam.coef (contDiff_const (c := 2))).mul (f_ψa H)).mul (f_pa H j)

lemma sf_de (H : LB ψ₀) (k : Option (Fin 2)) : SFam fun u ↦ de a b c ψ₀ u k := by
  rcases k with _ | j
  · exact sf_ψe
  · exact ((SFam.coef (contDiff_const (c := 2))).mul sf_ψe).mul (sf_pe H j)

lemma sf_I₀ (H : LB ψ₀) (k : Option (Fin 2)) : SFam fun u ↦ I₀ a b c ψ₀ u k :=
  sf_pr (f_da H k) (sf_de H k)
lemma sf_I₁ (H : LB ψ₀) (k : Option (Fin 2)) : SFam fun u ↦ I₁ a b c ψ₀ u k :=
  (sf_pr ((f_da H k).mul f_z) ((sf_de H k).mul sf_z)).neg
lemma sf_I₂ (H : LB ψ₀) (k : Option (Fin 2)) : SFam fun u ↦ I₂ a b c ψ₀ u k :=
  (sf_pr ((f_da H k).mul f_τ) ((sf_de H k).mul sf_τ)).neg

lemma smooth_comp {G : Pr → ℝ → ℝ} (h : SFam G) : ContDiff ℝ ∞ fun x : Pr × ℝ² ↦ G x.1 (x.2 0) :=
  h.smooth.comp (contDiff_fst.prodMk ((co 0).contDiff.comp contDiff_snd))

lemma smooth_T : ContDiff ℝ ∞ fun x : Pr × ℝ² ↦ T x.1 x.2 :=
  (smooth_comp sf_τ).add ((smooth_comp sf_z).mul ((co 1).contDiff.comp contDiff_snd))

/-- **All functions are smooth**, also as functions of the parameters. -/
theorem smooth_L (H : LB ψ₀) (k : Option (Fin 2)) :
    ContDiff ℝ ∞ fun x : Pr × ℝ² ↦ L a b c ψ₀ x.1 k x.2 :=
  (((smooth_comp (sf_I₀ H k)).mul smooth_T).add ((smooth_comp (sf_I₁ H k)).mul
    ((co 1).contDiff.comp contDiff_snd))).add (smooth_comp (sf_I₂ H k))

/-! ### The derivatives -/

lemma pr_deriv (f : ℝ → ℝ) {g : ℝ → ℝ} (hg : Continuous g) (v : ℝ) :
    HasDerivAt (pr a b f g) (g v) v := (integral_hasDerivAt_right (hg.intervalIntegrable _ _)
    (hg.stronglyMeasurableAtFilter _ _) hg.continuousAt).const_add _

/-- The derivative of the first coordinate. -/
noncomputable def dT (u : Pr) (q : ℝ²) : ℝ² →L[ℝ] ℝ :=
  (deriv (τ u) (q 0) + deriv (z u) (q 0) * q 1) • co 0 + z u (q 0) • co 1

lemma hasFDerivAt_T (u : Pr) (q : ℝ²) : HasFDerivAt (T u) (dT u q) q := by
  have h0 := hasFDerivAt_co 0 q
  have h1 := hasFDerivAt_co 1 q
  have t := (((sf_τ.right u).differentiable (by simp)) (q 0)).hasDerivAt.comp_hasFDerivAt q h0
  have z' := (((sf_z.right u).differentiable (by simp)) (q 0)).hasDerivAt.comp_hasFDerivAt q h0
  refine (t.add (z'.mul h1)).congr_fderiv ?_
  ext d
  simp [dT]
  ring

/-- **The derivatives**: `dL = I₀ dT + I₁ dY`. -/
theorem hasFDerivAt_L (H : LB ψ₀) (u : Pr) (k : Option (Fin 2)) (q : ℝ²) :
    HasFDerivAt (L a b c ψ₀ u k) (I₀ a b c ψ₀ u k (q 0) • dT u q + I₁ a b c ψ₀ u k (q 0) • co 1)
    q := by
  have h0 := hasFDerivAt_co 0 q
  have h1 := hasFDerivAt_co 1 q
  have hd := (sf_de (a := a) (b := b) (c := c) H k).cont u
  have hz := sf_z.cont u
  have hτ := sf_τ.cont u
  have i0 : HasDerivAt (I₀ a b c ψ₀ u k) _ (q 0) := pr_deriv _ hd (q 0)
  have i1 : HasDerivAt (I₁ a b c ψ₀ u k) _ (q 0) := (pr_deriv _ (hd.mul hz) (q 0)).neg
  have i2 : HasDerivAt (I₂ a b c ψ₀ u k) _ (q 0) := (pr_deriv _ (hd.mul hτ) (q 0)).neg
  refine ((((i0.comp_hasFDerivAt q h0).mul (hasFDerivAt_T u q)).add
    ((i1.comp_hasFDerivAt q h0).mul h1)).add (i2.comp_hasFDerivAt q h0)).congr_fderiv ?_
  ext d
  simp [T]
  ring

/-! ### Exactness -/

/-- The algebraic relations between the coefficients. -/
theorem exact_coef (H : LB ψ₀) (u : Pr) (x y v : ℝ) : I₀ a b c ψ₀ u (some 0) v * x ^ 2 +
    (I₁ a b c ψ₀ u (some 0) v + I₀ a b c ψ₀ u (some 1) v) * (x * y) + I₁ a b c ψ₀ u (some 1) v *
    y ^ 2 = (I₀ a b c ψ₀ u none v * x + I₁ a b c ψ₀ u none v * y) ^ 2 := by
  have hd := fun k ↦ (sf_de (a := a) (b := b) (c := c) H k).cont u
  have hz := sf_z.cont u
  have i0 : ∀ k v, HasDerivAt (I₀ a b c ψ₀ u k) _ v := fun k v ↦ pr_deriv _ (hd k) v
  have i1 : ∀ k v, HasDerivAt (I₁ a b c ψ₀ u k) _ v := fun k v ↦ (pr_deriv _ ((hd k).mul hz) v).neg
  obtain ⟨h, hh⟩ : ∃ h : ℝ → ℝ, h = fun v ↦ I₀ a b c ψ₀ u (some 0) v * x ^ 2 +
      (I₁ a b c ψ₀ u (some 0) v + I₀ a b c ψ₀ u (some 1) v) * (x * y) + I₁ a b c ψ₀ u (some 1) v *
      y ^ 2 - (I₀ a b c ψ₀ u none v * x + I₁ a b c ψ₀ u none v * y) ^ 2 := ⟨_, rfl⟩
  have h1 : ∀ v, HasDerivAt h 0 v := fun v ↦ by
    rw [hh]
    refine ((((i0 (some 0) v).mul_const (x ^ 2)).add (((i1 (some 0) v).add
      (i0 (some 1) v)).mul_const (x * y))).add ((i1 (some 1) v).mul_const (y ^ 2))).sub
      ((((i0 none v).mul_const x).add ((i1 none v).mul_const y)).pow 2) |>.congr_deriv ?_
    have e0 : pe a b c ψ₀ u 0 v = I₀ a b c ψ₀ u none v := rfl
    have e1 : pe a b c ψ₀ u 1 v = I₁ a b c ψ₀ u none v := rfl
    simp only [de, e0, e1, Pi.mul_apply]
    simp
    ring
  have h2 : h b = 0 := by
    have k0 := (f_ψa (ψ₀ := ψ₀) H).lb u
    have kz := f_z.lb u
    have k1 := k0.mul kz
    have kf : LB fun s ↦ ψa ψ₀ u s * x - ψa ψ₀ u s * z u s * y := by
      have := (k0.mul (.of_continuous (continuous_const (y := x)))).add
          (k1.mul (.of_continuous (continuous_const (y := -y))))
      convert this using 2
      ring
    have key := integral_primitive_mul kf.int a b
    have pu : ∀ s, ∫ t in a..s, (ψa ψ₀ u t * x - ψa ψ₀ u t * z u t * y) =
        pa a ψ₀ u 0 s * x + pa a ψ₀ u 1 s * y := fun s ↦ by
      rw [intervalIntegral.integral_sub ((k0.int _ _).mul_const _) ((k1.int _ _).mul_const _),
        intervalIntegral.integral_mul_const, intervalIntegral.integral_mul_const, pa, pa,
        ite_eq_left rfl, ite_eq_right one_ne_zero]
      ring
    have hb : ∀ f g : ℝ → ℝ, pr a b f g b = ∫ s in a..b, f s :=
      fun f g ↦ by rw [pr, integral_same, add_zero]
    have ka := fun k ↦ (f_da (a := a) (ψ₀ := ψ₀) H k).lb u
    simp only [pu] at key
    rw [hh]
    simp only [I₀, I₁, hb]
    have e0 : ∫ s in a..b, da a ψ₀ u none s = pa a ψ₀ u 0 b := rfl
    have e1 : -∫ s in a..b, da a ψ₀ u none s * z u s = pa a ψ₀ u 1 b := rfl
    rw [e0, e1, ← key]
    have e : ∫ s in a..b,
        2 * (pa a ψ₀ u 0 s * x + pa a ψ₀ u 1 s * y) * (ψa ψ₀ u s * x - ψa ψ₀ u s * z u s * y) =
        ∫ s in a..b, (((da a ψ₀ u (some 0) s * x ^ 2 - da a ψ₀ u (some 0) s * z u s * (x * y)) +
        da a ψ₀ u (some 1) s * (x * y)) - da a ψ₀ u (some 1) s * z u s * y ^ 2) := by
      refine integral_congr fun s _ ↦ ?_
      simp only [da]
      ring
    have j0 := fun k t ↦ ((ka k).int a b).mul_const t
    have j1 := fun k t ↦ (((ka k).mul kz).int a b).mul_const t
    rw [e, intervalIntegral.integral_sub (((j0 _ _).sub (j1 _ _)).add (j0 _ _)) (j1 _ _),
      intervalIntegral.integral_add ((j0 _ _).sub (j1 _ _)) (j0 _ _),
      intervalIntegral.integral_sub (j0 _ _) (j1 _ _)]
    simp only [intervalIntegral.integral_mul_const]
    ring
  have h3 : h v = h b :=
    is_const_of_deriv_eq_zero (fun v ↦ (h1 v).differentiableAt) (fun v ↦ (h1 v).deriv) v b
  rw [h2, hh] at h3
  exact sub_eq_zero.1 h3

/-! ### The piece agrees with the strip between the knots -/

/-- The strip has the constant density `c` between `b` and `v`. -/
def Same (b c : ℝ) (ψ₀ : ℝ → ℝ) (v : ℝ) : Prop := ∀ᵐ s, s ∈ uIoc b v → ψ₀ s = c

lemma Same.mono {v s : ℝ} (h : Same b c ψ₀ v) (hs : s ∈ uIoc b v) : Same b c ψ₀ s := by
  filter_upwards [h] with t ht h'
  refine ht ?_
  rcases mem_uIoc.1 hs with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · rw [uIoc_of_le h1.le] at h'
    exact mem_uIoc.2 (.inl ⟨h'.1, h'.2.trans h2⟩)
  · rw [uIoc_of_ge h2] at h'
    exact mem_uIoc.2 (.inr ⟨h1.trans h'.1, h'.2⟩)

lemma pr_eq {f g : ℝ → ℝ} {v : ℝ} (hf : LB f)
    (h : ∀ᵐ s, s ∈ uIoc b v → f s = g s) : pr a b f g v = ∫ s in a..v, f s := by
  rw [pr, ← integral_congr_ae h, integral_add_adjacent_intervals (hf.int _ _) (hf.int _ _)]

lemma pe_eq (H : LB ψ₀) (u : Pr) (j : Fin 2) {v : ℝ}
    (h : Same b c ψ₀ v) : pe a b c ψ₀ u j v = pa a ψ₀ u j v := by
  have k0 := (f_ψa (ψ₀ := ψ₀) H).lb u
  have k1 := k0.mul (f_z.lb u)
  have e : ∀ᵐ s, s ∈ uIoc b v → ψa ψ₀ u s = ψe c u s := by
    filter_upwards [h] with s hs h'
    rw [ψa, ψe, ψ, hs h']
  rw [pe, pa, pr_eq k0 e, pr_eq k1 (by filter_upwards [e] with s hs h' using by rw [hs h'])]

lemma de_eq (H : LB ψ₀) (u : Pr) (k : Option (Fin 2)) {v : ℝ} (h : Same b c ψ₀ v) :
    ∀ᵐ s, s ∈ uIoc b v → da a ψ₀ u k s = de a b c ψ₀ u k s := by
  filter_upwards [h] with s hs h'
  have e : ψa ψ₀ u s = ψe c u s := by rw [ψa, ψe, ψ, hs h']
  rcases k with _ | j
  · exact e
  · simp only [da, de]
    rw [e, pe_eq H u j (h.mono h')]

/-- **The coefficients agree with those of the strip.** -/
theorem I_eq (H : LB ψ₀) (u : Pr) (k : Option (Fin 2)) {v : ℝ} (h : Same b c ψ₀ v) :
    I₀ a b c ψ₀ u k v = ∫ s in a..v, da a ψ₀ u k s ∧ I₁ a b c ψ₀ u k v = -∫ s in a..v,
    da a ψ₀ u k s * z u s ∧ I₂ a b c ψ₀ u k v = -∫ s in a..v, da a ψ₀ u k s * τ u s := by
  have k0 := (f_da (a := a) (ψ₀ := ψ₀) H k).lb u
  have e := de_eq (a := a) H u k h
  refine ⟨pr_eq k0 e, ?_, ?_⟩
  · rw [I₁, pr_eq (k0.mul (f_z.lb u)) (by filter_upwards [e] with s hs h' using by rw [hs h'])]
  · rw [I₂, pr_eq (k0.mul (f_τ.lb u)) (by filter_upwards [e] with s hs h' using by rw [hs h'])]

end Pc

end Confinement
