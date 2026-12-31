/-
Copyright (c) 2026 Sergio Conti, Francesco Maggi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sergio Conti, Francesco Maggi
-/
import Confinement.Filling.Expand

/-!
# The scalar of an exact pair is developable

[CM], (2.4) and Lemma 7.1 (H1): the determinant of the Hessian of the scalar is zero.
-/

open Set Metric Filter Topology

namespace Confinement

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)

variable {g : ℝ² → ℝ} {V : ℝ² → ℝ²} {q : ℝ²}

/-- **The Hessian of the scalar has rank one.** -/
theorem exact_det (hg : ContDiffAt ℝ 3 g q) (hV : ContDiffAt ℝ 3 V q)
    (hE : ∀ᶠ y in 𝓝 q, ∀ d, qs g (comps V) y d = 0) : fderiv ℝ (fderiv ℝ g) q (e 0) (e 0) *
    fderiv ℝ (fderiv ℝ g) q (e 1) (e 1) = fderiv ℝ (fderiv ℝ g) q (e 0) (e 1) ^ 2 := by
  have h3 : (3 : WithTop ℕ∞) ≠ ⊤ := by decide
  have h3' : (3 : WithTop ℕ∞) ≠ ((⊤ : ℕ∞) : WithTop ℕ∞) := by decide
  have h23 : (2 : WithTop ℕ∞) ≤ 3 := by norm_num
  have hW : ContDiffAt ℝ 3 (comps V 0) q :=
    (EuclideanSpace.proj 0 : ℝ² →L[ℝ] ℝ).contDiff.contDiffAt.comp q hV
  have hev : ∀ᶠ y in 𝓝 q, ∀ u v, fderiv ℝ (fderiv ℝ (comps V 0)) y u v =
      2 * fderiv ℝ g y (e 0) * fderiv ℝ (fderiv ℝ g) y u v := by
    filter_upwards [hg.eventually h3', hV.eventually h3', hE.eventually_nhds] with y h1 h2 h4 u v
    exact exact_hess (h1.of_le h23) (h2.of_le h23) h4 0 u v
  have sg : ∀ u v, fderiv ℝ (fderiv ℝ g) q u v = fderiv ℝ (fderiv ℝ g) q v u := fun u v ↦
    ((hg.of_le h23).isSymmSndFDerivAt (by simp)).eq u v
  have cg : ContDiffAt ℝ 2 (fderiv ℝ g) q := hg.fderiv_right (by norm_num)
  have cW : ContDiffAt ℝ 2 (fderiv ℝ (comps V 0)) q := hW.fderiv_right (by norm_num)
  have dg : HasFDerivAt (fderiv ℝ g) (fderiv ℝ (fderiv ℝ g) q) q :=
    (cg.differentiableAt (by simp)).hasFDerivAt
  have d2g : HasFDerivAt (fderiv ℝ (fderiv ℝ g)) (fderiv ℝ (fderiv ℝ (fderiv ℝ g)) q) q :=
    ((cg.fderiv_right (m := 1) (by norm_num)).differentiableAt (by simp)).hasFDerivAt
  have d2W : HasFDerivAt (fderiv ℝ (fderiv ℝ (comps V 0)))
      (fderiv ℝ (fderiv ℝ (fderiv ℝ (comps V 0))) q) q :=
    ((cW.fderiv_right (m := 1) (by norm_num)).differentiableAt (by simp)).hasFDerivAt
  have key : ∀ w u v : ℝ², fderiv ℝ (fderiv ℝ (fderiv ℝ (comps V 0))) q w u v =
      2 * fderiv ℝ (fderiv ℝ g) q w (e 0) * fderiv ℝ (fderiv ℝ g) q u v +
        2 * fderiv ℝ g q (e 0) * fderiv ℝ (fderiv ℝ (fderiv ℝ g)) q w u v := fun w u v ↦ by
    have h1 := (d2W.clm_apply (hasFDerivAt_const u q)).clm_apply (hasFDerivAt_const v q)
    have h2 := ((dg.clm_apply (hasFDerivAt_const (e 0 : ℝ²) q)).const_mul 2).mul
      ((d2g.clm_apply (hasFDerivAt_const u q)).clm_apply (hasFDerivAt_const v q))
    have h4 := congrArg (fun T : ℝ² →L[ℝ] ℝ ↦ T w)
        (h1.unique (h2.congr_of_eventuallyEq (hev.mono fun y hy ↦ hy u v)))
    simp at h4
    linarith
  have s1 := (cW.isSymmSndFDerivAt (by simp)).eq (e 0) (e 1)
  have s2 := (cg.isSymmSndFDerivAt (by simp)).eq (e 0) (e 1)
  have k1 := key (e 0) (e 1) (e 1)
  have k2 := key (e 1) (e 0) (e 1)
  rw [s1, s2] at k1
  have := sg (e 1) (e 0)
  rw [this] at k2
  linarith

/-- The form of the Hessian. -/
theorem exact_rank (hg : ContDiffAt ℝ 3 g q) (hV : ContDiffAt ℝ 3 V q)
    (hE : ∀ᶠ y in 𝓝 q, ∀ d, qs g (comps V) y d = 0) (h0 : fderiv ℝ (fderiv ℝ g) q (e 0) (e 0) ≠ 0)
    (u v : ℝ²) : fderiv ℝ (fderiv ℝ g) q u v = fderiv ℝ (fderiv ℝ g) q (e 0) (e 0) *
    (u 0 + fderiv ℝ (fderiv ℝ g) q (e 0) (e 1) / fderiv ℝ (fderiv ℝ g) q (e 0) (e 0) * u 1) *
    (v 0 + fderiv ℝ (fderiv ℝ g) q (e 0) (e 1) / fderiv ℝ (fderiv ℝ g) q (e 0) (e 0) * v 1) := by
  have hd := exact_det hg hV hE
  have sg :=
    ((hg.of_le (by norm_num : (2 : WithTop ℕ∞) ≤ 3)).isSymmSndFDerivAt (by simp)).eq (e 1) (e 0)
  have hu : u = u 0 • (e 0 : ℝ²) + u 1 • e 1 := by ext j; fin_cases j <;> simp [e]
  have hv : v = v 0 • (e 0 : ℝ²) + v 1 • e 1 := by ext j; fin_cases j <;> simp [e]
  obtain ⟨T, hT⟩ : ∃ T, T = fderiv ℝ (fderiv ℝ g) q := ⟨_, rfl⟩
  rw [← hT] at hd sg h0 ⊢
  have h1 : T u v = u 0 * v 0 * T (e 0) (e 0) + (u 0 * v 1 + u 1 * v 0) * T (e 0) (e 1) +
      u 1 * v 1 * T (e 1) (e 1) := by
    conv_lhs => rw [hu, hv]
    simp only [map_add, map_smul, add_apply, smul_apply, smul_eq_mul, sg]
    ring
  rw [h1]
  field_simp
  linear_combination u 1 * v 1 * hd

end Confinement
