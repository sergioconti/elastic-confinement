/-
Copyright (c) 2026 Sergio Conti, Francesco Maggi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sergio Conti, Francesco Maggi
-/
import Confinement.Junction.Stable
import Confinement.Junction.Lines
import Confinement.Junction.Profile

/-!
# The strips of a junction as families of exact pairs

[CM], Lemma 6.4 and Lemma 7.1: `Fam` collects the properties of the strip of one side which are used
in the junction. All pieces depend smoothly on a parameter `z`, and for `z = z₀` they are those of
the reference strip. Therefore (H1) holds on each piece of the side of the junction, with a
universal constant (`fam_side`).
-/

open Set Metric Filter Topology
open scoped RealInnerProductSpace ContDiff

namespace Confinement

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)

open GFrame (J inner_two)

namespace Jt

variable {Z : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z] {z₀ : Z}

/-- The strip of one side, with `2 n + 1` teeth of half width `a` and tangent `τ`. The pieces are
numbered along `τ`, and `l k` is the ruling at the left end of the piece `k`. The value of the
vector at the left end is `A`. -/
structure Fam (n : ℕ) (a : ℝ) (τ A : ℝ²) (r : ℝ) (z₀ : Z) (G : ℕ → Z × ℝ² → ℝ) (W : ℕ → Z × ℝ² → ℝ²)
    (l : ℕ → Z → ℝ² × ℝ) : Prop where
  piece : ∀ k ≤ 2 * (2 * n + 1), ∃ U : Set (Z × ℝ²), IsOpen U ∧
    (∀ X ∈ closedBall (0 : ℝ²) r, (z₀, X) ∈ U) ∧ ContDiffOn ℝ ∞ (G k) U ∧ ContDiffOn ℝ ∞ (W k) U ∧
    (∀ z X, (z, X) ∈ U → ∀ d, qs (fun y ↦ G k (z, y)) (comps fun y ↦ W k (z, y)) X d = 0) ∧ ∀ X,
    (z₀, X) ∈ U → G k (z₀, X) = a * (Jp.hh k + Jp.cc k / 2 * (⟪τ, X⟫ / a + (2 * n + 1) - k) ^ 2) ∧
    W k (z₀, X) = A + (a * (k / 12 + (⟪τ, X⟫ / a + (2 * n + 1) - k) ^ 3 / 3)) • τ
  cont : ∀ k ≤ 2 * (2 * n + 1) + 1, ContinuousAt (l k) z₀
  val : ∀ k ≤ 2 * (2 * n + 1) + 1, l k z₀ = (τ, a * (kn (2 * (2 * n + 1)) k - (2 * n + 1)))
  contact : ∀ k < 2 * (2 * n + 1), ∀ᶠ z in 𝓝 z₀, ∀ X ∈ closedBall (0 : ℝ²) r, ⟪(l (k + 1) z).1, X⟫ =
    (l (k + 1) z).2 → G k (z, X) = G (k + 1) (z, X) ∧ W k (z, X) = W (k + 1) (z, X) ∧
    fderiv ℝ (fun y ↦ G k (z, y)) X = fderiv ℝ (fun y ↦ G (k + 1) (z, y)) X ∧
    fderiv ℝ (fun y ↦ W k (z, y)) X = fderiv ℝ (fun y ↦ W (k + 1) (z, y)) X

/-! ### Change of coordinates -/

/-- The linear map `un t`. -/
noncomputable def unL (t : ℝ²) : ℝ² →L[ℝ] ℝ² := (co 0).smulRight t + (co 1).smulRight (J t)

lemma unL_apply (t x : ℝ²) : unL t x = un t x := by simp [unL, un]

/-- Exactness is invariant under linear changes of coordinates. -/
lemma exact_comp {G : ℝ² → ℝ} {W : ℝ² → ℝ²} {t p q : ℝ²} (hG : DifferentiableAt ℝ G (un t q + p))
    (hW : DifferentiableAt ℝ W (un t q + p)) (h : ∀ d, qs G (comps W) (un t q + p) d = 0) (d : ℝ²) :
    qs (fun y ↦ G (un t y + p)) (comps fun y ↦ fr t (W (un t y + p))) q d = 0 := by
  have hT : HasFDerivAt (fun y ↦ un t y + p) (unL t) q := by
    have h1 := ((unL t).hasFDerivAt (x := q)).add_const p
    exact h1.congr_of_eventuallyEq (.of_forall fun y ↦ by simp only [unL_apply])
  have hW' : ∀ j, DifferentiableAt ℝ (comps W j) (un t q + p) :=
    fun j ↦ (EuclideanSpace.proj j : ℝ² →L[ℝ] ℝ).differentiableAt.comp _ hW
  have d0 := (hW' 0).hasFDerivAt.comp q hT
  have d1 := (hW' 1).hasFDerivAt.comp q hT
  have dg := hG.hasFDerivAt.comp q hT
  have e0 : HasFDerivAt (comps (fun y ↦ fr t (W (un t y + p))) 0) _ q :=
    ((d0.const_mul (t 0)).add (d1.const_mul (t 1))).congr_of_eventuallyEq
      (.of_forall fun y ↦ by simp [comps, fr, inner_two])
  have e1 : HasFDerivAt (comps (fun y ↦ fr t (W (un t y + p))) 1) _ q :=
    ((d0.const_mul (-t 1)).add (d1.const_mul (t 0))).congr_of_eventuallyEq
      (.of_forall fun y ↦ by simp [comps, fr, inner_two, J])
  have h' := h (un t d)
  have eg : fderiv ℝ (fun y ↦ G (un t y + p)) q = _ := dg.fderiv
  rw [qs] at h' ⊢
  rw [e0.fderiv, e1.fderiv, eg]
  simp only [add_apply, smul_apply, ContinuousLinearMap.comp_apply, unL_apply, smul_eq_mul]
  have u0 : un t d 0 = t 0 * d 0 - t 1 * d 1 := by simp [un, J]; ring
  have u1 : un t d 1 = t 1 * d 0 + t 0 * d 1 := by simp [un, J]; ring
  rw [u0, u1] at h'
  linear_combination h'

lemma smooth_fr {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {S : Set E}
    {f f' : E → ℝ²} (h : ContDiffOn ℝ ∞ f S) (h' : ContDiffOn ℝ ∞ f' S) :
    ContDiffOn ℝ ∞ (fun x ↦ fr (f x) (f' x)) S ∧ ContDiffOn ℝ ∞ (fun x ↦ un (f x) (f' x)) S := by
  have c : ∀ {f : E → ℝ²}, ContDiffOn ℝ ∞ f S → ∀ j : Fin 2, ContDiffOn ℝ ∞ (fun x ↦ f x j) S :=
    fun h j ↦ (EuclideanSpace.proj j : ℝ² →L[ℝ] ℝ).contDiff.comp_contDiffOn h
  constructor <;> refine contDiffOn_euclidean.2 (Fin.forall_fin_two.2 ⟨?_, ?_⟩)
  · exact (((c h 0).mul (c h' 0)).add ((c h 1).mul (c h' 1))).congr
      fun x _ ↦ by simp [fr, inner_two]
  · exact (((c h 1).neg.mul (c h' 0)).add ((c h 0).mul (c h' 1))).congr
      fun x _ ↦ by simp [fr, inner_two, J]
  · exact (((c h' 0).mul (c h 0)).add ((c h' 1).mul (c h 1).neg)).congr fun x _ ↦ by simp [un, J]
  · exact (((c h' 0).mul (c h 1)).add ((c h' 1).mul (c h 0))).congr fun x _ ↦ by simp [un, J]

/-- The derivative of the reference vector. -/
lemma ref_vec {v : ℝ² → ℝ²} {q : ℝ²} {B : ℝ²} {a δ c : ℝ} (ha : 0 < a)
    (h : ∀ᶠ y in 𝓝 q, v y = B + (a * (c + (y 0 / a + δ) ^ 3 / 3)) • e 0) :
    ‖fderiv ℝ v q‖ ≤ (q 0 / a + δ) ^ 2 := by
  have hx := hasFDerivAt_co 0 q
  have h1 : HasFDerivAt (fun y : ℝ² ↦ B + (a * (c + (y 0 / a + δ) ^ 3 / 3)) • (e 0 : ℝ²))
      (((q 0 / a + δ) ^ 2 • co 0 : ℝ² →L[ℝ] ℝ).smulRight (e 0)) q := by
    have h2 := ((((((hx.mul_const a⁻¹).add_const δ).pow 3).mul_const (3 : ℝ)⁻¹).const_add
        c).const_mul a).smul_const (e 0 : ℝ²) |>.const_add B
    refine (h2.congr_fderiv ?_).congr_of_eventuallyEq
      (.of_forall fun y ↦ by simp only [div_eq_mul_inv])
    ext d j
    simp
    field_simp
  rw [Filter.EventuallyEq.fderiv_eq h, h1.fderiv, ContinuousLinearMap.norm_smulRight_apply,
    show ‖(e 0 : ℝ²)‖ = 1 by simp [e], mul_one, norm_smul, Real.norm_of_nonneg (sq_nonneg _)]
  exact mul_le_of_le_one_right (sq_nonneg _) (norm_co_le 0)

/-- **(H1) on a piece of a side**, with a universal constant. -/
theorem fam_side {n : ℕ} {a : ℝ} {τ A : ℝ²} {r : ℝ} {G : ℕ → Z × ℝ² → ℝ}
    {W : ℕ → Z × ℝ² → ℝ²} {l : ℕ → Z → ℝ² × ℝ} (F : Fam n a τ A r z₀ G W l)
    (hτ : ‖τ‖ = 1) (a1 : 1 / 2 ≤ a) (a2 : a ≤ 2) {k : ℕ} (hk : k ≤ 2 * (2 * n + 1))
    {p t : Z → ℝ²} (hp : ContinuousAt p z₀) (ht : ContinuousAt t z₀)
    (ht0 : t z₀ = τ) (hp0 : ⟪τ, p z₀⟫ = a * (kn (2 * (2 * n + 1)) k - (2 * n + 1)))
    (hr : ∀ q ∈ closedBall (0 : ℝ²) 4, un τ q + p z₀ ∈ closedBall 0 r) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ z in 𝓝 z₀, ∀ ℓ, sideN 100 ℓ ⊆ closedBall 0 4 → ∃ κ μ : ℝ → ℝ,
    Side 100 ℓ (fun q ↦ G k (z, un (t z) q + p z)) (fun q ↦ fr (t z) (W k (z, un (t z) q + p z))) κ
    μ ∧ ∀ x ∈ Ioo (-(1 / 100 : ℝ)) (ℓ + 1 / 100), |κ x - Jp.cc k / a| ≤ ε ∧ |μ x| ≤ ε := by
  have a0 : 0 < a := by linarith
  obtain ⟨U, oU, mU, sG, sW, hE, hR⟩ := F.piece k hk
  obtain ⟨Θ, hΘ⟩ :
      ∃ Θ : (Z × ℝ² × ℝ²) × ℝ² → Z × ℝ², Θ = fun x ↦ (x.1.1, un x.1.2.2 x.2 + x.1.2.1) := ⟨_, rfl⟩
  have cun : ContDiff ℝ ∞ fun x : (Z × ℝ² × ℝ²) × ℝ² ↦ un x.1.2.2 x.2 :=
    contDiffOn_univ.1 (smooth_fr (S := univ) (f :=
      fun x : (Z × ℝ² × ℝ²) × ℝ² ↦ x.1.2.2) (f' := fun x ↦ x.2) (by fun_prop) (by fun_prop)).2
  have cΘ : ContDiff ℝ ∞ Θ := by
    rw [hΘ]
    exact (contDiff_fst.comp contDiff_fst).prodMk (cun.add (by fun_prop))
  obtain ⟨U', hU'⟩ : ∃ U', U' = Θ ⁻¹' U := ⟨_, rfl⟩
  have oU' : IsOpen U' := by rw [hU']; exact oU.preimage cΘ.continuous
  have sG' : ContDiffOn ℝ ∞ (fun x ↦ G k (Θ x)) U' :=
    sG.comp cΘ.contDiffOn (by rw [hU']; exact fun x h ↦ h)
  have sW' : ContDiffOn ℝ ∞ (fun x ↦ fr x.1.2.2 (W k (Θ x))) U' :=
    (smooth_fr (f := fun x : (Z × ℝ² × ℝ²) × ℝ² ↦ x.1.2.2) (by fun_prop)
      (sW.comp cΘ.contDiffOn (by rw [hU']; exact fun x h ↦ h))).1
  -- the shift of the variable
  obtain ⟨δ, hδ⟩ : ∃ δ, δ = kn (2 * (2 * n + 1)) k - k := ⟨_, rfl⟩
  have hδ1 : |δ| ≤ 1 / 2 := by rw [hδ]; exact (kn_spec (by omega) hk).1
  have hx : ∀ q, ⟪τ, un τ q + p z₀⟫ / a + (2 * n + 1) - k = q 0 / a + δ := fun q ↦ by
    have h1 : ⟪τ, un τ q⟫ = q 0 := by
      have := congrArg (fun z : ℝ² ↦ z 0) (fr_un hτ q)
      simpa [fr] using this
    rw [inner_add_right, h1, hp0, hδ]
    field_simp
    ring
  have mB : ∀ q ∈ closedBall (0 : ℝ²) 4, (((z₀, p z₀, τ) : Z × ℝ² × ℝ²), q) ∈ U' := fun q hq ↦ by
    rw [hU', hΘ]
    exact mU _ (hr q hq)
  have hc : |Jp.cc k / a| = 1 / a := by rw [abs_div, Jp.cc_abs, abs_of_pos a0]
  have i1 : 1 / a ≤ 2 := by rw [div_le_iff₀ a0]; linarith
  have i2 : 1 / 2 ≤ 1 / a := one_div_le_one_div_of_le a0 a2
  have hq0 : ∀ q ∈ closedBall (0 : ℝ²) 4, |q 0 / a| ≤ 8 := fun q hq ↦ by
    have h1 := (abs_coord_le q 0).trans (mem_closedBall_zero_iff.1 hq)
    rw [div_eq_mul_one_div, abs_mul, abs_of_pos (by positivity : 0 < 1 / a)]
    calc |q 0| * (1 / a) ≤ 4 * 2 := by gcongr
      _ = 8 := by norm_num
  have key := Stab.side_stable (z₀ := ((z₀, p z₀, τ) : Z × ℝ² × ℝ²)) oU' sG' sW' mB
      (fun z q hq d ↦ ?_) (α := a * Jp.hh k + a * Jp.cc k * δ ^ 2 / 2) (β := Jp.cc k * δ)
      (c := Jp.cc k / a) (M := 100) (by norm_num) (fun q hq ↦ ?_) (fun q hq ↦ ?_) (fun q hq ↦ ?_)
      (by rw [hc]; linarith) (by rw [hc]; linarith) hε
  · have hT : Tendsto (fun z ↦ ((z, p z, t z) : Z × ℝ² × ℝ²)) (𝓝 z₀) (𝓝 (z₀, p z₀, τ)) := by
      rw [← ht0]
      exact continuousAt_id.prodMk (hp.prodMk ht)
    have := hT.eventually key
    rw [hΘ] at this
    exact this
  · rw [hU', hΘ] at hq
    have h1 : (z.1, un z.2.2 q + z.2.1) ∈ U := hq
    rw [hΘ]
    exact exact_comp (t := z.2.2) (p := z.2.1) (G := fun y ↦ G k (z.1, y))
        (W := fun y ↦ W k (z.1, y)) ((Stab.smooth_right oU sG h1).differentiableAt (by simp))
        ((Stab.smooth_right oU sW h1).differentiableAt (by simp)) (hE _ _ h1) d
  · filter_upwards [Stab.ev oU' (mB q hq)] with y hy
    rw [hU', hΘ] at hy
    rw [hΘ]
    simp only
    rw [(hR _ hy).1, hx]
    field_simp
    ring
  · have h1 := hq0 q hq
    have : Jp.cc k * δ + Jp.cc k / a * q 0 = Jp.cc k * (q 0 / a + δ) := by ring
    rw [this, abs_mul, Jp.cc_abs, one_mul]
    linarith [abs_add_le (q 0 / a) δ]
  · have h1 : ∀ᶠ y in 𝓝 q, fr τ (W k (Θ ((z₀, p z₀, τ), y))) =
        fr τ A + (a * (k / 12 + (y 0 / a + δ) ^ 3 / 3)) • e 0 := by
      filter_upwards [Stab.ev oU' (mB q hq)] with y hy
      rw [hU', hΘ] at hy
      rw [hΘ]
      simp only
      rw [(hR _ hy).2, hx, fr_add, fr_smul]
      have h2 := unit_two hτ
      have h3 : fr τ τ = e 0 := by
        ext j
        revert j
        refine Fin.forall_fin_two.2 ⟨?_, ?_⟩ <;>
          simp only [fr, inner_two, J, e, Matrix.cons_val_zero, Matrix.cons_val_one]
        · rw [h2]; simp
        · simp; ring
      rw [h3]
    refine (ref_vec a0 h1).trans_lt ?_
    have h3 := abs_add_le (q 0 / a) δ
    have h4 := hq0 q hq
    rw [← sq_abs]
    calc |q 0 / a + δ| ^ 2 ≤ (8 + 1 / 2) ^ 2 := by gcongr; linarith
      _ < 100 := by norm_num

end Jt

end Confinement
