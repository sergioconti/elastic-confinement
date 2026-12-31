/-
Copyright (c) 2026 Sergio Conti, Francesco Maggi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sergio Conti, Francesco Maggi
-/
import Confinement.Strips.WingPair
import Confinement.Strips.Change

/-!
# The wings: second derivatives and exactness

[CM], Sections 6.1 and 6.4. Between the cap and a site the width `ξ` is linear. There the pair is
exact, and its second derivatives are bounded by `C / ξ`, i.e., by a constant divided by `ε` times
the distance to the site (`Th.wing_jet`, `Th.wing_exact`). Both properties are preserved by the
change of coordinates (6.10) (`Chg.transfer`).
-/

open Set Filter Topology

namespace Confinement

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)

open Lift

/-! ### Local Lipschitz bounds at a point of the line -/

/-- The function `f` is Lipschitz at `t` with constant `m`. -/
def LL (m : ℝ) (f : ℝ → ℝ) (t : ℝ) : Prop := ∀ᶠ x in 𝓝 t, |f x - f t| ≤ m * |x - t|

section LL

variable {m m' : ℝ} {f g : ℝ → ℝ} {t : ℝ}

lemma LL.mono (h : LL m f t) (hm : m ≤ m') : LL m' f t :=
  Filter.Eventually.mono h fun x hx ↦ hx.trans (by gcongr)

lemma LL.add (h : LL m f t) (h' : LL m' g t) : LL (m + m') (fun x ↦ f x + g x) t := by
  filter_upwards [h, h'] with x h1 h2
  rw [show f x + g x - (f t + g t) = (f x - f t) + (g x - g t) by ring, add_mul]
  exact (abs_add_le _ _).trans (add_le_add h1 h2)

lemma LL.cmul (h : LL m f t) (c : ℝ) : LL (|c| * m) (fun x ↦ c * f x) t := by
  filter_upwards [h] with x h1
  rw [← mul_sub, abs_mul, mul_assoc]
  gcongr

lemma LL.mul (h : LL m f t) (h' : LL m' g t) (hm : 0 ≤ m) {a b : ℝ} (ha : |f t| ≤ a)
    (hb : |g t| ≤ b) : LL ((a + m) * m' + b * m) (fun x ↦ f x * g x) t := by
  have h1 : ∀ᶠ x in 𝓝 t, |x - t| < 1 := by
    have : ContinuousAt (fun x ↦ |x - t|) t := by fun_prop
    exact this.eventually_lt continuousAt_const (by simp)
  filter_upwards [h, h', h1] with x h2 h3 h4
  have e : f x * g x - f t * g t = f x * (g x - g t) + g t * (f x - f t) := by ring
  have h5 : |f x| ≤ a + m := by
    have : |f x| ≤ |f t| + |f x - f t| := by simpa using abs_add_le (f t) (f x - f t)
    have : m * |x - t| ≤ m * 1 := by gcongr
    linarith
  rw [e, add_mul, mul_assoc, mul_assoc]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, abs_mul]
  exact add_le_add (mul_le_mul h5 h3 (abs_nonneg _) ((abs_nonneg _).trans h5))
    (mul_le_mul hb h2 (abs_nonneg _) ((abs_nonneg _).trans hb))

lemma ll_id : LL 1 (fun x ↦ x) t := .of_forall fun x ↦ by rw [one_mul]

end LL

/-! ### The second derivatives of a homogeneous function -/

/-- **The cone away from its tip.** If `m = 0` for `|t| > 1`, the bound is uniform. -/
theorem cone_jet {ξ B b : ℝ → ℝ} {β s S L m : ℝ} {q : ℝ²}
    (hB : ∀ t, HasDerivAt B (b t) t) (hout : ∀ t, 1 ≤ |t| → B t = β * |t|) (hs : |s| ≤ S)
    (hξ : ∀ᶠ x in 𝓝 (q 0), ξ x = ξ (q 0) + s * (x - q 0)) (h0 : 0 < ξ (q 0)) (hm : 0 ≤ m)
    (h1 : LL m b (q 1 / ξ (q 0))) (h2 : LL m (fun t ↦ B t - t * b t) (q 1 / ξ (q 0)))
    (hL : m * (2 + S * |q 1 / ξ (q 0)|) ≤ L) : (∀ᶠ z in 𝓝 q, DifferentiableAt ℝ (wcone ξ B β) z) ∧
    Lp ((S + 1) * L / ξ (q 0)) (fderiv ℝ (wcone ξ B β)) q := by
  have hS : 0 ≤ S := (abs_nonneg _).trans hs
  have hd : ∀ᶠ x in 𝓝 (q 0), HasDerivAt ξ s x ∧ 0 < ξ x := by
    have hc : ContinuousAt ξ (q 0) := by
      have : ContinuousAt (fun x ↦ ξ (q 0) + s * (x - q 0)) (q 0) := by fun_prop
      exact this.congr (hξ.mono fun x hx ↦ hx.symm)
    filter_upwards [hξ.eventually_nhds, continuousAt_const.eventually_lt hc h0] with x hx hx0
    have h3 : HasDerivAt (fun y ↦ ξ (q 0) + s * (y - q 0)) s x := by
      simpa using (((hasDerivAt_id' x).sub_const (q 0)).const_mul s).const_add (ξ (q 0))
    exact ⟨h3.congr_of_eventuallyEq hx, hx0⟩
  have c0 : ContinuousAt (fun z : ℝ² ↦ z 0) q := (co 0).continuous.continuousAt
  have hev := c0.eventually hd
  have hdd : ∀ᶠ z in 𝓝 q, HasFDerivAt (wcone ξ B β) ((s * (B (z 1 / ξ (z 0)) -
      z 1 / ξ (z 0) * b (z 1 / ξ (z 0)))) • co 0 + (b (z 1 / ξ (z 0))) • co 1) z := by
    filter_upwards [hev.eventually_nhds] with z hz
    obtain ⟨k1, k2⟩ := hz.self_of_nhds
    have k3 := Fold.hasFDerivAt_H (d := 1) (ξ := ξ) (ξ₁ := fun _ ↦ s) k2.ne' k1 (hB (z 1 / ξ (z 0)))
    refine (k3.congr_of_eventuallyEq (hz.mono fun w hw ↦ by
        rw [wcone_in hout hw.2, Fold.H, Fold.τ, one_mul])).congr_fderiv ?_
    rw [one_mul, one_mul]
    rfl
  refine ⟨hdd.mono fun z hz ↦ hz.differentiableAt, ?_⟩
  -- the quotient
  obtain ⟨k1, k2⟩ := hd.self_of_nhds
  have hτ : Lp ((1 + S * |q 1 / ξ (q 0)|) / ξ (q 0) + 1 / ξ (q 0)) (Fold.τ ξ) q := by
    refine lp_of_hasFDerivAt (Fold.hasFDerivAt_τ (ξ₁ := fun _ ↦ s) h0.ne' k1) (by positivity) ?_
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v ↦ ?_
    have v0 : |v 0| ≤ ‖v‖ := by simpa using PiLp.norm_apply_le v 0
    have v1 : |v 1| ≤ ‖v‖ := by simpa using PiLp.norm_apply_le v 1
    have e : ((1 / ξ (q 0)) • co 1 - (Fold.τ ξ q * s / ξ (q 0)) • co 0 : ℝ² →L[ℝ] ℝ) v =
        (v 1 - q 1 / ξ (q 0) * s * v 0) / ξ (q 0) := by
      simp [Fold.τ]
      ring
    rw [e, Real.norm_eq_abs, abs_div, abs_of_pos h0, show (1 + S * |q 1 / ξ (q 0)|) /
      ξ (q 0) * ‖v‖ = ((1 + S * |q 1 / ξ (q 0)|) * ‖v‖) / ξ (q 0) by ring]
    refine div_le_div_of_nonneg_right ?_ h0.le
    refine (abs_sub _ _).trans ?_
    rw [abs_mul, abs_mul]
    calc _ ≤ ‖v‖ + |q 1 / ξ (q 0)| * S * ‖v‖ := by gcongr
      _ = _ := by ring
  have hτ' : Lp ((2 + S * |q 1 / ξ (q 0)|) / ξ (q 0)) (Fold.τ ξ) q := hτ.mono (le_of_eq (by ring))
  have g1 : Lp (m * ((2 + S * |q 1 / ξ (q 0)|) / ξ (q 0))) (fun z ↦ b (Fold.τ ξ z)) q :=
    hτ'.comp_lip hm h1
  have g2 : Lp (m * ((2 + S * |q 1 / ξ (q 0)|) / ξ (q 0)))
      (fun z ↦ B (Fold.τ ξ z) - Fold.τ ξ z * b (Fold.τ ξ z)) q :=
    hτ'.comp_lip (φ := fun t ↦ B t - t * b t) hm h2
  have hL' : m * ((2 + S * |q 1 / ξ (q 0)|) / ξ (q 0)) ≤ L / ξ (q 0) := by
    rw [← mul_div_assoc]
    gcongr
  have hL0 : 0 ≤ L / ξ (q 0) :=
    (by positivity : 0 ≤ m * ((2 + S * |q 1 / ξ (q 0)|) / ξ (q 0))).trans hL'
  refine Lp.congr (f := fun z ↦ ((s * (B (Fold.τ ξ z) - Fold.τ ξ z * b (Fold.τ ξ z))) • co 0 +
      (b (Fold.τ ξ z)) • co 1 : ℝ² →L[ℝ] ℝ)) ?_ (hdd.mono fun z hz ↦ hz.fderiv)
  filter_upwards [g1.mono hL', g2.mono hL'] with z hz1 hz2
  rw [Real.norm_eq_abs] at hz1 hz2
  have hn := norm_nonneg (z - q)
  have hn' : 0 ≤ (S + 1) * L / ξ (q 0) * ‖z - q‖ := by
    rw [mul_div_assoc]
    positivity
  refine ContinuousLinearMap.opNorm_le_bound _ hn' fun v ↦ ?_
  have v0 : |v 0| ≤ ‖v‖ := by simpa using PiLp.norm_apply_le v 0
  have v1 : |v 1| ≤ ‖v‖ := by simpa using PiLp.norm_apply_le v 1
  obtain ⟨f1, hf1⟩ : ∃ f1, f1 = (B (Fold.τ ξ z) - Fold.τ ξ z * b (Fold.τ ξ z)) -
      (B (Fold.τ ξ q) - Fold.τ ξ q * b (Fold.τ ξ q)) := ⟨_, rfl⟩
  obtain ⟨f2, hf2⟩ : ∃ f2, f2 = b (Fold.τ ξ z) - b (Fold.τ ξ q) := ⟨_, rfl⟩
  rw [← hf2] at hz1
  rw [← hf1] at hz2
  have e : (((s * (B (Fold.τ ξ z) - Fold.τ ξ z * b (Fold.τ ξ z))) • co 0 + (b (Fold.τ ξ z)) • co 1 :
      ℝ² →L[ℝ] ℝ) - ((s * (B (Fold.τ ξ q) - Fold.τ ξ q * b (Fold.τ ξ q))) • co 0 +
      (b (Fold.τ ξ q)) • co 1)) v = s * f1 * v 0 + f2 * v 1 := by
    rw [hf1, hf2]
    simp
    ring
  rw [e, Real.norm_eq_abs]
  calc |s * f1 * v 0 + f2 * v 1| ≤ |s| * |f1| * |v 0| + |f2| * |v 1| := by
        refine (abs_add_le _ _).trans ?_
        rw [abs_mul, abs_mul, abs_mul]
    _ ≤ S * (L / ξ (q 0) * ‖z - q‖) * ‖v‖ + L / ξ (q 0) * ‖z - q‖ * ‖v‖ := by gcongr
    _ = _ := by ring

/-! ### A change of gauge -/

/-- Adding an affine function and the corresponding vector does not change the defect. -/
lemma qs_affine {G : ℝ² → ℝ} {Z : Fin 2 → ℝ² → ℝ} {y : ℝ²} (hG : DifferentiableAt ℝ G y)
    (hZ : ∀ j, DifferentiableAt ℝ (Z j) y) (a₀ a₁ a' c₀ c₁ m₀₀ m₀₁ m₁₀ m₁₁ : ℝ)
    (h0 : m₀₀ = a₀ ^ 2) (h1 : m₁₁ = a₁ ^ 2) (h2 : m₀₁ + m₁₀ = 2 * a₀ * a₁) (d : ℝ²) :
    qs (fun z ↦ G z + (a₀ * z 0 + a₁ * z 1 + a')) (fun j z ↦ if j = 0 then Z 0 z + 2 * a₀ * G z +
    (m₀₀ * z 0 + m₀₁ * z 1 + c₀) else Z 1 z + 2 * a₁ * G z + (m₁₀ * z 0 + m₁₁ * z 1 + c₁)) y d =
    qs G Z y d := by
  have l : ∀ a b c : ℝ, HasFDerivAt (fun z : ℝ² ↦ a * z 0 + b * z 1 + c)
      (a • co 0 + b • co 1 : ℝ² →L[ℝ] ℝ) y := fun a b c ↦
      (((hasFDerivAt_co 0 y).const_mul a).add ((hasFDerivAt_co 1 y).const_mul b)).add_const c
  have e1 := (hG.hasFDerivAt.add (l a₀ a₁ a')).fderiv
  have e2 :=
    (((hZ 0).hasFDerivAt.add (hG.hasFDerivAt.const_mul (2 * a₀))).add (l m₀₀ m₀₁ c₀)).fderiv
  have e3 :=
    (((hZ 1).hasFDerivAt.add (hG.hasFDerivAt.const_mul (2 * a₁))).add (l m₁₀ m₁₁ c₁)).fderiv
  rw [qs, qs]
  simp only [ite_true, one_ne_zero, ite_false]
  erw [e1, e2, e3]
  simp
  subst h0 h1
  linear_combination (d 0 * d 1) * h2

namespace Th

variable {k : Cst} {T : Th k}

/-- **The second derivatives of the crease** between the cap and the sites. -/
theorem k_jet (k : Cst) : ∃ C : ℝ, 0 ≤ C ∧ ∀ T : Th k, T.ε ≤ 1 → ∀ q : ℝ², T.w₀ / 4 < |q 0| → 0 <
    T.ξ (q 0) → ((∀ᶠ z in 𝓝 q, DifferentiableAt ℝ T.k₀ z) ∧ Lp (C / T.ξ (q 0)) (fderiv ℝ T.k₀) q) ∧
    ((∀ᶠ z in 𝓝 q, DifferentiableAt ℝ T.k₁ z) ∧ Lp (C / T.ξ (q 0)) (fderiv ℝ T.k₁) q) ∧
    ∀ j, ∀ᶠ z in 𝓝 q, DifferentiableAt ℝ (T.kZ T.d j) z := by
  have hK := k.hK
  have hΛ := k.hΛ
  have hK0 : 0 ≤ k.K := by linarith
  have hK2 : 0 ≤ k.K ^ 2 := by positivity
  -- one constant for all functions of one variable
  obtain ⟨m, hm⟩ : ∃ m, m = 1000 * (k.K + 1) ^ 4 := ⟨_, rfl⟩
  have hm0 : 0 ≤ m := by rw [hm]; positivity
  refine ⟨(k.Λ + 1) * (m * (2 + k.Λ)), by positivity, fun T hε q hq h0 ↦ ?_⟩
  obtain ⟨s, hs, h1, h2⟩ := T.ξ_near hq
  have hs' : |s| ≤ k.Λ := hs.trans (mul_le_of_le_one_left (by linarith) hε)
  obtain ⟨t, ht⟩ : ∃ t, t = q 1 / T.ξ (q 0) := ⟨_, rfl⟩
  have hD1 : ∀ t, HasDerivAt (Fold.Dp T.A T.Ψ) (2 * (T.A t * T.A₁ t) +
      ((-2) * t + ((-1) * T.Ψ t + (-1) * (t * (T.A₁ t * T.A₁ t + -1))))) t := fun t ↦ by
    refine ((((T.P.deriv t).pow 2).sub (hasDerivAt_pow 2 _)).sub
      ((hasDerivAt_id _).mul (T.P.derivΨ t))).congr_deriv ?_
    simp
    ring
  -- outside of the crease the functions are piecewise linear
  have far : ∀ {B b : ℝ → ℝ} {β : ℝ}, (∀ t, HasDerivAt B (b t) t) → (∀ t, 1 ≤ |t| → B t = β * |t|) →
      1 < |t| → LL 0 b t ∧ LL 0 (fun t ↦ B t - t * b t) t := fun {B b β} hB hout h ↦ by
      have hc : ∀ᶠ x in 𝓝 t, 1 < |x| ∧ 0 < x * t := by
        have a1 : ContinuousAt (fun x : ℝ ↦ |x|) t := by fun_prop
        have a2 : ContinuousAt (fun x : ℝ ↦ x * t) t := by fun_prop
        have a3 : t ≠ 0 := fun h' ↦ by rw [h', abs_zero] at h; linarith
        exact (continuousAt_const.eventually_lt a1 h).and
          (continuousAt_const.eventually_lt a2 (mul_self_pos.2 a3))
      have key : ∀ x, 1 < |x| → b x = β * SignType.sign x ∧ B x - x * b x = 0 := fun x hx ↦ by
        have a4 : x ≠ 0 := fun h' ↦ by rw [h', abs_zero] at hx; linarith
        have a5 : HasDerivAt (fun y ↦ β * |y|) (β * SignType.sign x) x :=
          (hasDerivAt_abs a4).const_mul β
        have a6 : ∀ᶠ y in 𝓝 x, 1 < |y| := continuousAt_const.eventually_lt (by fun_prop) hx
        have a7 := (hB x).unique (a5.congr_of_eventuallyEq (a6.mono fun y hy ↦ hout y hy.le))
        refine ⟨a7, ?_⟩
        rw [a7, hout x hx.le]
        rcases lt_or_gt_of_ne a4 with h | h
        · rw [abs_of_neg h, sign_neg h]; simp; ring
        · rw [abs_of_pos h, sign_pos h]; simp; ring
      constructor
      · filter_upwards [hc] with x hx
        have e : (SignType.sign x : ℝ) = SignType.sign t := by
          rcases lt_or_gt_of_ne (fun h' ↦ by rw [h', abs_zero] at h; linarith : t ≠ 0) with h' | h'
          · rw [sign_neg h', sign_neg (by nlinarith [hx.2])]
          · rw [sign_pos h', sign_pos (by nlinarith [hx.2])]
        rw [(key x hx.1).1, (key t h).1, e, sub_self, abs_zero, zero_mul]
      · filter_upwards [hc] with x hx
        rw [(key x hx.1).2, (key t h).2, sub_self, abs_zero, zero_mul]
  -- the general conclusion
  have jet : ∀ {B b : ℝ → ℝ} {β : ℝ}, (∀ t, HasDerivAt B (b t) t) → (∀ t, 1 ≤ |t| → B t = β * |t|) →
      (|t| ≤ 1 → LL m b t ∧ LL m (fun t ↦ B t - t * b t) t) →
      (∀ᶠ z in 𝓝 q, DifferentiableAt ℝ (wcone T.ξ B β) z) ∧
      Lp ((k.Λ + 1) * (m * (2 + k.Λ)) / T.ξ (q 0)) (fderiv ℝ (wcone T.ξ B β)) q :=
    fun {B b β} hB hout hin ↦ by
    rcases le_or_gt |t| 1 with h | h
    · obtain ⟨l1, l2⟩ := hin h
      refine cone_jet hB hout hs' h1 h0 hm0 (by rw [← ht]; exact l1) (by rw [← ht]; exact l2) ?_
      rw [← ht]
      gcongr
      exact mul_le_of_le_one_right (by linarith) h
    · obtain ⟨l1, l2⟩ := far hB hout h
      refine cone_jet hB hout hs' h1 h0 le_rfl (by rw [← ht]; exact l1) (by rw [← ht]; exact l2) ?_
      rw [zero_mul]
      positivity
  have conv : ∀ {c : ℝ} {f h : ℝ → ℝ}, LL c f t → (∀ x, h x = f x) → c ≤ m → LL m h t :=
    fun h1 h2 h3 ↦ by
    rw [funext h2]
    exact h1.mono h3
  -- the bounds inside of the crease
  have lA₁ : LL k.K T.A₁ t := .of_forall fun x ↦ lip_A₁ x t
  have inA : |t| ≤ 1 → LL (k.K + 1) T.A t ∧ |T.A t| ≤ k.K ∧ |T.A₁ t| ≤ k.K ∧
      LL (k.K ^ 2 + 2) T.Ψ t ∧ |T.Ψ t| ≤ k.K := fun h ↦ by
    obtain ⟨b1, b2, -, b4⟩ := T.P.bound t h
    refine ⟨ev_deriv (T.P.deriv t) b2 one_pos, b1, b2, ?_, b4⟩
    have b5 : |T.A₁ t ^ 2 - 1| ≤ k.K ^ 2 + 1 := by
      refine (abs_sub _ _).trans ?_
      rw [abs_one, abs_pow]
      gcongr
    exact (ev_deriv (T.P.derivΨ t) b5 one_pos).mono fun x hx ↦ hx.trans (le_of_eq (by ring))
  have p1 : k.K ≤ (k.K + 1) ^ 4 := by nlinarith [mul_nonneg hK0 hK2, mul_nonneg hK2 hK2]
  have E : (k.K + 1) ^ 4 = k.K ^ 4 + 4 * k.K ^ 3 + 6 * k.K ^ 2 + 4 * k.K + 1 := by ring
  have p3 : 0 ≤ k.K ^ 3 := by positivity
  have p4 : 0 ≤ k.K ^ 4 := by positivity
  have J0 := jet (B := T.A) (b := T.A₁) (β := 1) T.P.deriv
      (fun t ht ↦ by rw [(T.P.out t ht).1, one_mul]) fun h ↦ by
    obtain ⟨a1, a2, a3, -, -⟩ := inA h
    refine ⟨lA₁.mono (by rw [hm]; linarith), ?_⟩
    have l1 := a1.add ((ll_id.mul lA₁ zero_le_one h a3).cmul (-1))
    refine conv l1 (fun x ↦ by ring) ?_
    · rw [abs_neg, abs_one, hm]
      linarith
  have J1 := jet (B := Fold.Dp T.A T.Ψ) (β := 0) hD1 Dp_out fun h ↦ by
    obtain ⟨a1, a2, a3, a4, a5⟩ := inA h
    have e1 := (a1.mul lA₁ (by linarith) a2 a3).cmul 2
    have e2 := lA₁.mul lA₁ hK0 a3 a3
    have e3 : LL ((k.K + k.K) * k.K + k.K * k.K) (fun x ↦ T.A₁ x * T.A₁ x + -1) t :=
      Filter.Eventually.mono e2 fun x hx ↦ by
      change |(T.A₁ x * T.A₁ x + -1) - (T.A₁ t * T.A₁ t + -1)| ≤ _
      rw [add_sub_add_right_eq_sub]
      exact hx
    have b1 : |T.A₁ t * T.A₁ t + -1| ≤ k.K ^ 2 + 1 := by
      refine (abs_add_le _ _).trans ?_
      rw [abs_neg, abs_one, abs_mul, pow_two]
      gcongr
    have e4 := (ll_id.mul e3 zero_le_one h b1).cmul (-1)
    have e5 := e1.add ((ll_id.cmul (-2)).add ((a4.cmul (-1)).add e4))
    have n2 : |(-2 : ℝ)| = 2 := by norm_num
    have n1 : |(-1 : ℝ)| = 1 := by norm_num
    rw [n2, n1, abs_two] at e5
    obtain ⟨M, hM⟩ : ∃ M, M = 30 * (k.K + 1) ^ 2 := ⟨_, rfl⟩
    have hM0 : 0 ≤ M := by rw [hM]; positivity
    have M1 : (k.K + 1) ^ 2 = k.K ^ 2 + 2 * k.K + 1 := by ring
    have e6 := e5.mono (m' := M) (by rw [hM]; nlinarith)
    have mM : 4 * M ≤ m := by
      rw [hM, hm]
      have : (k.K + 1) ^ 2 ≤ (k.K + 1) ^ 4 := pow_le_pow_right₀ (by linarith) (by norm_num)
      linarith
    refine ⟨e6.mono (by linarith), ?_⟩
    -- the function itself
    have f1 := (a1.mul a1 (by linarith) a2 a2)
    have f2 := (ll_id.mul (t := t) ll_id zero_le_one h h).cmul (-1)
    have f3 := (ll_id.mul a4 zero_le_one h a5).cmul (-1)
    have b2 : |2 * (T.A t * T.A₁ t) +
        ((-2) * t + ((-1) * T.Ψ t + (-1) * (t * (T.A₁ t * T.A₁ t + -1))))| ≤ M := by
      have c1 : |T.A t * T.A₁ t| ≤ k.K * k.K := by rw [abs_mul]; gcongr
      have c2 : |t * (T.A₁ t * T.A₁ t + -1)| ≤ 1 * (k.K ^ 2 + 1) := by rw [abs_mul]; gcongr
      have c3 := abs_le.1 c1
      have c4 := abs_le.1 c2
      have c5 := abs_le.1 h
      have c6 := abs_le.1 a5
      rw [hM, M1]
      refine abs_le.2 ⟨?_, ?_⟩ <;> nlinarith
    have f4 := (ll_id.mul e6 zero_le_one h b2).cmul (-1)
    have f5 := (f1.add (f2.add f3)).add f4
    rw [n1] at f5
    refine conv f5 (fun x ↦ by simp only [Fold.Dp]; ring) ?_
    · have q1 : k.K ^ 2 ≤ (k.K + 1) ^ 4 := by linarith
      rw [hM, hm, E, M1]
      nlinarith
  refine ⟨J0, J1, ?_⟩
  have J2 : ∀ᶠ z in 𝓝 q, DifferentiableAt ℝ T.k₂ z := by
    have c0 : ContinuousAt (fun z : ℝ² ↦ z 0) q := (co 0).continuous.continuousAt
    have hξ : ContinuousAt (fun z : ℝ² ↦ T.ξ (z 0)) q :=
      (dξ (T := T) (q 0)).continuousAt.comp (f := fun z : ℝ² ↦ z 0) c0
    filter_upwards [(continuousAt_const.eventually_lt hξ h0).eventually_nhds] with z hz
    have k3 := Fold.hasFDerivAt_H (d := 1) (ξ := T.ξ) (ξ₁ := T.ξ₁) hz.self_of_nhds.ne'
        (dξ (T := T) (z 0)) (T.P.derivΨ (z 1 / T.ξ (z 0)))
    exact (k3.congr_of_eventuallyEq (hz.mono fun w hw ↦ by
      rw [k₂, wcone_in (fun t ht ↦ by rw [(T.P.out t ht).2, zero_mul]) hw, Fold.H, Fold.τ,
        one_mul])).differentiableAt
  refine Fin.forall_fin_two.2 ⟨?_, ?_⟩
  · filter_upwards [J1.1] with z hz
    rw [show T.kZ T.d 0 = fun q ↦ T.d ^ 2 * (T.ξ₁ (q 0) * T.k₁ q) from rfl]
    exact (((dξ₁ (T := T) (z 0)).comp_hasFDerivAt z (hasFDerivAt_co 0 z)).differentiableAt.mul
        hz).const_mul _
  · filter_upwards [J2] with z hz
    rw [show T.kZ T.d 1 = fun q ↦ T.d ^ 2 * (q 1 + T.k₂ q) from rfl]
    exact ((co 1).differentiableAt.add hz).const_mul _

variable {p₁ p₂ ω u u₂ h : ℝ}

/-- **The crease is exact between the cap and the sites.** -/
theorem wing_exact {q : ℝ²} (hε : T.ε ≤ 1)
    (hq : T.w₀ / 4 < |q 0|) (h0 : 0 < T.ξ (q 0)) (d : ℝ²) :
    qs (T.wG T.d p₁ p₂ ω u u₂ h) (T.wZ T.d p₁ p₂ ω u u₂ h) q d = 0 := by
  have hw := T.w₀_pos
  have c0 : ContinuousAt (fun z : ℝ² ↦ z 0) q := (co 0).continuous.continuousAt
  have hξ : ContinuousAt (fun z : ℝ² ↦ T.ξ (z 0)) q :=
    (dξ (T := T) (q 0)).continuousAt.comp (f := fun z : ℝ² ↦ z 0) c0
  have hev : ∀ᶠ z in 𝓝 q, T.d * T.k₀ z = T.H z ∧ ∀ j, T.kZ T.d j z = T.Z j z :=
    (continuousAt_const.eventually_lt hξ h0).mono fun z hz ↦ k_in hz
  have e0 : qs (fun z ↦ T.d * T.k₀ z) (T.kZ T.d) q d = 0 := by
    rw [qs_congr (hev.mono fun z hz ↦ hz.1) (fun j ↦ hev.mono fun z hz ↦ hz.2 j)]
    have hD := Fold.defect (d := T.d) h0.ne' (dξ (q 0)) (dξ₁ (q 0)) (T.P.deriv _) (T.P.derivΨ _) d
    refine hD.trans ?_
    rw [ω₂_zero (by
      rw [abs_div, abs_of_pos hw, le_div_iff₀ hw]
      linarith)]
    ring
  rcases lt_abs.1 hq with hq0 | hq0
  swap
  · have hl : ∀ᶠ z : ℝ² in 𝓝 q, z 0 ≤ 0 :=
      (c0.eventually (gt_mem_nhds (by linarith : q 0 < 0))).mono fun z hz ↦ le_of_lt hz
    rw [qs_congr (F := fun z ↦ T.d * T.k₀ z) (V := T.kZ T.d)
        (hl.mono fun z hz ↦ by rw [wG, ite_eq_left hz])
        (fun j ↦ hl.mono fun z hz ↦ by rw [wZ, ite_eq_left hz]), e0]
  · have hl : ∀ᶠ z : ℝ² in 𝓝 q, ¬z 0 ≤ 0 :=
      (c0.eventually (lt_mem_nhds (by linarith : 0 < q 0))).mono fun z hz ↦ not_le.2 hz
    obtain ⟨C, -, H⟩ := k_jet k
    obtain ⟨⟨j0, -⟩, -, j2⟩ := H T hε q hq h0
    rw [← e0, ← qs_affine (j0.self_of_nhds.const_mul T.d) (fun j ↦ (j2 j).self_of_nhds)
      (P₁ p₁ u h) (P₂ p₁ p₂ ω u u₂ h) (Ap p₁ u h) (u + Cp₁ p₁ u h) (Cp₂ T.d 1 p₁ p₂ ω u u₂ h +
      2 * T.d * Ap p₁ u h) (P₁ p₁ u h ^ 2) (P₁ p₁ u h * P₂ p₁ p₂ ω u u₂ h - ω' p₁ p₂ ω u u₂ h)
      (P₁ p₁ u h * P₂ p₁ p₂ ω u u₂ h + ω' p₁ p₂ ω u u₂ h) (P₂ p₁ p₂ ω u u₂ h ^ 2) rfl rfl (by ring)]
    refine qs_congr (hl.mono fun z hz ↦ ?_)
      (Fin.forall_fin_two.2 ⟨hl.mono fun z hz ↦ ?_, hl.mono fun z hz ↦ ?_⟩) d
    · rw [wG, ite_eq_right hz]
      rfl
    · rw [wZ, ite_eq_right hz]
      simp only [ga, gm, ite_true]
      ring
    · rw [wZ, ite_eq_right hz]
      simp only [ga, gm, one_ne_zero, ite_false]
      ring

/-- **The second derivatives of the pair** between the cap and the sites. -/
theorem wing_jet (k : Cst) : ∃ C : ℝ, 0 ≤ C ∧ ∀ T : Th k, T.ε ≤ 1 → ∀ p₁ p₂ ω u u₂ h : ℝ,
    |P₁ p₁ u h| ≤ 1 → ∀ q : ℝ², T.w₀ / 4 < |q 0| → 0 < T.ξ (q 0) → (∀ᶠ z in 𝓝 q, DifferentiableAt ℝ
    (T.wG T.d p₁ p₂ ω u u₂ h) z) ∧ Lp (C / T.ξ (q 0)) (fderiv ℝ (T.wG T.d p₁ p₂ ω u u₂ h)) q ∧
    (∀ j, ∀ᶠ z in 𝓝 q, DifferentiableAt ℝ (T.wZ T.d p₁ p₂ ω u u₂ h j) z) ∧
    Lp (C / T.ξ (q 0)) (fderiv ℝ (T.wZ T.d p₁ p₂ ω u u₂ h 0)) q := by
  obtain ⟨C, hC, H⟩ := k_jet k
  have hD := k.hD
  have hΛ := k.hΛ
  refine ⟨C * k.D + C * (k.D ^ 2 * k.Λ) + 2 * (C * k.D), by positivity,
    fun T hε p₁ p₂ ω u u₂ h hP q hq h0 ↦ ?_⟩
  obtain ⟨⟨j0, l0⟩, ⟨j1, l1⟩, j2⟩ := H T hε q hq h0
  obtain ⟨s, hs, -, h2⟩ := T.ξ_near hq
  have hs' : |s| ≤ k.Λ := hs.trans (mul_le_of_le_one_left (by linarith) hε)
  have hw := T.w₀_pos
  have hd := T.d_pos
  have hd1 := T.hd1
  have c0 : ContinuousAt (fun z : ℝ² ↦ z 0) q := (co 0).continuous.continuousAt
  have smul_lp : ∀ {f : ℝ² → ℝ} (a : ℝ) {A : ℝ},
      0 ≤ C → |a| ≤ A → (∀ᶠ z in 𝓝 q, DifferentiableAt ℝ f z) → Lp (C / T.ξ (q 0)) (fderiv ℝ f) q →
      Lp (C * A / T.ξ (q 0)) (fderiv ℝ fun z ↦ a * f z) q := fun {f} a {A} hC ha hf hl ↦ by
    have e1 : ∀ᶠ z in 𝓝 q, fderiv ℝ (fun z ↦ a * f z) z = a • fderiv ℝ f z :=
      hf.mono fun z hz ↦ fderiv_const_mul hz a
    refine Lp.congr (f := fun z ↦ a • fderiv ℝ f z) ?_ e1
    filter_upwards [hl] with z hz
    rw [← smul_sub, norm_smul, Real.norm_eq_abs]
    calc
      _ ≤ A * (C / T.ξ (q 0) * ‖z - q‖) :=
        mul_le_mul ha hz (norm_nonneg _) ((abs_nonneg _).trans ha)
      _ = _ := by ring
  have add_lp : ∀ {f f' : ℝ² → ℝ} {A A' : ℝ},
      (∀ᶠ z in 𝓝 q, DifferentiableAt ℝ f z) → (∀ᶠ z in 𝓝 q, DifferentiableAt ℝ f' z) →
      Lp A (fderiv ℝ f) q → Lp A' (fderiv ℝ f') q → Lp (A + A') (fderiv ℝ fun z ↦ f z + f' z) q :=
    fun hf hf' hl hl' ↦ (hl.add hl').congr ((hf.and hf').mono fun z hz ↦ fderiv_add hz.1 hz.2)
  have lin : ∀ a b c : ℝ, (∀ z, DifferentiableAt ℝ (fun z : ℝ² ↦ a * z 0 + b * z 1 + c) z) ∧
      Lp 0 (fderiv ℝ fun z : ℝ² ↦ a * z 0 + b * z 1 + c) q := fun a b c ↦ by
    have l : ∀ y : ℝ², HasFDerivAt (fun z : ℝ² ↦ a * z 0 + b * z 1 + c)
        (a • co 0 + b • co 1 : ℝ² →L[ℝ] ℝ) y := fun y ↦
        (((hasFDerivAt_co 0 y).const_mul a).add ((hasFDerivAt_co 1 y).const_mul b)).add_const c
    exact ⟨fun z ↦ (l z).differentiableAt,
      .of_forall fun z ↦ by rw [(l z).fderiv, (l q).fderiv, sub_self, norm_zero, zero_mul]⟩
  have dk : ∀ᶠ z in 𝓝 q, DifferentiableAt ℝ (fun z ↦ T.d * T.k₀ z) z :=
    j0.mono fun z hz ↦ hz.const_mul _
  have L0 := smul_lp T.d (A := k.D) hC (by rw [abs_of_pos hd]; exact hd1) j0 l0
  have L1 : Lp (C * (k.D ^ 2 * k.Λ) / T.ξ (q 0)) (fderiv ℝ (T.kZ T.d 0)) q := by
    have ev : T.kZ T.d 0 =ᶠ[𝓝 q] fun z ↦ T.d ^ 2 * s * T.k₁ z :=
      (c0.eventually h2).mono fun z hz ↦ by
      rw [show T.kZ T.d 0 z = T.d ^ 2 * (T.ξ₁ (z 0) * T.k₁ z) from rfl, hz]
      ring
    refine (smul_lp (T.d ^ 2 * s) hC ?_ j1 l1).congr ev.fderiv
    rw [abs_mul, abs_pow, abs_of_pos hd]
    gcongr
  have b1 : 0 ≤ C * k.D / T.ξ (q 0) := by positivity
  have b2 : 0 ≤ C * (k.D ^ 2 * k.Λ) / T.ξ (q 0) := by positivity
  have b3 : (C * k.D + C * (k.D ^ 2 * k.Λ) + 2 * (C * k.D)) / T.ξ (q 0) =
      C * k.D / T.ξ (q 0) + C * (k.D ^ 2 * k.Λ) / T.ξ (q 0) + 2 * (C * k.D / T.ξ (q 0)) := by ring
  rw [b3]
  rcases lt_abs.1 hq with hq0 | hq0
  swap
  · have hl : ∀ᶠ z : ℝ² in 𝓝 q, z 0 ≤ 0 :=
      (c0.eventually (gt_mem_nhds (by linarith : q 0 < 0))).mono fun z hz ↦ le_of_lt hz
    have g0 : T.wG T.d p₁ p₂ ω u u₂ h =ᶠ[𝓝 q] fun z ↦ T.d * T.k₀ z :=
      hl.mono fun z hz ↦ by rw [wG, ite_eq_left hz]
    have g1 : ∀ j, T.wZ T.d p₁ p₂ ω u u₂ h j =ᶠ[𝓝 q] T.kZ T.d j :=
      fun j ↦ hl.mono fun z hz ↦ by rw [wZ, ite_eq_left hz]
    refine ⟨?_, (L0.congr g0.fderiv).mono (by linarith), fun j ↦ ?_,
      (L1.congr (g1 0).fderiv).mono (by linarith)⟩
    · filter_upwards [dk, g0.eventuallyEq_nhds] with z h1 h2 using h2.differentiableAt_iff.2 h1
    · filter_upwards [j2 j, (g1 j).eventuallyEq_nhds] with z h1 h2
        using h2.differentiableAt_iff.2 h1
  · have hl : ∀ᶠ z : ℝ² in 𝓝 q, ¬z 0 ≤ 0 :=
      (c0.eventually (lt_mem_nhds (by linarith : 0 < q 0))).mono fun z hz ↦ not_le.2 hz
    obtain ⟨n1, n2⟩ := lin (P₁ p₁ u h) (P₂ p₁ p₂ ω u u₂ h) (Ap p₁ u h)
    obtain ⟨n3, n4⟩ :=
      lin (P₁ p₁ u h ^ 2) (P₁ p₁ u h * P₂ p₁ p₂ ω u u₂ h - ω' p₁ p₂ ω u u₂ h) (u + Cp₁ p₁ u h)
    obtain ⟨n5, -⟩ := lin (P₁ p₁ u h * P₂ p₁ p₂ ω u u₂ h + ω' p₁ p₂ ω u u₂ h)
        (P₂ p₁ p₂ ω u u₂ h ^ 2) (Cp₂ T.d 1 p₁ p₂ ω u u₂ h + 2 * T.d * Ap p₁ u h)
    have g0 : T.wG T.d p₁ p₂ ω u u₂ h =ᶠ[𝓝 q] fun z ↦ T.d * T.k₀ z +
        (P₁ p₁ u h * z 0 + P₂ p₁ p₂ ω u u₂ h * z 1 + Ap p₁ u h) := hl.mono fun z hz ↦ by
      rw [wG, ite_eq_right hz]
      rfl
    have g1 : T.wZ T.d p₁ p₂ ω u u₂ h 0 =ᶠ[𝓝 q]
        fun z ↦ (T.kZ T.d 0 z + 2 * P₁ p₁ u h * (T.d * T.k₀ z)) + (P₁ p₁ u h ^ 2 * z 0 +
        (P₁ p₁ u h * P₂ p₁ p₂ ω u u₂ h - ω' p₁ p₂ ω u u₂ h) * z 1 + (u + Cp₁ p₁ u h)) :=
      hl.mono fun z hz ↦ by
      rw [wZ, ite_eq_right hz]
      simp only [ga, gm, ite_true]
      ring
    have g2 : T.wZ T.d p₁ p₂ ω u u₂ h 1 =ᶠ[𝓝 q] fun z ↦ (T.kZ T.d 1 z + 2 * P₂ p₁ p₂ ω u u₂ h *
        (T.d * T.k₀ z)) + ((P₁ p₁ u h * P₂ p₁ p₂ ω u u₂ h + ω' p₁ p₂ ω u u₂ h) * z 0 +
        P₂ p₁ p₂ ω u u₂ h ^ 2 * z 1 + (Cp₂ T.d 1 p₁ p₂ ω u u₂ h + 2 * T.d * Ap p₁ u h)) :=
      hl.mono fun z hz ↦ by
        rw [wZ, ite_eq_right hz]
        simp only [ga, gm, one_ne_zero, ite_false]
        ring
    have D1 :
        ∀ᶠ z in 𝓝 q, DifferentiableAt ℝ (fun z ↦ T.kZ T.d 0 z + 2 * P₁ p₁ u h * (T.d * T.k₀ z)) z :=
      ((j2 0).and dk).mono fun z hz ↦ hz.1.add (hz.2.const_mul _)
    have D2 : ∀ᶠ z in 𝓝 q,
        DifferentiableAt ℝ (fun z ↦ T.kZ T.d 1 z + 2 * P₂ p₁ p₂ ω u u₂ h * (T.d * T.k₀ z)) z :=
      ((j2 1).and dk).mono fun z hz ↦ hz.1.add (hz.2.const_mul _)
    have L2 : Lp (C * (2 * k.D) / T.ξ (q 0)) (fderiv ℝ fun z ↦ 2 * P₁ p₁ u h * T.d * T.k₀ z) q :=
      smul_lp _ hC (by
      rw [abs_mul, abs_mul, abs_two, abs_of_pos hd]
      calc _ ≤ 2 * 1 * k.D := by gcongr
        _ = _ := by ring) j0 l0
    have L2' :
        Lp (C * (2 * k.D) / T.ξ (q 0)) (fderiv ℝ fun z ↦ 2 * P₁ p₁ u h * (T.d * T.k₀ z)) q := by
      simpa only [mul_assoc] using L2
    have b4 : C * (2 * k.D) / T.ξ (q 0) = 2 * (C * k.D / T.ξ (q 0)) := by ring
    refine ⟨?_, ((add_lp dk (.of_forall n1) L0 n2).congr g0.fderiv).mono (by linarith),
      Fin.forall_fin_two.2 ⟨?_, ?_⟩, ((add_lp D1 (.of_forall n3) (add_lp (j2 0)
      (dk.mono fun z hz ↦ hz.const_mul _) L1 L2') n4).congr g1.fderiv).mono (by linarith)⟩
    · filter_upwards [dk, g0.eventuallyEq_nhds] with z h1 h2
        using h2.differentiableAt_iff.2 (h1.add (n1 z))
    · filter_upwards [D1, g1.eventuallyEq_nhds] with z h1 h2
        using h2.differentiableAt_iff.2 (h1.add (n3 z))
    · filter_upwards [D2, g2.eventuallyEq_nhds] with z h1 h2
        using h2.differentiableAt_iff.2 (h1.add (n5 z))

end Th

/-! ### The change of coordinates -/

/-- **The properties at a point are preserved** by the change of coordinates (6.10), if the pair is
given by (6.10) close to this point. -/
theorem Chg.transfer {a c K A A' : ℝ} {F : ℝ² → ℝ} {V : ℝ² → ℝ²}
    (H : Chg.Sma a c F V K) {Φ : ℝ² ≃ₜ ℝ²} {g : ℝ² → ℝ} {v : ℝ² → ℝ²} {q : ℝ²}
    (hW : ∀ᶠ z in 𝓝 q, Φ z = Chg.map a c F V z ∧ g (Φ z) = Chg.sc c F V z ∧ v (Φ z) = Chg.ve a V z)
    (hA : 0 ≤ A) (hA' : 0 ≤ A') (hF : ∀ᶠ P in 𝓝 q, DifferentiableAt ℝ F P)
    (hV : ∀ j, ∀ᶠ P in 𝓝 q, DifferentiableAt ℝ (comps V j) P) (h1 : Lp A (fderiv ℝ F) q)
    (h2 : Lp A' (fderiv ℝ (comps V 0)) q) (h3 : ∀ d, qs F (comps V) q d = 0) :
    (∀ᶠ x in 𝓝 (Φ q), DifferentiableAt ℝ g x) ∧ Lp (4 * (1 + 4 * K) * (A + A')) (fderiv ℝ g) (Φ q) ∧
    ∀ d, qs g (comps v) (Φ q) d = 0 := by
  obtain ⟨Φ₂, hΦ, hb⟩ := H.exists_homeo
  have e0 : Φ₂ q = Φ q := by rw [hΦ, hW.self_of_nhds.1]
  have hs : Tendsto Φ.symm (𝓝 (Φ q)) (𝓝 q) := by
    have := Φ.symm.continuous.tendsto (Φ q)
    rwa [Φ.symm_apply_apply] at this
  have key : ∀ᶠ x in 𝓝 (Φ q), g x = Chg.g c F V Φ₂ x ∧ v x = Chg.v a V Φ₂ x := by
    filter_upwards [hs.eventually hW] with x hx
    rw [Φ.apply_symm_apply] at hx
    obtain ⟨x1, x2, x3⟩ := hx
    have e : Φ₂.symm x = Φ.symm x := by rw [Φ₂.symm_apply_eq, hΦ]; exact x1
    exact ⟨by rw [x2, Chg.g, e], by rw [x3, Chg.v, e]⟩
  have eg : g =ᶠ[𝓝 (Φ q)] Chg.g c F V Φ₂ := key.mono fun x hx ↦ hx.1
  have ev : ∀ j, comps v j =ᶠ[𝓝 (Φ q)] comps (Chg.v a V Φ₂) j :=
    fun j ↦ key.mono fun x hx ↦ by rw [comps, comps, hx.2]
  obtain ⟨t1, t2⟩ := Chg.hess hΦ hb H hA hA' hF hV h1 h2
  rw [e0] at t1 t2
  obtain ⟨t3, t4⟩ := Th.jet_congr eg ⟨t1, t2⟩
  refine ⟨t3, t4, fun d ↦ ?_⟩
  have dF := hF.self_of_nhds
  have dV := fun j ↦ (hV j).self_of_nhds
  obtain ⟨-, -, -, p⟩ := Chg.pull hΦ hb dF dV
  have hdm := Chg.dm_bounds hΦ hb dF (dV 0)
  have inj : Function.Injective (Chg.dm a c F V q) := (injective_iff_map_eq_zero _).2 fun d hd ↦ by
    have := (hdm d).1
    rw [hd, norm_zero] at this
    exact norm_le_zero_iff.1 (by linarith)
  obtain ⟨d', rfl⟩ :=
    (LinearMap.injective_iff_surjective (f := (Chg.dm a c F V q).toLinearMap)).1 inj d
  rw [qs_congr eg ev, ← e0]
  exact (p d').trans (h3 d')

end Confinement
