/-
Copyright (c) 2026 Sergio Conti, Francesco Maggi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sergio Conti, Francesco Maggi
-/
import Confinement.Strips.CapEdge

/-!
# The wings of the crease

[CM], Sections 6.1 and 7.2. Between the cap and a site the width `ξ` of the rounded crease is
linear, and it vanishes at the site. There the scalar and the components of the vector have the form
`ξ B(Y / ξ)`, so they are homogeneous of degree one around the site. If we continue them by their
values outside of the crease, `β |Y|`, we obtain functions which are Lipschitz also at the site and
beyond it, with a constant which does not depend on the width (`cone_lp`, `Th.wing_lp`).
-/

open Set Filter Topology

namespace Confinement

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)

/-- The function `ξ B(Y / ξ)` for `|Y| < ξ`, and `β |Y|` elsewhere. -/
noncomputable def wcone (ξ B : ℝ → ℝ) (β : ℝ) (q : ℝ²) : ℝ :=
  if |q 1| < ξ (q 0) then ξ (q 0) * B (q 1 / ξ (q 0)) else β * |q 1|

section

variable {ξ B b : ℝ → ℝ} {β : ℝ} {q : ℝ²}

lemma wcone_out (h : ξ (q 0) ≤ |q 1|) : wcone ξ B β q = β * |q 1| := ite_eq_right (not_lt.2 h)

lemma wcone_in (hout : ∀ t, 1 ≤ |t| → B t = β * |t|)
    (h : 0 < ξ (q 0)) : wcone ξ B β q = ξ (q 0) * B (q 1 / ξ (q 0)) := by
  rw [wcone]
  split_ifs with h1
  · rfl
  · rw [not_lt] at h1
    rw [hout _ (by rw [abs_div, abs_of_pos h]; exact (one_le_div h).2 h1), abs_div, abs_of_pos h]
    field_simp

/-- **Uniform Lipschitz bound**, also at the tip, where `ξ = 0`. -/
theorem cone_lp {M S s : ℝ} (hB : ∀ t, HasDerivAt B (b t) t)
    (hM : ∀ t, |t| ≤ 1 → |B t| ≤ M ∧ |b t| ≤ M) (hβ : |β| ≤ M) (hout : ∀ t, 1 ≤ |t| → B t = β * |t|)
    (hs : |s| ≤ S) (hξ : ∀ᶠ x in 𝓝 (q 0), ξ x = ξ (q 0) + s * (x - q 0)) :
    Lp (M * (2 * S + 1) + 1) (wcone ξ B β) q := by
  have hM0 : 0 ≤ M := (abs_nonneg _).trans hβ
  have hS : 0 ≤ S := (abs_nonneg _).trans hs
  have hc : ContinuousAt ξ (q 0) := by
    have : ContinuousAt (fun x ↦ ξ (q 0) + s * (x - q 0)) (q 0) := by fun_prop
    exact this.congr (hξ.mono fun x hx ↦ hx.symm)
  have c0 : Continuous fun z : ℝ² ↦ z 0 := (co 0).continuous
  have c1 : Continuous fun z : ℝ² ↦ z 1 := (co 1).continuous
  have hc' : ContinuousAt (fun z : ℝ² ↦ ξ (z 0)) q :=
    hc.comp (f := fun z : ℝ² ↦ z 0) c0.continuousAt
  have n0 : ∀ z : ℝ², |z 0 - q 0| ≤ ‖z - q‖ := fun z ↦ by simpa using PiLp.norm_apply_le (z - q) 0
  have n1 : ∀ z : ℝ², |z 1 - q 1| ≤ ‖z - q‖ := fun z ↦ by simpa using PiLp.norm_apply_le (z - q) 1
  have hMS : 0 ≤ M * S := by positivity
  rcases lt_or_ge (ξ (q 0)) |q 1| with h | h
  · -- outside
    have hev : ∀ᶠ z in 𝓝 q, ξ (z 0) < |z 1| := hc'.eventually_lt c1.abs.continuousAt h
    have h1 : Lp M (fun z : ℝ² ↦ β * |z 1|) q := .of_forall fun z ↦ by
      rw [Real.norm_eq_abs, ← mul_sub, abs_mul]
      exact mul_le_mul hβ ((abs_abs_sub_abs_le _ _).trans (n1 z)) (abs_nonneg _) hM0
    exact (h1.mono (by linarith)).congr (hev.mono fun z hz ↦ wcone_out hz.le)
  rcases (abs_nonneg _ |>.trans h).lt_or_eq with h0 | h0
  · -- inside and at the boundary of the crease
    have hev : ∀ᶠ z in 𝓝 q, 0 < ξ (z 0) := continuousAt_const.eventually_lt hc' h0
    have hd : HasDerivAt ξ s (q 0) := by
      have h1 : HasDerivAt (fun x ↦ ξ (q 0) + s * (x - q 0)) s (q 0) := by
        simpa using (((hasDerivAt_id' (q 0)).sub_const (q 0)).const_mul s).const_add (ξ (q 0))
      exact h1.congr_of_eventuallyEq hξ
    have hτ : |q 1 / ξ (q 0)| ≤ 1 := by
      rw [abs_div, abs_of_pos h0]
      exact (div_le_one h0).2 h
    obtain ⟨b1, b2⟩ := hM _ hτ
    have h2 := Fold.hasFDerivAt_H (d := 1) (ξ := ξ) (ξ₁ := fun _ ↦ s) h0.ne' hd (hB (q 1 / ξ (q 0)))
    have h3 : HasFDerivAt (wcone ξ B β) _ q := h2.congr_of_eventuallyEq (hev.mono fun z hz ↦ by
        rw [wcone_in hout hz, Fold.H, Fold.τ, one_mul])
    refine lp_of_hasFDerivAt h3 one_pos ?_
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v ↦ ?_
    have v0 : |v 0| ≤ ‖v‖ := by simpa using PiLp.norm_apply_le v 0
    have v1 : |v 1| ≤ ‖v‖ := by simpa using PiLp.norm_apply_le v 1
    obtain ⟨t, ht⟩ : ∃ t, t = q 1 / ξ (q 0) := ⟨_, rfl⟩
    rw [← ht] at hτ b1 b2
    have e : ((1 * (s * (B (Fold.τ ξ q) - Fold.τ ξ q * b (q 1 / ξ (q 0))))) • co 0 +
        (1 * b (q 1 / ξ (q 0))) • co 1 : ℝ² →L[ℝ] ℝ) v = s * (B t - t * b t) * v 0 + b t * v 1 := by
      simp [Fold.τ, ht]
    rw [e, Real.norm_eq_abs]
    have k1 : |B t - t * b t| ≤ 2 * M := by
      refine (abs_sub _ _).trans ?_
      rw [abs_mul]
      have := mul_le_mul hτ b2 (abs_nonneg _) zero_le_one
      linarith
    calc
      |s * (B t - t * b t) * v 0 + b t * v 1| ≤ |s| * |B t - t * b t| * |v 0| + |b t| * |v 1| := by
          refine (abs_add_le _ _).trans ?_
          rw [abs_mul, abs_mul, abs_mul]
      _ ≤ S * (2 * M) * ‖v‖ + M * ‖v‖ := by gcongr
      _ = _ := by ring
  · -- the tip
    have hq1 : q 1 = 0 := abs_eq_zero.1 (le_antisymm (h.trans h0.symm.le) (abs_nonneg _))
    have e0 : wcone ξ B β q = 0 := by
      rw [wcone_out (by rw [← h0]; exact abs_nonneg _), hq1, abs_zero, mul_zero]
    have hev := c0.continuousAt.eventually hξ
    filter_upwards [hev] with z hz
    rw [e0, sub_zero, Real.norm_eq_abs, wcone]
    have k1 := n1 z
    rw [hq1, sub_zero] at k1
    have hn := norm_nonneg (z - q)
    split_ifs with h1
    · have hp : 0 < ξ (z 0) := (abs_nonneg _).trans_lt h1
      have k2 : ξ (z 0) ≤ S * ‖z - q‖ := by
        rw [hz, ← h0, zero_add]
        refine (le_abs_self _).trans ?_
        rw [abs_mul]
        exact mul_le_mul hs (n0 z) (abs_nonneg _) hS
      have k3 :=
        (hM (z 1 / ξ (z 0)) (by rw [abs_div, abs_of_pos hp]; exact (div_le_one hp).2 h1.le)).1
      rw [abs_mul, abs_of_pos hp]
      calc _ ≤ S * ‖z - q‖ * M := by gcongr
        _ ≤ _ := by nlinarith [mul_nonneg hMS hn, mul_nonneg hM0 hn]
    · rw [abs_mul, abs_abs]
      calc _ ≤ M * ‖z - q‖ := by gcongr
        _ ≤ _ := by nlinarith [mul_nonneg hMS hn, mul_nonneg hM0 hn]

end

namespace Th

variable {k : Cst} (T : Th k)

/-- The crease without the factor `d`: the rounding of `|Y|`, and the two functions in the vector.
-/
noncomputable def k₀ : ℝ² → ℝ := wcone T.ξ T.A 1
noncomputable def k₁ : ℝ² → ℝ := wcone T.ξ (Fold.Dp T.A T.Ψ) 0
noncomputable def k₂ : ℝ² → ℝ := wcone T.ξ T.Ψ 0

/-- The vector of the crease. -/
noncomputable def kZ (d : ℝ) (j : Fin 2) (q : ℝ²) : ℝ :=
  if j = 0 then d ^ 2 * (T.ξ₁ (q 0) * T.k₁ q) else d ^ 2 * (q 1 + T.k₂ q)

variable {T}

lemma Dp_out (t : ℝ) (ht : 1 ≤ |t|) : Fold.Dp T.A T.Ψ t = 0 * |t| := by
  obtain ⟨a1, a2⟩ := T.P.out t ht
  rw [Fold.Dp, a1, a2, sq_abs]
  ring

/-- Outside of the rounding. -/
lemma k_out {q : ℝ²} (h : T.ξ (q 0) ≤ |q 1|)
    (d : ℝ) : T.k₀ q = |q 1| ∧ T.kZ d 0 q = 0 ∧ T.kZ d 1 q = d ^ 2 * q 1 := by
  refine ⟨by rw [k₀, wcone_out h, one_mul], ?_, ?_⟩
  · simp [kZ, k₁, wcone_out h]
  · simp [kZ, k₂, wcone_out h]

/-- Before the tips this is the crease of the cap. -/
lemma k_in {q : ℝ²} (h : 0 < T.ξ (q 0)) : T.d * T.k₀ q = T.H q ∧ ∀ j, T.kZ T.d j q = T.Z j q := by
  have e0 : T.k₀ q = T.ξ (q 0) * T.A (q 1 / T.ξ (q 0)) :=
    wcone_in (fun t ht ↦ by rw [(T.P.out t ht).1, one_mul]) h
  have e1 : T.k₁ q = T.ξ (q 0) * Fold.Dp T.A T.Ψ (q 1 / T.ξ (q 0)) := wcone_in Dp_out h
  have e2 : T.k₂ q = T.ξ (q 0) * T.Ψ (q 1 / T.ξ (q 0)) :=
    wcone_in (fun t ht ↦ by rw [(T.P.out t ht).2, zero_mul]) h
  refine ⟨by rw [e0]; rfl, Fin.forall_fin_two.2 ⟨?_, ?_⟩⟩
  · simp only [kZ, ite_true, e1]
    change _ = Fold.Z T.d T.ξ T.ξ₁ T.A T.Ψ 0 q
    simp only [Fold.Z, ite_true, Fold.τ]
    ring
  · simp only [kZ, e2]
    change _ = Fold.Z T.d T.ξ T.ξ₁ T.A T.Ψ 1 q
    simp [Fold.Z, Fold.τ]

/-- The width is linear away from the cut. -/
lemma ξ_near {x : ℝ} (hx : T.w₀ / 4 < |x|) : ∃ s,
    |s| ≤ T.ε * k.Λ ∧ (∀ᶠ y in 𝓝 x, T.ξ y = T.ξ x + s * (y - x)) ∧ ∀ᶠ y in 𝓝 x, T.ξ₁ y = s := by
  have hε := T.hε
  have hw := T.w₀_pos
  rcases lt_abs.1 hx with h | h
  · refine ⟨-(T.ε * T.sr), ?_, ?_, ?_⟩
    · rw [abs_neg, abs_mul, abs_of_pos hε]
      gcongr
      exact T.hsr
    · filter_upwards [lt_mem_nhds h] with y hy
      rw [(T.ξ_right hy.le).1, (T.ξ_right h.le).1]
      ring
    · filter_upwards [lt_mem_nhds h] with y hy using (T.ξ_right hy.le).2
  · have h' : x < -(T.w₀ / 4) := by linarith
    refine ⟨T.ε * T.sl, ?_, ?_, ?_⟩
    · rw [abs_mul, abs_of_pos hε]
      gcongr
      exact T.hsl
    · filter_upwards [gt_mem_nhds h'] with y hy
      rw [(T.ξ_left hy.le).1, (T.ξ_left h'.le).1]
      ring
    · filter_upwards [gt_mem_nhds h'] with y hy using (T.ξ_left hy.le).2

/-- The constant. -/
noncomputable def wK (k : Cst) : ℝ := (6 * k.K ^ 2 + 6) * (2 * k.Λ + 1) + 1

/-- **The wings are uniformly Lipschitz**, up to the sites and beyond them. -/
theorem wing_lp (hε : T.ε ≤ 1) {q : ℝ²} (hq : T.w₀ / 4 < |q 0|) : Lp (wK k) T.k₀ q ∧
    Lp (k.D ^ 2 * (k.Λ * wK k)) (T.kZ T.d 0) q ∧ Lp (k.D ^ 2 * (1 + wK k)) (T.kZ T.d 1) q := by
  obtain ⟨s, hs, h1, h2⟩ := T.ξ_near hq
  have hK := k.hK
  have hΛ := k.hΛ
  have hD := k.hD
  have hs' : |s| ≤ k.Λ := hs.trans (mul_le_of_le_one_left (by linarith) hε)
  have hK2 : k.K ≤ k.K ^ 2 := by nlinarith
  have hw : 0 < wK k := by rw [wK]; positivity
  have b0 : ∀ t, |t| ≤ 1 → |T.A₁ t ^ 2 - 1| ≤ k.K ^ 2 + 1 := fun t ht ↦ by
    obtain ⟨-, a2, -⟩ := T.P.bound t ht
    refine (abs_sub _ _).trans ?_
    rw [abs_one, abs_pow]
    gcongr
  have B0 : ∀ t, |t| ≤ 1 → |T.A t| ≤ 6 * k.K ^ 2 + 6 ∧ |T.A₁ t| ≤ 6 * k.K ^ 2 + 6 := fun t ht ↦ by
    obtain ⟨a1, a2, -⟩ := T.P.bound t ht
    exact ⟨by linarith, by linarith⟩
  have B2 : ∀ t, |t| ≤ 1 → |T.Ψ t| ≤ 6 * k.K ^ 2 + 6 ∧ |T.A₁ t ^ 2 - 1| ≤ 6 * k.K ^ 2 + 6 :=
    fun t ht ↦ by
    obtain ⟨-, -, -, a4⟩ := T.P.bound t ht
    exact ⟨by linarith, by linarith [b0 t ht]⟩
  have hD1 : ∀ t, HasDerivAt (Fold.Dp T.A T.Ψ)
      (2 * T.A t * T.A₁ t - 2 * t - (T.Ψ t + t * (T.A₁ t ^ 2 - 1))) t := fun t ↦ by
    refine ((((T.P.deriv t).pow 2).sub (hasDerivAt_pow 2 _)).sub
      ((hasDerivAt_id _).mul (T.P.derivΨ t))).congr_deriv ?_
    simp
  have B1 : ∀ t, |t| ≤ 1 → |Fold.Dp T.A T.Ψ t| ≤ 6 * k.K ^ 2 + 6 ∧
      |2 * T.A t * T.A₁ t - 2 * t - (T.Ψ t + t * (T.A₁ t ^ 2 - 1))| ≤ 6 * k.K ^ 2 + 6 :=
    fun t ht ↦ by
    obtain ⟨a1, a2, -, a4⟩ := T.P.bound t ht
    have k1 : |T.A t ^ 2| ≤ k.K ^ 2 := by rw [abs_pow]; gcongr
    have k2 : |t ^ 2| ≤ 1 := by rw [abs_pow]; exact pow_le_one₀ (abs_nonneg _) ht
    have k3 : |t * T.Ψ t| ≤ 1 * k.K := by rw [abs_mul]; gcongr
    have k4 : |2 * T.A t * T.A₁ t| ≤ 2 * k.K * k.K := by rw [abs_mul, abs_mul, abs_two]; gcongr
    have k5 : |2 * t| ≤ 2 := by rw [abs_mul, abs_two]; linarith
    have k6 : |t * (T.A₁ t ^ 2 - 1)| ≤ 1 * (k.K ^ 2 + 1) := by rw [abs_mul]; gcongr; exact b0 t ht
    constructor
    · rw [Fold.Dp]
      refine (abs_sub _ _).trans ((add_le_add (abs_sub _ _) le_rfl).trans ?_)
      linarith
    · refine (abs_sub _ _).trans ((add_le_add (abs_sub _ _) (abs_add_le _ _)).trans ?_)
      linarith
  have L0 : Lp (wK k) T.k₀ q := cone_lp T.P.deriv B0 (by rw [abs_one]; nlinarith)
      (fun t ht ↦ by rw [(T.P.out t ht).1, one_mul]) hs' h1
  have L1 : Lp (wK k) T.k₁ q := cone_lp hD1 B1 (by rw [abs_zero]; positivity) Dp_out hs' h1
  have L2 : Lp (wK k) T.k₂ q := cone_lp T.P.derivΨ B2 (by rw [abs_zero]; positivity)
      (fun t ht ↦ by rw [(T.P.out t ht).2, zero_mul]) hs' h1
  have hd2 : |T.d ^ 2| ≤ k.D ^ 2 := by
    have := T.d_pos
    have := T.hd1
    rw [abs_pow, abs_of_pos T.d_pos]
    gcongr
  have c0 : ContinuousAt (fun z : ℝ² ↦ z 0) q := (co 0).continuous.continuousAt
  refine ⟨L0, ?_, ?_⟩
  · refine ((L1.cmul (T.d ^ 2 * s)).mono ?_).congr ((c0.eventually h2).mono fun z hz ↦ ?_)
    · rw [abs_mul, mul_assoc]
      gcongr
    · simp only [kZ, ite_true, hz]
      ring
  · have h3 : Lp (1 + wK k) (fun z : ℝ² ↦ z 1 + T.k₂ z) q := by
      refine Lp.add (.of_forall fun z ↦ ?_) L2
      simpa using PiLp.norm_apply_le (z - q) 1
    refine ((h3.cmul (T.d ^ 2)).mono (by gcongr)).congr (.of_forall fun z ↦ ?_)
    simp [kZ]

end Th

end Confinement
