/-
Copyright (c) 2026 Sergio Conti, Francesco Maggi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sergio Conti, Francesco Maggi
-/
import Confinement.Strips.CapSize

/-!
# The mode in the boxes

[CM], Section 6.1. The pair with the constant mode is the image of the pair which is given close to
the free sides of the boxes (`Th.mode_lift`).
-/

open Set Filter Topology

namespace Confinement

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)

namespace Th

open Bx

variable {k : Cst} {T : Th k}

variable {i : Ix}

lemma r_zero (hT : T.Sm) {X : ℝ} (hX : |X| = 1) : (T.tn i hT).r X = 0 := by
  have hw := T.w₀_pos
  have e1 : ∀ e : Bool, (T.tn i hT).r (ps e) = 0 := fun e ↦ by
    have h1 := (Tn.ex' (T.tn i hT) e (ps e) (by rw [ps_sq]; norm_num)).1
    rw [Tn.r, h1, ps_sq, Tn.ωb]
    cases e <;> simp only [Tn.sp, ps, Bool.cond_true, Bool.cond_false] <;> ring
  rcases (abs_eq zero_le_one).1 hX with h | h <;> rw [h]
  · exact e1 true
  · exact e1 false

/-- The profile is quadratic at the points of the box on one side of the line `τ = ± 1` or
`τ = ± 1 / 2`. -/
lemma quad_near (hT : T.Sm) (hl : 8 * T.l ≤ k.h) {s : ℝ} (hs : s = 1 ∨ s = -1)
    (hi : i.1 = true → s = 1) {q : ℝ²} (hX : |T.X q| < 2) (hη : |(T.fr i).η q| ≤ 4)
    (h : 0 ≤ s * (th i * (T.τ q - tc i))) : (T.fr i).Quad s T.A T.Ψ (T.τ q) := by
  obtain ⟨o1, o2⟩ := ω_pos hT hX
  obtain ⟨-, -, -, -, r1, r2⟩ := Fr.rel (q := q) (fits i hT) (by change T.ω (T.X q) ≠ 0; linarith)
  obtain ⟨S, hS⟩ : ∃ S, S = (T.tn i hT).cr.S ((T.fr i).loc q) := ⟨_, rfl⟩
  rw [← hS] at r1 r2
  change (T.fr i).η q = S + th i * tc i * (T.tn i hT).r (T.X q) at r1
  change T.τ q - tc i = th i * S * T.l * (T.ω (T.X q))⁻¹ at r2
  have hlp := T.hl
  have hs1 : |s| = 1 := by rcases hs with h | h <;> simp [h]
  have hr : |th i * tc i * (T.tn i hT).r (T.X q)| ≤ 1 / 100 := by
    have h1 := ((T.tn i hT).br (T.X q) hX).1
    change |(T.tn i hT).r (T.X q)| ≤ 19 / 2 * (k.Λ * T.ε) at h1
    have h2 : |th i| = 1 := by rcases th_or i with h | h <;> simp [h]
    rw [abs_mul, abs_mul, h2, one_mul]
    have := mul_le_mul (tc_abs i) h1 (abs_nonneg _) zero_le_one
    linarith [hT.ε.2.1]
  have hS5 : |s * S| ≤ 5 := by
    rw [abs_mul, hs1, one_mul,
      show S = (T.fr i).η q - th i * tc i * (T.tn i hT).r (T.X q) by linarith]
    exact (abs_sub _ _).trans (by linarith)
  have oi : (T.ω (T.X q))⁻¹ ≤ 8 / 5 := by
    rw [inv_le_comm₀ (by linarith) (by norm_num)]
    linarith
  have oi0 : 0 < (T.ω (T.X q))⁻¹ := inv_pos.2 (by linarith)
  have θθ : th i * th i = 1 := by rcases th_or i with h | h <;> rw [h] <;> norm_num
  have e : s * (th i * (T.τ q - tc i)) = s * S * T.l * (T.ω (T.X q))⁻¹ := by
    rw [r2]
    linear_combination (s * S * T.l * (T.ω (T.X q))⁻¹) * θθ
  refine T.quad i hs hi h ?_
  rw [e]
  calc _ ≤ 5 * T.l * (8 / 5) := by
        gcongr
        exact (le_abs_self _).trans hS5
    _ = 8 * T.l := by ring
    _ ≤ _ := hl

/-- The profile is quadratic at the points of the box which are not close to the line `η = 0`. -/
lemma quad_box (hT : T.Sm) (hl : 8 * T.l ≤ k.h) {s : ℝ} (hs : s = 1 ∨ s = -1)
    (hi : i.1 = true → s = 1) {q : ℝ²} (hX : |T.X q| < 2) (hη : |(T.fr i).η q| ≤ 4)
    (h : 1 / 2 ≤ s * (T.fr i).η q ∨ (|T.X q| = 1 ∧ 0 ≤ s * (T.fr i).η q)) :
    (T.fr i).Quad s T.A T.Ψ (T.τ q) := by
  obtain ⟨o1, o2⟩ := ω_pos hT hX
  obtain ⟨-, -, -, -, r1, r2⟩ := Fr.rel (q := q) (fits i hT) (by change T.ω (T.X q) ≠ 0; linarith)
  obtain ⟨S, hS⟩ : ∃ S, S = (T.tn i hT).cr.S ((T.fr i).loc q) := ⟨_, rfl⟩
  rw [← hS] at r1 r2
  change (T.fr i).η q = S + th i * tc i * (T.tn i hT).r (T.X q) at r1
  change T.τ q - tc i = th i * S * T.l * (T.ω (T.X q))⁻¹ at r2
  have hlp := T.hl
  have hs1 : |s| = 1 := by rcases hs with h | h <;> simp [h]
  have hr : |th i * tc i * (T.tn i hT).r (T.X q)| ≤ 1 / 100 := by
    have h1 := ((T.tn i hT).br (T.X q) hX).1
    change |(T.tn i hT).r (T.X q)| ≤ 19 / 2 * (k.Λ * T.ε) at h1
    have h2 : |th i| = 1 := by rcases th_or i with h | h <;> simp [h]
    rw [abs_mul, abs_mul, h2, one_mul]
    have := mul_le_mul (tc_abs i) h1 (abs_nonneg _) zero_le_one
    linarith [hT.ε.2.1]
  have hS0 : 0 ≤ s * S := by
    rcases h with h | ⟨h1, h2⟩
    · have h3 : |s * (th i * tc i * (T.tn i hT).r (T.X q))| ≤ 1 / 100 := by
        rwa [abs_mul, hs1, one_mul]
      have := (abs_le.1 h3).2
      have : s * (T.fr i).η q = s * S + s * (th i * tc i * (T.tn i hT).r (T.X q)) := by
        rw [r1]; ring
      linarith
    · rw [r_zero hT h1, mul_zero, add_zero] at r1
      rwa [r1] at h2
  have oi0 : 0 < (T.ω (T.X q))⁻¹ := inv_pos.2 (by linarith)
  have θθ : th i * th i = 1 := by rcases th_or i with h | h <;> rw [h] <;> norm_num
  have e : s * (th i * (T.τ q - tc i)) = s * S * T.l * (T.ω (T.X q))⁻¹ := by
    rw [r2]
    linear_combination (s * S * T.l * (T.ω (T.X q))⁻¹) * θθ
  exact quad_near hT hl hs hi hX hη (by rw [e]; positivity)

lemma X_fr (q : ℝ²) : (T.fr i).X q = T.X q := rfl

/-- The scalar of the crease in the box. -/
lemma H_lift (hT : T.Sm) (hl : 8 * T.l ≤ k.h) {p : Par}
    (hg : ∀ s, gC s p = (T.tn i hT).cr.g s) {s : ℝ} (hs : s = 1 ∨ s = -1)
    (hi : i.1 = true → s = 1) {q : ℝ²} (hX : |T.X q| < 2) (hη : |(T.fr i).η q| ≤ 4)
    (h : 1 / 2 ≤ s * (T.fr i).η q ∨ (|T.X q| = 1 ∧ 0 ≤ s * (T.fr i).η q)) :
    T.H q = (T.fr i).lG (gC s p) q := by
  have hω : (T.tn i hT).ω ((T.fr i).X q) ≠ 0 := by
    change T.ω (T.X q) ≠ 0
    linarith [(ω_pos hT hX).1]
  rw [hg]
  exact Fr.ident_H (A := T.A) (Ψ := T.Ψ) (s := s) (F := T.fr i) (T := T.tn i hT) T.d_pos.ne'
      (fits i hT) hω (quad_box hT hl hs hi hX hη h)

/-- The scalar of the crease in the box, close to a seam. -/
lemma H_near (hT : T.Sm) (hl : 8 * T.l ≤ k.h) {p : Par}
    (hg : ∀ s, gC s p = (T.tn i hT).cr.g s) {s : ℝ} (hs : s = 1 ∨ s = -1)
    (hi : i.1 = true → s = 1) {q : ℝ²} (hX : |T.X q| = 1) (hη : |(T.fr i).η q| < 4)
    (h : 0 < s * (T.fr i).η q) : ∀ᶠ z in 𝓝 q, T.H z = (T.fr i).lG (gC s p) z := by
  have hX2 : |T.X q| < 2 := by rw [hX]; norm_num
  obtain ⟨o1, o2⟩ := ω_pos hT hX2
  obtain ⟨-, -, -, -, r1, r2⟩ := Fr.rel (q := q) (fits i hT) (by change T.ω (T.X q) ≠ 0; linarith)
  change (T.fr i).η q = _ + th i * tc i * (T.tn i hT).r (T.X q) at r1
  rw [r_zero hT hX, mul_zero, add_zero] at r1
  rw [← r1] at r2
  change T.τ q - tc i = th i * (T.fr i).η q * T.l * (T.ω (T.X q))⁻¹ at r2
  have θθ : th i * th i = 1 := by rcases th_or i with h | h <;> rw [h] <;> norm_num
  have oi0 : 0 < (T.ω (T.X q))⁻¹ := inv_pos.2 (by linarith)
  have hlp := T.hl
  have h0 : 0 < s * (th i * (T.τ q - tc i)) := by
    have e : s * (th i * (T.τ q - tc i)) = s * (T.fr i).η q * T.l * (T.ω (T.X q))⁻¹ := by
      rw [r2]
      linear_combination (s * (T.fr i).η q * T.l * (T.ω (T.X q))⁻¹) * θθ
    rw [e]
    positivity
  have c1 : ContinuousAt (T.fr i).η q := (Fr.hasFDerivAt_η q).continuousAt
  have c2 : ContinuousAt T.X q := (Fr.hasFDerivAt_X (F := T.fr i) q).continuousAt
  have c3 : ContinuousAt T.τ q :=
    (Fold.hasFDerivAt_τ (ξ_pos hT hX2).ne' (dξ (T := T) (q 0))).continuousAt
  have a1 : ∀ᶠ y in 𝓝 q, |(T.fr i).η y| < 4 := c1.abs.eventually_lt continuousAt_const hη
  have a2 : ∀ᶠ y in 𝓝 q, |T.X y| < 2 := c2.abs.eventually_lt continuousAt_const hX2
  have a3 : ∀ᶠ y in 𝓝 q, 0 < s * (th i * (T.τ y - tc i)) :=
    continuousAt_const.eventually_lt (((c3.sub continuousAt_const).const_mul _).const_mul _) h0
  filter_upwards [a1, a2, a3] with y h1 h2 h3
  have hω : (T.tn i hT).ω ((T.fr i).X y) ≠ 0 := by
    change T.ω (T.X y) ≠ 0
    linarith [(ω_pos hT h2).1]
  rw [hg]
  exact Fr.ident_H (A := T.A) (Ψ := T.Ψ) (s := s) (F := T.fr i) (T := T.tn i hT) T.d_pos.ne'
      (fits i hT) hω (quad_near hT hl hs hi h2 h1.le h3.le)

/-- The gradient of the crease in the box. -/
lemma grad_lift (hT : T.Sm) (hl : 8 * T.l ≤ k.h) {p : Par} (hg : ∀ s, gC s p = (T.tn i hT).cr.g s)
    {s : ℝ} (hs : s = 1 ∨ s = -1) (hi : i.1 = true → s = 1)
    {q : ℝ²} (hX : |T.X q| < 2) (hη : |(T.fr i).η q| < 4)
    (h : 1 / 2 < s * (T.fr i).η q ∨ (|T.X q| = 1 ∧ 0 ≤ s * (T.fr i).η q)) :
    L s T q ≠ 0 → T.gH 0 q = (T.fr i).p₀ +
    T.σ * T.l * (dC s 0 p ((T.fr i).loc q) - th i * (T.fr i).k * dC s 1 p ((T.fr i).loc q)) ∧
    T.gH 1 q = (T.fr i).p₁ + T.σ * T.l * (th i * dC s 1 p ((T.fr i).loc q)) := by
    intro hL
    have hU : (T.fr i).loc q ∈ U := ⟨hX, hη⟩
    have h' : 1 / 2 < s * (T.fr i).η q := by
      rcases h with h | ⟨h1, -⟩
      · exact h
      · exact absurd (by rw [L, bf_zero h1.ge]; ring) hL
    have hev : T.H =ᶠ[𝓝 q] (T.fr i).lG (gC s p) := by
      have c1 : ContinuousAt (T.fr i).η q := (Fr.hasFDerivAt_η q).continuousAt
      have c2 : ContinuousAt T.X q := (Fr.hasFDerivAt_X (F := T.fr i) q).continuousAt
      have a1 : ∀ᶠ y in 𝓝 q, |(T.fr i).η y| < 4 := c1.abs.eventually_lt continuousAt_const hη
      have a2 : ∀ᶠ y in 𝓝 q, |T.X y| < 2 := c2.abs.eventually_lt continuousAt_const hX
      have a3 : ∀ᶠ y in 𝓝 q, 1 / 2 < s * (T.fr i).η y :=
        continuousAt_const.eventually_lt (c1.const_mul s) h'
      filter_upwards [a1, a2, a3] with y h1 h2 h3
      exact H_lift hT hl hg hs hi h2 h1.le (.inl h3.le)
    have hdg : HasFDerivAt (gC s p)
        (dC s 0 p ((T.fr i).loc q) • co 0 + dC s 1 p ((T.fr i).loc q) • co 1) ((T.fr i).loc q) := by
      refine ((hasFDerivAt_ref s _).add (p.dP s hs _ hU).1.hasFDerivAt).congr_fderiv ?_
      ext v
      have h1 := clm_co (fderiv ℝ (p.P s) ((T.fr i).loc q)) v
      simp only [dC, ite_true, show (1 : Fin 2) ≠ 0 from by decide, ite_false, add_apply,
        smul_apply, smul_eq_mul]
      rw [h1, show co 0 v = v 0 from rfl, show co 1 v = v 1 from rfl]
      ring
    have k1 := (Fr.hasFDerivAt_lG hdg.differentiableAt).congr_of_eventuallyEq hev
    have k2 := (hasFDerivAt_H (ξ_pos hT hX).ne').unique k1
    rw [hdg.fderiv] at k2
    have j0 := congrArg (fun t : ℝ² →L[ℝ] ℝ ↦ t (e 0)) k2
    have j1 := congrArg (fun t : ℝ² →L[ℝ] ℝ ↦ t (e 1)) k2
    simp only [Fin.isValue, e, add_apply, smul_apply, PiLp.proj_apply, PiLp.single_eq_same,
      smul_eq_mul, mul_one, ne_eq, one_ne_zero, not_false_eq_true, PiLp.single_eq_of_ne, mul_zero,
      add_zero, ContinuousLinearMap.add_comp, ContinuousLinearMap.smul_comp, smul_add,
      ContinuousLinearMap.comp_apply, Fr.lin_apply, zero_sub, mul_neg, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_fin_one, zero_ne_one, zero_add, sub_zero] at j0 j1
    refine ⟨j0.trans ?_, j1.trans ?_⟩
    · change _ + (T.σ * T.l * _ + -(T.σ * T.l * (_ * (th i * _)))) = _
      ring
    · change _ + T.σ * T.l * (_ * th i) = _
      ring

/-- **The mode is the image of the given pair in the box.** -/
theorem mode_lift (hT : T.Sm) (hl : 8 * T.l ≤ k.h) {p : Par} (hg : ∀ s, gC s p = (T.tn i hT).cr.g s)
    (hv : ∀ s, (fun j ↦ vC s j p) =
    fun j ↦ if j = 0 then (T.tn i hT).cr.v₀ s else (T.tn i hT).cr.v₁) {s : ℝ} (hs : s = 1 ∨ s = -1)
    (hi : i.1 = true → s = 1) {q : ℝ²} (hX : |T.X q| < 2) (hη : |(T.fr i).η q| < 4)
    (h : 1 / 2 < s * (T.fr i).η q ∨ (|T.X q| = 1 ∧ 0 ≤ s * (T.fr i).η q)) :
    (T.fr i).lG (Bx.gF s p) q = mG s T q ∧
    ∀ j, (T.fr i).lV (Bx.gF s p) (fun j ↦ vF s j p) j q = mV s Box.Rm T j q := by
  have hd := T.d_pos.ne'
  have hω : ∀ y, |T.X y| < 2 → (T.tn i hT).ω ((T.fr i).X y) ≠ 0 := fun y hy ↦ by
    change T.ω (T.X y) ≠ 0
    linarith [(ω_pos hT hy).1]
  have hQ := quad_box (i := i) hT hl hs hi hX hη.le (h.imp le_of_lt id)
  have eG : (T.fr i).lG (gC s p) q = T.H q := by
    rw [hg]
    exact (Fr.ident_H hd (fits i hT) (hω q hX) hQ).symm
  have eV : ∀ j, (T.fr i).lV (gC s p) (fun j ↦ vC s j p) j q = T.Z j q := fun j ↦ by
    rw [hg, hv]
    exact (Fr.ident_Z hd hs (fits i hT) (hω q hX) hQ j).symm
  have hgr := grad_lift hT hl hg hs hi hX hη h
  have e1 : (T.fr i).lG (Bx.gF s p) q = mG s T q := by
    rw [mG, ← eG, Fr.lG, Fr.lG, L]
    change _ + T.σ * (T.w₀ * T.l) * (_ + s * (bf (T.X q) / 2)) = _ + T.σ * (T.w₀ * T.l) * _ + _
    ring
  have hL : ∀ x y : ℝ, (L s T q ≠ 0 → x = y) → L s T q * x = L s T q * y := fun x y h ↦ by
    by_cases h0 : L s T q = 0
    · rw [h0, zero_mul, zero_mul]
    · rw [h h0]
  have hL0 := hL _ _ fun h ↦ (hgr h).1
  have hL1 := hL _ _ fun h ↦ (hgr h).2
  have eL : L s T q = s * T.σ * (T.w₀ * T.l) * (bf (T.X q) / 2) := rfl
  have σσ : T.σ * T.σ = 1 := Fr.σσ (F := T.fr i)
  have ev : ∀ j, vF s j p ((T.fr i).loc q) = vC s j p ((T.fr i).loc q) + s * bf (T.X q) *
      dC s j p ((T.fr i).loc q) + if j = 0 then Box.Rm (T.X q) else 0 := fun j ↦ rfl
  have eu : (T.fr i).u₁ (fun j ↦ vF s j p) q = (T.fr i).u₁ (fun j ↦ vC s j p) q +
      th i * (T.w₀ * T.l ^ 2 * (s * bf (T.X q) * dC s 1 p ((T.fr i).loc q))) := by
    simp only [Fr.u₁, ev, show (1 : Fin 2) ≠ 0 from by decide, ite_false]
    change th i * (T.w₀ * T.l ^ 2 * _) = th i * (T.w₀ * T.l ^ 2 * _) + _
    ring
  have eg : (T.fr i).lG (Bx.gF s p) q = (T.fr i).lG (gC s p) q + L s T q := by rw [e1, mG, eG]
  refine ⟨e1, Fin.forall_fin_two.2 ⟨?_, ?_⟩⟩
  · rw [mV, ← eV 0, Fr.lV, Fr.lV, eu, eg]
    simp only [ite_true, ev]
    change T.w₀ * T.l ^ 2 * _ - _ + _ - _ = T.w₀ * T.l ^ 2 * _ - _ + _ - _ + _ + _
    rw [mul_assoc 2 (L s T q), hL0, eL]
    linear_combination (-(s * T.w₀ * T.l ^ 2 * bf (T.X q) * (dC s 0 p ((T.fr i).loc q) -
      th i * (T.fr i).k * dC s 1 p ((T.fr i).loc q)))) * σσ
  · rw [mV, ← eV 1, Fr.lV, Fr.lV, eu, eg]
    simp only [show (1 : Fin 2) ≠ 0 from by decide, ite_false]
    rw [mul_assoc 2 (L s T q), hL1, eL]
    linear_combination (-(s * T.w₀ * T.l ^ 2 * bf (T.X q) * (th i * dC s 1 p ((T.fr i).loc q)))) *
      σσ

end Th

end Confinement
