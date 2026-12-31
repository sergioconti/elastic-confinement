/-
Copyright (c) 2026 Sergio Conti, Francesco Maggi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sergio Conti, Francesco Maggi
-/
import Confinement.Strips.CapReturn

/-!
# The tent of a genuine edge

[CM], Section 7.2, "Outside the cuts", in the units of the edge. The tent is the image of
`|Y| ≤ 5/2 ξ(X)`, between the two points where `ξ = 0`. These are the sites (`Returned.tip_left`,
`Returned.tip_right`). Close to each site the tent is contained in a sector with an opening of the
order of `ε` (`Returned.tent_cone`), and it is close to the edge (`Returned.tent_near`). Outside of
the rounding, `|Y| ≥ ξ(X)`, the pair is the one of the sites, on the entire crease
(`Returned.out_left`, `Returned.out_right`).
-/

open Set Metric Filter Topology

namespace Confinement

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)

open Lift

namespace Th

variable {k : Cst} {T : Th k}

/-- **The width is below both of its linear parts.** -/
lemma ξ_le (hz : T.z = 0) (h1 : 0 ≤ T.sl) (h2 : 0 ≤ T.sr)
    (x : ℝ) : T.ξ x ≤ T.ε * (1 + T.sl * x) ∧ T.ξ x ≤ T.ε * (1 - T.sr * x) := by
  have hw := T.w₀_pos
  have hl := T.hl.ne'
  have hε := T.hε
  have e1 : T.w₀ * (x / T.w₀) = x := by field_simp
  obtain ⟨c1, -⟩ := rd_ge (by linarith : 0 < T.w₀ / 4) x
  have e : T.ξ x = T.ε * (1 + T.sl * x - (T.sl + T.sr) * rd (T.w₀ / 4) x) := by
    rw [ξ, ω, Tent.ξ, e1, hz]
    ring
  have p0 := pp_nonneg x
  have p1 : x ≤ pp x := le_max_left _ _
  have h3 : 0 ≤ rd (T.w₀ / 4) x := p0.trans c1
  have h4 : x ≤ rd (T.w₀ / 4) x := p1.trans c1
  rw [e]
  constructor <;> refine mul_le_mul_of_nonneg_left ?_ hε.le
  · have := mul_nonneg (add_nonneg h1 h2) h3
    linarith
  · have := mul_le_mul_of_nonneg_left h4 (add_nonneg h1 h2)
    linarith [mul_nonneg h2 h3, mul_nonneg h1 h3]

/-- The tent, with `c = 5/2`, and the smaller one which is removed from the other regions, with
`c = 9/4`. -/
def tent (T : Th k) (c : ℝ) : Set ℝ² :=
  {q | |q 1| ≤ c * T.ξ (q 0) ∧ 0 ≤ 1 + T.sl * q 0 ∧ 0 ≤ 1 - T.sr * q 0}

variable {n : ℕ} {d p₁ p₂ ω u u₂ h δ C Cδ : ℝ} {G : ℝ² → ℝ} {V : Fin 2 → ℝ² → ℝ} {Φ : ℝ² ≃ₜ ℝ²}
  {g : ℝ² → ℝ} {v : ℝ² → ℝ²} {R : Region} (H : Returned T d n p₁ p₂ ω u u₂ h δ C Cδ G V Φ g v R)

include H

lemma Returned.first (q : ℝ²) (h1 : |q 1| < 3 * T.ε) (h2 : (2 * n + 1) * T.w₀ ≤ |q 0|) :
    Φ q 0 = q 0 - u₂ / u * q 1 + Lift.cc u h * T.wG d p₁ p₂ ω u u₂ h q +
    Lift.cc u h ^ 2 / 4 * T.wZ d p₁ p₂ ω u u₂ h 0 q := by
  rw [(H.wide q h1 h2).1, Chg.map, Chg.s]
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, Chg.e_zero.2.1]
  change q 0 + (_ + _ * T.wZ d p₁ p₂ ω u u₂ h 0 q) * 1 = _
  ring

/-- **The pair of the first site** on the left, everywhere outside of the rounding. -/
theorem Returned.out_left {q : ℝ²} (h1 : |q 1| < 3 * T.ε) (h2 : q 0 ≤ -((2 * n + 1) * T.w₀))
    (h3 : T.ξ (q 0) ≤ |q 1|) : Φ q 0 + u₂ / u * q 1 - Lift.cc u h * d * |q 1| = q 0 ∧
    g (Φ q) = d * |(Φ q) 1| ∧ v (Φ q) = !₂[0, d ^ 2 * (Φ q) 1] := by
  have hw := T.w₀_pos
  have h0 : q 0 ≤ 0 := h2.trans (by have : 0 < (2 * (n : ℝ) + 1) * T.w₀ := by positivity
                                    linarith)
  have h4 : (2 * n + 1) * T.w₀ ≤ |q 0| := by rw [abs_of_nonpos h0]; linarith
  obtain ⟨k0, k1, k2⟩ := k_out h3 d
  have e0 : T.wG d p₁ p₂ ω u u₂ h q = d * |q 1| := by rw [wG, ite_eq_left h0, k0]
  have e1 : T.wZ d p₁ p₂ ω u u₂ h 0 q = 0 := by rw [wZ, ite_eq_left h0, k1]
  have e2 : T.wZ d p₁ p₂ ω u u₂ h 1 q = d ^ 2 * q 1 := by rw [wZ, ite_eq_left h0, k2]
  have f := H.first q h1 h4
  obtain ⟨-, f1, f2⟩ := H.wide q h1 h4
  refine ⟨by rw [f, e0, e1]; ring, ?_, ?_⟩
  · rw [f1, H.snd, Chg.sc, e0]
    change _ + _ * T.wZ d p₁ p₂ ω u u₂ h 0 q = _
    rw [e1]
    ring
  · rw [f2, H.snd, Chg.ve]
    change (!₂[T.wZ d p₁ p₂ ω u u₂ h 0 q,
      T.wZ d p₁ p₂ ω u u₂ h 1 q + _ * T.wZ d p₁ p₂ ω u u₂ h 0 q] : ℝ²) = _
    rw [e1, e2, mul_zero, add_zero]

/-- **The pair of the second site** on the right, everywhere outside of the rounding. -/
theorem Returned.out_right (hu : u ≠ 0) (hT : T₀ p₁ u h ≠ 0) {q : ℝ²}
    (h1 : |q 1| < 3 * T.ε) (h2 : (2 * n + 1) * T.w₀ ≤ q 0) (h3 : T.ξ (q 0) ≤ |q 1|) :
    T₀ p₁ u h ^ 2 * Φ q 0 + a' p₁ p₂ ω u u₂ h * q 1 - Lift.cc u h * d * T₀ p₁ u h * |q 1| - D₀ u h =
    q 0 ∧ g (Φ q) = gR d p₁ p₂ h |(Φ q) 1| (Φ q 0) (Φ q 1) ∧ v (Φ q) =
    !₂[vR₁ d p₁ p₂ ω u |(Φ q) 1| (Φ q 0) (Φ q 1), vR₂ d p₁ p₂ ω u₂ |(Φ q) 1| (Φ q 0) (Φ q 1)] := by
  have hw := T.w₀_pos
  have hp : 0 < (2 * (n : ℝ) + 1) * T.w₀ := by positivity
  have h0 : ¬q 0 ≤ 0 := by linarith
  have h4 : (2 * n + 1) * T.w₀ ≤ |q 0| := h2.trans (le_abs_self _)
  obtain ⟨k0, k1, k2⟩ := k_out h3 d
  -- the first coordinate
  obtain ⟨x, hx⟩ : ∃ x, x = (T₀ p₁ u h ^ 2)⁻¹ *
      (q 0 - a' p₁ p₂ ω u u₂ h * q 1 + Lift.cc u h * d * T₀ p₁ u h * |q 1| + D₀ u h) := ⟨_, rfl⟩
  have hx1 : T₀ p₁ u h ^ 2 * x =
      q 0 - a' p₁ p₂ ω u u₂ h * q 1 + Lift.cc u h * d * T₀ p₁ u h * |q 1| + D₀ u h := by
    rw [hx, mul_inv_cancel_left₀ (pow_ne_zero 2 hT)]
  have hX : q 0 = Lift.X (u₂ / u) (Lift.cc u h) x (q 1) (gR d p₁ p₂ h |q 1| x (q 1))
      (vR₁ d p₁ p₂ ω u |q 1| x (q 1)) := by
    rw [X_right hu, hx1]
    ring
  have r1 := H_right hu hT _ _ _ hX
  obtain ⟨r2, r3⟩ := Z_right hu hT _ _ _ hX
  obtain ⟨i1, i2, i3⟩ := Lift.inverse (u₂ / u) (Lift.cc u h) x (q 1) (gR d p₁ p₂ h |q 1| x (q 1))
      (vR₁ d p₁ p₂ ω u |q 1| x (q 1)) (vR₂ d p₁ p₂ ω u₂ |q 1| x (q 1))
  rw [← hX] at i1
  have e0 : T.wG d p₁ p₂ ω u u₂ h q =
      Lift.H (Lift.cc u h) (gR d p₁ p₂ h |q 1| x (q 1)) (vR₁ d p₁ p₂ ω u |q 1| x (q 1)) := by
    rw [wG, ite_eq_right h0, k0, r1]
    simp only [ga, ite_true, one_ne_zero, ite_false, Ap]
    ring
  have e1 : T.wZ d p₁ p₂ ω u u₂ h 0 q = vR₁ d p₁ p₂ ω u |q 1| x (q 1) := by
    rw [wZ, ite_eq_right h0, k1, k0, r2]
    simp only [ga, gm, ite_true, Cp₁]
    ring
  have e2 : T.wZ d p₁ p₂ ω u u₂ h 1 q =
      Z₂ (u₂ / u) (vR₁ d p₁ p₂ ω u |q 1| x (q 1)) (vR₂ d p₁ p₂ ω u₂ |q 1| x (q 1)) := by
    rw [wZ, ite_eq_right h0, k2, k0, r3]
    simp only [ga, gm, one_ne_zero, ite_false, Cp₂]
    ring
  have f := H.first q h1 h4
  rw [e0, e1, i1] at f
  obtain ⟨-, f1, f2⟩ := H.wide q h1 h4
  refine ⟨by rw [f, hx1]; ring, ?_, ?_⟩
  · rw [f1, H.snd, f, Chg.sc, e0]
    change _ + _ * T.wZ d p₁ p₂ ω u u₂ h 0 q = _
    rw [e1, i2]
  · rw [f2, H.snd, f, Chg.ve]
    change (!₂[T.wZ d p₁ p₂ ω u u₂ h 0 q,
      T.wZ d p₁ p₂ ω u u₂ h 1 q + _ * T.wZ d p₁ p₂ ω u u₂ h 0 q] : ℝ²) = _
    rw [e1, e2, i3]

/-- The change of coordinates is increasing in the direction of the edge. -/
theorem Returned.mono (hz : T.z = 0) (hl : 0 < T.sl) (hr : 0 ≤ T.sr) {y : ℝ}
    (hy : |y| < 3 * T.ε) : StrictMono fun t : ℝ ↦ Φ !₂[t, y] 0 := by
  have hc : Continuous fun t : ℝ ↦ Φ (!₂[t, y] : ℝ²) 0 := by fun_prop
  have hi : Function.Injective fun t : ℝ ↦ Φ (!₂[t, y] : ℝ²) 0 := fun t t' e ↦ by
    have e1 : Φ !₂[t, y] = Φ !₂[t', y] := by
      ext i
      revert i
      exact Fin.forall_fin_two.2 ⟨e, by rw [H.snd, H.snd]; rfl⟩
    simpa using congrArg (fun q : ℝ² ↦ q 0) (Φ.injective e1)
  rcases hc.strictMono_of_inj hi with hm | hm
  · exact hm
  exfalso
  have hw := T.w₀_pos
  obtain ⟨t, ht⟩ : ∃ t, t = -((2 * n + 1) * T.w₀ + 1 / T.sl) := ⟨_, rfl⟩
  have hp : 0 < 1 / T.sl := by positivity
  have hp' : 0 < (2 * (n : ℝ) + 1) * T.w₀ := by positivity
  have key : ∀ t' ≤ t, Φ (!₂[t', y] : ℝ²) 0 + u₂ / u * y - Lift.cc u h * d * |y| = t' :=
    fun t' h' ↦ by
    refine (H.out_left (q := !₂[t', y]) hy (by change t' ≤ _; linarith) ?_).1
    refine ((ξ_le hz hl.le hr t').1.trans ?_).trans (abs_nonneg _)
    refine mul_nonpos_of_nonneg_of_nonpos T.hε.le ?_
    have h5 : T.sl * t' ≤ T.sl * -(1 / T.sl) := mul_le_mul_of_nonneg_left (by linarith) hl.le
    rw [mul_neg, mul_one_div_cancel hl.ne'] at h5
    linarith
  have h1 := key t le_rfl
  have h2 := key (t - 1) (by linarith)
  have h3 : Φ (!₂[t, y] : ℝ²) 0 < Φ (!₂[t - 1, y] : ℝ²) 0 := hm (by linarith : t - 1 < t)
  linarith

/-- **The first tip.** -/
theorem Returned.tip_left (hz : T.z = 0) (hl : 0 < T.sl) (hr : 0 ≤ T.sr)
    (hw : (2 * n + 1) * T.w₀ * T.sl ≤ 1) : Φ !₂[-(1 / T.sl), 0] = !₂[-(1 / T.sl), 0] := by
  have h1 := (H.out_left (q := !₂[-(1 / T.sl), 0]) (by simp [T.hε]) (by
    change -(1 / T.sl) ≤ _
    rw [neg_le_neg_iff, le_div_iff₀ hl]
    exact hw) (by
    refine (ξ_le hz hl.le hr _).1.trans (le_of_eq ?_)
    change T.ε * (1 + T.sl * -(1 / T.sl)) = |(0 : ℝ)|
    rw [mul_neg, mul_one_div_cancel hl.ne']
    simp)).1
  ext i
  revert i
  refine Fin.forall_fin_two.2 ⟨?_, H.snd _⟩
  simpa using h1

/-- **The second tip.** -/
theorem Returned.tip_right (hz : T.z = 0) (hl : 0 ≤ T.sl) (hr : 0 < T.sr)
    (hw : (2 * n + 1) * T.w₀ * T.sr ≤ 1) (hu : u ≠ 0) (hT : T₀ p₁ u h ≠ 0) {x : ℝ}
    (hx : 1 / T.sr = T₀ p₁ u h ^ 2 * x - D₀ u h) : Φ !₂[1 / T.sr, 0] = !₂[x, 0] := by
  have h1 := (H.out_right hu hT (q := !₂[1 / T.sr, 0]) (by simp [T.hε]) (by
    change _ ≤ 1 / T.sr
    rw [le_div_iff₀ hr]
    exact hw) (by
    refine (ξ_le hz hl hr.le _).2.trans (le_of_eq ?_)
    change T.ε * (1 - T.sr * (1 / T.sr)) = |(0 : ℝ)|
    rw [mul_one_div_cancel hr.ne']
    simp)).1
  have h2 : T₀ p₁ u h ^ 2 * Φ !₂[1 / T.sr, 0] 0 = T₀ p₁ u h ^ 2 * x := by
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, abs_zero,
      mul_zero, add_zero, sub_zero] at h1
    linarith
  ext i
  revert i
  exact Fin.forall_fin_two.2 ⟨mul_left_cancel₀ (pow_ne_zero 2 hT) h2, H.snd _⟩

/-- **The tent is contained in thin sectors** with the tips as vertices. -/
theorem Returned.tent_cone (hz : T.z = 0) (hl : 0 < T.sl) (hr : 0 < T.sr) {c : ℝ} (hc : 0 ≤ c)
    {q : ℝ²} (hq : q ∈ T.tent c) : |Φ q 1| ≤ 2 * c * T.ε * T.sl * ‖Φ q - Φ !₂[-(1 / T.sl), 0]‖ ∧
    |Φ q 1| ≤ 2 * c * T.ε * T.sr * ‖Φ q - Φ !₂[1 / T.sr, 0]‖ := by
  obtain ⟨h1, h2, h3⟩ := hq
  have hε := T.hε
  obtain ⟨x1, x2⟩ := ξ_le hz hl.le hr.le (q 0)
  have n0 : ∀ z : ℝ², |z 0| ≤ ‖z‖ := fun z ↦ by simpa using PiLp.norm_apply_le z 0
  rw [H.snd]
  constructor
  · have b1 := (H.bilip q !₂[-(1 / T.sl), 0]).1
    have b2 : q 0 + 1 / T.sl ≤ ‖q - !₂[-(1 / T.sl), 0]‖ := by
      refine le_trans ?_ ((le_abs_self _).trans (n0 _))
      simp
    have e : 1 + T.sl * q 0 = T.sl * (q 0 + 1 / T.sl) := by field_simp; ring
    rw [e] at x1
    calc |q 1| ≤ c * (T.ε * (T.sl * (q 0 + 1 / T.sl))) := h1.trans (by gcongr)
      _ ≤ c * (T.ε * (T.sl * (2 * ‖Φ q - Φ !₂[-(1 / T.sl), 0]‖))) := by gcongr; linarith
      _ = _ := by ring
  · have b1 := (H.bilip q !₂[1 / T.sr, 0]).1
    have b2 : 1 / T.sr - q 0 ≤ ‖q - !₂[1 / T.sr, 0]‖ := by
      refine le_trans ?_ ((neg_le_abs _).trans (n0 _))
      simp
    have e : 1 - T.sr * q 0 = T.sr * (1 / T.sr - q 0) := by field_simp
    rw [e] at x2
    calc |q 1| ≤ c * (T.ε * (T.sr * (1 / T.sr - q 0))) := h1.trans (by gcongr)
      _ ≤ c * (T.ε * (T.sr * (2 * ‖Φ q - Φ !₂[1 / T.sr, 0]‖))) := by gcongr; linarith
      _ = _ := by ring

/-- **The tent is close to the edge.** -/
theorem Returned.tent_near (hz : T.z = 0) (hl : 0 < T.sl) (hr : 0 < T.sr) {c : ℝ} (hc : 0 ≤ c)
    {q : ℝ²} (hq : q ∈ T.tent c) : ∃ x ∈ Icc (Φ !₂[-(1 / T.sl), 0] 0) (Φ !₂[1 / T.sr, 0] 0),
    Φ !₂[q 0, 0] = !₂[x, 0] ∧ ‖Φ q - !₂[x, 0]‖ ≤ 2 * |q 1| ∧ |q 1| ≤ c * T.ε := by
  obtain ⟨h1, h2, h3⟩ := hq
  have hε := T.hε
  have hm := H.mono hz hl hr.le (y := 0) (by simpa using hε)
  have e : Φ !₂[q 0, 0] = !₂[Φ !₂[q 0, 0] 0, 0] := by
    ext i
    revert i
    exact Fin.forall_fin_two.2 ⟨rfl, H.snd _⟩
  refine ⟨Φ !₂[q 0, 0] 0, ⟨hm.monotone ?_, hm.monotone ?_⟩, e, ?_, ?_⟩
  · have : T.sl * -(1 / T.sl) ≤ T.sl * q 0 := by rw [mul_neg, mul_one_div_cancel hl.ne']; linarith
    exact le_of_mul_le_mul_left this hl
  · have : T.sr * q 0 ≤ T.sr * (1 / T.sr) := by rw [mul_one_div_cancel hr.ne']; linarith
    exact le_of_mul_le_mul_left this hr
  · rw [← e]
    refine (H.bilip _ _).2.trans (mul_le_mul_of_nonneg_left (le_of_eq ?_) zero_le_two)
    have : q - !₂[q 0, 0] = !₂[0, q 1] := by
      ext i
      revert i
      exact Fin.forall_fin_two.2 ⟨by simp, by simp⟩
    rw [this, EuclideanSpace.norm_eq, Fin.sum_univ_two]
    simp [Real.sqrt_sq_eq_abs]
  · obtain ⟨x1, x2⟩ := ξ_le hz hl.le hr.le (q 0)
    refine h1.trans (mul_le_mul_of_nonneg_left ?_ hc)
    rcases le_total (q 0) 0 with h | h
    · refine x1.trans (mul_le_of_le_one_right hε.le ?_)
      linarith [mul_nonpos_of_nonneg_of_nonpos hl.le h]
    · refine x2.trans (mul_le_of_le_one_right hε.le ?_)
      linarith [mul_nonneg hr.le h]

/-- The width at the teeth. -/
lemma Returned.ξ_mid (hz : T.z = 0) (h1 : 0 ≤ T.sl) (h2 : 0 ≤ T.sr) {x : ℝ}
    (hx : |x| ≤ (2 * n + 1) * T.w₀) : 9 / 10 * T.ε ≤ T.ξ x ∧ T.ξ x ≤ T.ε := by
  have hw := T.w₀_pos
  have hl := T.hl.ne'
  have hε := T.hε
  have hΛ := k.hΛ
  have hs1 : T.sl ≤ k.Λ := (le_abs_self _).trans T.hsl
  have hs2 : T.sr ≤ k.Λ := (le_abs_self _).trans T.hsr
  have hc : k.Λ * ((2 * n + 1) * T.w₀) ≤ 1 / 40 := by
    calc _ ≤ k.Λ * (1 / (40 * k.Λ)) := mul_le_mul_of_nonneg_left H.cut (by linarith)
      _ = _ := by field_simp
  have hn : (0 : ℝ) ≤ n * T.w₀ := by positivity
  obtain ⟨x1, x2⟩ := abs_le.1 hx
  constructor
  · obtain ⟨-, c1⟩ := rd_ge (by linarith : 0 < T.w₀ / 4) x
    have p0 : pp x ≤ (2 * n + 1) * T.w₀ := max_le x2 (by linarith)
    have e1 : T.w₀ * (x / T.w₀) = x := by field_simp
    have e : T.ξ x = T.ε * (1 + T.sl * x - (T.sl + T.sr) * rd (T.w₀ / 4) x) := by
      rw [ξ, Th.ω, Tent.ξ, e1, hz]
      ring
    have b1 : (T.sl + T.sr) * rd (T.w₀ / 4) x ≤ (k.Λ + k.Λ) * (5 / 4 * ((2 * n + 1) * T.w₀)) := by
      have r0 : 0 ≤ rd (T.w₀ / 4) x := (pp_nonneg x).trans (rd_ge (by linarith : 0 < T.w₀ / 4) x).1
      refine mul_le_mul (add_le_add hs1 hs2) ?_ r0 (by linarith)
      linarith
    have b2 : T.sl * -x ≤ k.Λ * ((2 * n + 1) * T.w₀) := by
      calc T.sl * -x ≤ T.sl * ((2 * n + 1) * T.w₀) := mul_le_mul_of_nonneg_left (by linarith) h1
        _ ≤ _ := by gcongr
    rw [e, mul_comm]
    refine mul_le_mul_of_nonneg_left ?_ hε.le
    linarith
  · obtain ⟨y1, y2⟩ := ξ_le hz h1 h2 x
    rcases le_total x 0 with h | h
    · refine y1.trans (mul_le_of_le_one_right hε.le ?_)
      linarith [mul_nonpos_of_nonneg_of_nonpos h1 h]
    · refine y2.trans (mul_le_of_le_one_right hε.le ?_)
      linarith [mul_nonneg h2 h]

/-- **The first ruling** `Φ₁ + (u₂ / u) y - c d |y| + W = 0`: the value has the sign of `q₀ + W`. -/
theorem Returned.sign_left (hz : T.z = 0) (hl : 0 < T.sl) (hr : 0 ≤ T.sr) {q : ℝ²}
    (h1 : |q 1| < 3 * T.ε) (h2 : T.ε ≤ |q 1|) : -((2 * n + 1) * T.w₀) < q 0 ↔
    0 < Φ q 0 + u₂ / u * q 1 - Lift.cc u h * d * |q 1| + (2 * n + 1) * T.w₀ := by
  have hw := T.w₀_pos
  have hp : 0 < (2 * (n : ℝ) + 1) * T.w₀ := by positivity
  have hm := H.mono hz hl hr h1
  have b := (H.out_left (q := !₂[-((2 * n + 1) * T.w₀), q 1]) h1 le_rfl (((H.ξ_mid hz hl.le hr
      (by change |-((2 * n + 1) * T.w₀)| ≤ _; rw [abs_neg, abs_of_pos hp])).2).trans h2)).1
  change Φ !₂[-((2 * n + 1) * T.w₀), q 1] 0 + u₂ / u * q 1 - Lift.cc u h * d * |q 1| =
    -((2 * n + 1) * T.w₀) at b
  have e : q = !₂[q 0, q 1] := by
    ext i
    revert i
    exact Fin.forall_fin_two.2 ⟨rfl, rfl⟩
  have k := hm.lt_iff_lt (a := -((2 * n + 1) * T.w₀)) (b := q 0)
  dsimp only at k
  rw [← k, ← e]
  constructor <;> intro h5 <;> linarith

/-- **The last ruling**, in the same way. -/
theorem Returned.sign_right (hz : T.z = 0) (hl : 0 < T.sl) (hr : 0 ≤ T.sr)
    (hu : u ≠ 0) (hT : 0 < T₀ p₁ u h) {q : ℝ²} (h1 : |q 1| < 3 * T.ε)
    (h2 : T.ε ≤ |q 1|) : (2 * n + 1) * T.w₀ < q 0 ↔ (2 * n + 1) * T.w₀ < T₀ p₁ u h ^ 2 * Φ q 0 +
    a' p₁ p₂ ω u u₂ h * q 1 - Lift.cc u h * d * T₀ p₁ u h * |q 1| - D₀ u h := by
  have hw := T.w₀_pos
  have hp : 0 < (2 * (n : ℝ) + 1) * T.w₀ := by positivity
  have hm := H.mono hz hl hr h1
  have b := (H.out_right hu hT.ne' (q := !₂[(2 * n + 1) * T.w₀, q 1]) h1 le_rfl
    (((H.ξ_mid hz hl.le hr (by change |(2 * n + 1) * T.w₀| ≤ _; rw [abs_of_pos hp])).2).trans h2)).1
  change T₀ p₁ u h ^ 2 * Φ !₂[(2 * n + 1) * T.w₀, q 1] 0 + a' p₁ p₂ ω u u₂ h * q 1 -
    Lift.cc u h * d * T₀ p₁ u h * |q 1| - D₀ u h = (2 * n + 1) * T.w₀ at b
  have e : q = !₂[q 0, q 1] := by
    ext i
    revert i
    exact Fin.forall_fin_two.2 ⟨rfl, rfl⟩
  have k := hm.lt_iff_lt (a := (2 * n + 1) * T.w₀) (b := q 0)
  dsimp only at k
  have hT2 : 0 < T₀ p₁ u h ^ 2 := by positivity
  rw [← k, ← e, ← mul_lt_mul_iff_right₀ hT2]
  constructor <;> intro h5 <;> linarith

/-- **The crease outside of the rounding**, `20/9 ξ ≤ |y| < 3 ε`. The point is before the first
ruling, with the pair of the first site; or between the two rulings, at the distance `2 ε` from the
axis, where the pair agrees with the strips; or after the last ruling, with the pair of the second
site. -/
theorem Returned.outer' (hz : T.z = 0) (hl : 0 < T.sl) (hr : 0 < T.sr) (hu : u ≠ 0)
    (hT : 0 < T₀ p₁ u h) {q : ℝ²} (h1 : |q 1| < 3 * T.ε) (h4 : T.ξ (q 0) ≤ |q 1|)
    (h9 : 20 / 9 * T.ξ (q 0) ≤ |q 1|) : (Φ q 0 + u₂ / u * q 1 - Lift.cc u h * d * |q 1| +
    (2 * n + 1) * T.w₀ ≤ 0 ∧ g (Φ q) = d * |(Φ q) 1| ∧ v (Φ q) = !₂[0, d ^ 2 * (Φ q) 1]) ∨
    (0 ≤ Φ q 0 + u₂ / u * q 1 - Lift.cc u h * d * |q 1| + (2 * n + 1) * T.w₀ ∧
    T₀ p₁ u h ^ 2 * Φ q 0 + a' p₁ p₂ ω u u₂ h * q 1 - Lift.cc u h * d * T₀ p₁ u h * |q 1| - D₀ u h ≤
    (2 * n + 1) * T.w₀ ∧ q ∈ T.bx ∧ 2 * T.ε ≤ |q 1|) ∨ ((2 * n + 1) * T.w₀ ≤
    T₀ p₁ u h ^ 2 * Φ q 0 + a' p₁ p₂ ω u u₂ h * q 1 - Lift.cc u h * d * T₀ p₁ u h * |q 1| - D₀ u h ∧
    g (Φ q) = gR d p₁ p₂ h |(Φ q) 1| (Φ q 0) (Φ q 1) ∧ v (Φ q) =
    !₂[vR₁ d p₁ p₂ ω u |(Φ q) 1| (Φ q 0) (Φ q 1), vR₂ d p₁ p₂ ω u₂ |(Φ q) 1| (Φ q 0) (Φ q 1)]) := by
  have hε := T.hε
  have hw := T.w₀_pos
  have hΛ := k.hΛ
  have hp : 0 < (2 * (n : ℝ) + 1) * T.w₀ := by positivity
  rcases le_or_gt (q 0) (-((2 * n + 1) * T.w₀)) with c1 | c1
  · obtain ⟨a1, a2⟩ := H.out_left h1 c1 h4
    exact .inl ⟨by linarith, a2⟩
  rcases le_or_gt ((2 * n + 1) * T.w₀) (q 0) with c2 | c2
  · obtain ⟨a1, a2⟩ := H.out_right hu hT.ne' h1 c2 h4
    exact .inr (.inr ⟨by linarith, a2⟩)
  · have c3 : |q 0| ≤ (2 * n + 1) * T.w₀ := abs_le.2 ⟨c1.le, c2.le⟩
    have c4 := (H.ξ_mid hz hl.le hr.le c3).1
    have c5 : 2 * T.ε ≤ |q 1| := by linarith
    have c6 : T.ε ≤ |q 1| := by linarith
    refine .inr (.inl ⟨((H.sign_left hz hl hr.le h1 c6).1 c1).le, ?_, ⟨?_, h1⟩, c5⟩)
    · by_contra! h5
      exact c2.not_gt ((H.sign_right hz hl hr.le hu hT h1 c6).2 h5)
    · refine (c3.trans H.cut).trans_lt (one_div_lt_one_div_of_lt (by positivity) (by linarith))

/-- **The part of the tent outside of the rounding**, `9/4 ξ ≤ |y| ≤ 5/2 ξ`. It is before the first
ruling, with the pair of the first site; or between the two rulings, at the distance `2 ε` from the
axis, where the pair agrees with the strips; or after the last ruling, with the pair of the second
site. -/
theorem Returned.outer (hz : T.z = 0) (hl : 0 < T.sl) (hr : 0 < T.sr) (hu : u ≠ 0)
    (hT : 0 < T₀ p₁ u h) {q : ℝ²} (hq : q ∈ T.tent (5 / 2)) (h9 : 9 / 4 * T.ξ (q 0) ≤ |q 1|) :
    (Φ q 0 + u₂ / u * q 1 - Lift.cc u h * d * |q 1| + (2 * n + 1) * T.w₀ ≤ 0 ∧
    g (Φ q) = d * |(Φ q) 1| ∧ v (Φ q) = !₂[0, d ^ 2 * (Φ q) 1]) ∨
    (0 ≤ Φ q 0 + u₂ / u * q 1 - Lift.cc u h * d * |q 1| + (2 * n + 1) * T.w₀ ∧
    T₀ p₁ u h ^ 2 * Φ q 0 + a' p₁ p₂ ω u u₂ h * q 1 - Lift.cc u h * d * T₀ p₁ u h * |q 1| - D₀ u h ≤
    (2 * n + 1) * T.w₀ ∧ q ∈ T.bx ∧ 2 * T.ε ≤ |q 1|) ∨ ((2 * n + 1) * T.w₀ ≤
    T₀ p₁ u h ^ 2 * Φ q 0 + a' p₁ p₂ ω u u₂ h * q 1 - Lift.cc u h * d * T₀ p₁ u h * |q 1| - D₀ u h ∧
    g (Φ q) = gR d p₁ p₂ h |(Φ q) 1| (Φ q 0) (Φ q 1) ∧ v (Φ q) =
    !₂[vR₁ d p₁ p₂ ω u |(Φ q) 1| (Φ q 0) (Φ q 1), vR₂ d p₁ p₂ ω u₂ |(Φ q) 1| (Φ q 0) (Φ q 1)]) := by
  obtain ⟨-, -, -, -, h3⟩ := H.tent_near hz hl hr (by norm_num) hq
  have h0 : 0 ≤ T.ξ (q 0) := by linarith [hq.1, abs_nonneg (q 1)]
  have hε := T.hε
  exact H.outer' hz hl hr hu hT (by linarith) (by linarith) (by linarith)

end Th

end Confinement
