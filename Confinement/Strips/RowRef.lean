/-
Copyright (c) 2026 Sergio Conti, Francesco Maggi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sergio Conti, Francesco Maggi
-/
import Confinement.Strips.EdgeStrip
import Confinement.Strips.Row
import Confinement.Strips.StripDiff

/-!
# The row of teeth and the unperturbed strip

For `P = 0` the pair of Lemma 6.2 is the chain of teeth, with explicit formulas. Outside of the cap,
`|y| ≥ 2 ε`, the row of teeth agrees with it (`Th.Row.ref`), and near the end of the middle tooth
the scalars agree to second order (`Th.Row.ref_near`).
-/

open Set MeasureTheory intervalIntegral Filter Topology

namespace Confinement

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)

namespace Sd

open Six Ruled Bx

variable {n : ℕ}

lemma hy_zero (q : ℝ²) : ∃ S, Hy S 0 (|q 1| + 1) 0 ∧ |q 1| < |q 1| + 1 := by
  obtain ⟨S, hS, h⟩ := exists_ql_bound
  exact ⟨S, ⟨hS, h, by simp, by linarith [abs_nonneg (q 1)], by simp⟩, by linarith⟩

lemma pc_eq (x : ℝ) : pc n x = ∑ m ∈ Finset.Icc (-(n : ℤ)) n, bb (x - 2 * m) := chain_slope n x

lemma sq_sum (x : ℝ) : (∑ m ∈ Finset.Icc (-(n : ℤ)) n, bb (x - 2 * m)) ^ 2 =
    ∑ m ∈ Finset.Icc (-(n : ℤ)) n, bb (x - 2 * m) ^ 2 := by
  by_cases h : ∃ m ∈ Finset.Icc (-(n : ℤ)) n, bb (x - 2 * m) ≠ 0
  · obtain ⟨m, hm, h1⟩ := h
    have h2 : ∀ k : ℤ, k ≠ m → bb (x - 2 * k) = 0 := fun k hk ↦ by
      by_contra h3
      have a1 := abs_lt.1 (not_le.1 fun h ↦ h1 (bb_zero h))
      have a2 := abs_lt.1 (not_le.1 fun h ↦ h3 (bb_zero h))
      have a3 : (k : ℝ) - m < 1 := by linarith
      have a4 : (m : ℝ) - k < 1 := by linarith
      have b1 : k - m < 1 := by exact_mod_cast a3
      have b2 : m - k < 1 := by exact_mod_cast a4
      omega
    rw [Finset.sum_eq_single_of_mem m hm fun k _ hk ↦ h2 k hk,
      Finset.sum_eq_single_of_mem m hm fun k _ hk ↦ by rw [h2 k hk]; norm_num]
  · push Not at h
    rw [Finset.sum_eq_zero h, Finset.sum_eq_zero fun m hm ↦ by rw [h m hm]; norm_num]
    norm_num

/-- **The chain of teeth**: explicit formulas for the unperturbed strip. -/
theorem zero_eq (q : ℝ²) : Fh n 0 q = chainΦ n (q 0) ∧
    Wh n 0 0 q = ∑ m ∈ Finset.Icc (-(n : ℤ)) n, bR (q 0 - 2 * m) ∧ Wh n 0 1 q = 0 := by
  obtain ⟨S, H, hq⟩ := hy_zero q
  obtain ⟨p, hp⟩ : ∃ p : ℝ², p = !₂[-(2 * (n : ℝ) + 1), q 1] := ⟨_, rfl⟩
  have p0 : p 0 = -(2 * n + 1) := by rw [hp]; rfl
  have p1 : p 1 = q 1 := by rw [hp]; rfl
  have hs : ∀ z ∈ segment ℝ p q, |z 1| < |q 1| + 1 := by
    rintro z ⟨s, t, -, -, hst, rfl⟩
    change |s * p 1 + t * q 1| < _
    rwa [p1, ← add_mul, hst, one_mul]
  have hv : par (ql (0 : Six.Par).2) p ≤ -(2 * n + 1) := by
    have := v_zero H (q := p) (by rwa [p1])
    rw [p0] at this
    exact this.le
  have hm : ∀ m ∈ Finset.Icc (-(n : ℤ)) n, p 0 - 2 * m ≤ -1 := fun m hm ↦ by
    rw [p0]
    linarith [(mem_chain n hm).1]
  have hd : ∀ {f f' : ℝ → ℝ} (_ : ∀ x, HasDerivAt f (f' x) x) (z : ℝ²),
      HasFDerivAt (fun z : ℝ² ↦ ∑ m ∈ Finset.Icc (-(n : ℤ)) n, f (z 0 - 2 * m))
      ((∑ m ∈ Finset.Icc (-(n : ℤ)) n, f' (z 0 - 2 * m)) • co 0) z := fun {f f'} h z ↦ by
      have h1 : HasDerivAt (fun x : ℝ ↦ ∑ m ∈ Finset.Icc (-(n : ℤ)) n, f (x - 2 * m))
          (∑ m ∈ Finset.Icc (-(n : ℤ)) n, f' (z 0 - 2 * m)) (z 0) :=
        HasDerivAt.fun_sum fun m _ ↦ (h _).comp_sub_const _ _
      exact HasDerivAt.comp_hasFDerivAt (f := fun z : ℝ² ↦ z 0) z h1 (hasFDerivAt_co 0 z)
  have hD := H.dens (n := n)
  refine ⟨?_, ?_, ?_⟩
  · have h1 :=
      const_of_grad (f := fun z ↦ Fh n 0 z - chainΦ n (z 0)) (q := q) (q' := p) fun z hz ↦ by
      refine ((hasF (n := n) H (hs z hz)).1.sub (hd bf_deriv z)).congr_fderiv ?_
      rw [pc_eq]
      module
    have h2 : Fh n 0 p = 0 := hD.F_left H.ord hv
    have h3 : chainΦ n (p 0) = 0 :=
      Finset.sum_eq_zero fun m hm' ↦ bf_zero (le_abs.2 (.inr (by linarith [hm m hm'])))
    simp only [h2, h3, sub_zero] at h1
    linarith
  · have h1 := const_of_grad (f := fun z ↦ Wh n 0 0 z -
        ∑ m ∈ Finset.Icc (-(n : ℤ)) n, bR (z 0 - 2 * m)) (q := q) (q' := p) fun z hz ↦ by
      refine ((hasW (n := n) H (hs z hz) 0).sub (hd bR_deriv z)).congr_fderiv ?_
      obtain ⟨g1, g2, -⟩ := w_zero (n := n) H (hs z hz)
      rw [g1, g2, pc_eq, sq_sum]
      module
    have h2 : Wh n 0 0 p = 0 := (hD.dens H.ord 0).F_left H.ord hv
    have h3 : ∑ m ∈ Finset.Icc (-(n : ℤ)) n, bR (p 0 - 2 * m) = 0 :=
      Finset.sum_eq_zero fun m hm' ↦ Th.bR_left (hm m hm')
    simp only [h2, h3, sub_zero] at h1
    linarith
  · have h1 := const_of_grad (f := Wh n 0 1) (q := q) (q' := p) fun z hz ↦ by
      refine (hasW (n := n) H (hs z hz) 1).congr_fderiv ?_
      obtain ⟨-, -, g1, g2⟩ := w_zero (n := n) H (hs z hz)
      rw [g1, g2]
      module
    rw [h1]
    exact (hD.dens H.ord 1).F_left H.ord hv

end Sd

namespace Edge

variable {n : ℕ} {d ν σ w l : ℝ}

lemma sc (w : ℝ) (q : ℝ²) (j : Fin 2) : (w⁻¹ • q) j = q j / w := by
  change w⁻¹ * q j = _
  rw [inv_mul_eq_div]

/-- The unperturbed strip in edge units. -/
lemma zero_eq (q : ℝ²) : G n d ν σ w l 0 q = ν * d * q 1 + σ * (w * l) * chainΦ n (q 0 / w) ∧
    Z n d ν σ w l 0 0 q = w * l ^ 2 * ∑ m ∈ Finset.Icc (-(n : ℤ)) n, bR (q 0 / w - 2 * m) ∧
    Z n d ν σ w l 0 1 q = d ^ 2 * q 1 + 2 * ν * d * (σ * (w * l) * chainΦ n (q 0 / w)) := by
  obtain ⟨h1, h2, h3⟩ := Sd.zero_eq (n := n) (w⁻¹ • q)
  rw [sc] at h1 h2
  have hF : F n σ w l 0 q = σ * (w * l) * chainΦ n (q 0 / w) := by
    rw [F]
    exact congrArg _ h1
  refine ⟨by rw [G, hF], ?_, ?_⟩
  · rw [Z, W, ite_eq_left rfl, add_zero]
    exact congrArg _ h2
  · have h3' : W n w l 0 1 q = 0 := by
      rw [W]
      exact (congrArg _ h3).trans (mul_zero _)
    rw [Z, h3', hF, ite_eq_right one_ne_zero]
    ring

end Edge

namespace Th

open Bx

variable {k : Cst} {T : Th k} {n : ℕ} {c C A K : ℝ} {G : ℝ² → ℝ} {V : Fin 2 → ℝ² → ℝ}

lemma sgn_of {ν y : ℝ} (hν : ν = 1 ∨ ν = -1) (h : 0 < ν * y) : |y| = ν * y ∧ ss y = ν := by
  rcases hν with rfl | rfl
  · rw [one_mul] at h ⊢
    exact ⟨abs_of_pos h, by rw [ss, ite_eq_left h.le]⟩
  · have : y < 0 := by linarith
    exact ⟨by rw [abs_of_neg this]; ring, by rw [ss, ite_eq_right (by linarith)]⟩

/-- Outside of the row and of the strip the crease is a cylinder. -/
lemma crease_far_out (hz : T.z = 0) {q : ℝ²} (hq : |q 0| ≤ 1 / (4 * k.Λ)) (h : T.w₀ / 4 ≤ |q 0|)
    (hy : 2 * T.ε ≤ |q 1|) : T.H q = T.d * |q 1| ∧ T.Z 0 q = 0 ∧ T.Z 1 q = T.d ^ 2 * q 1 := by
  obtain ⟨s, -, a2, -, a4⟩ := T.width hz hq h
  obtain ⟨b1, b2⟩ := abs_le.1 a2
  have hε := T.hε
  have hξ : 0 < T.ξ (q 0) := by rw [a4]; exact mul_pos hε (by linarith)
  have hτ : 1 ≤ |T.τ q| := by
    rw [τ, abs_div, abs_of_pos hξ, le_div_iff₀ hξ, a4]
    nlinarith
  obtain ⟨a1, a3⟩ := T.P.out _ hτ
  refine ⟨?_, ?_, ?_⟩
  · change T.d * (T.ξ (q 0) * T.A (T.τ q)) = _
    rw [a1, τ, abs_div, abs_of_pos hξ]
    field_simp
  · change T.d ^ 2 *
      (T.ξ (q 0) * T.ξ₁ (q 0) * (T.A (T.τ q) ^ 2 - T.τ q ^ 2 - T.τ q * T.Ψ (T.τ q))) = 0
    rw [a1, a3, sq_abs]
    ring
  · change T.d ^ 2 * (q 1 + T.ξ (q 0) * T.Ψ (T.τ q)) = _
    rw [a3]
    ring

/-- **Outside of the cap the row of teeth is the unperturbed strip.** -/
theorem Row.ref (h : Row T n c C A K G V) (hz : T.z = 0) {ν : ℝ} (hν : ν = 1 ∨ ν = -1)
    {q : ℝ²} (hq : |q 0| ≤ 1 / (4 * k.Λ)) (hy : 2 * T.ε ≤ ν * q 1) :
    G q = Edge.G n T.d ν T.σ T.w₀ T.l 0 q ∧ ∀ j, V j q = Edge.Z n T.d ν T.σ T.w₀ T.l 0 j q := by
  have hw := T.w₀_pos
  have hε := T.hε
  have hn : (0 : ℝ) ≤ n := n.cast_nonneg
  obtain ⟨s1, s2⟩ := sgn_of hν (by linarith : 0 < ν * q 1)
  have hy' : 2 * T.ε ≤ |q 1| := by rwa [s1]
  obtain ⟨e1, e2, e3⟩ :=
    Edge.zero_eq (n := n) (d := T.d) (ν := ν) (σ := T.σ) (w := T.w₀) (l := T.l) q
  rcases le_or_gt |q 0| ((2 * n + 1) * T.w₀) with hx | hx
  · obtain ⟨f1, f2, f3⟩ := h.strip q hx hy'
    refine ⟨by rw [f1, e1, s1]; ring,
      Fin.forall_fin_two.2 ⟨by rw [f2, e2], by rw [f3, e3, s2]; ring⟩⟩
  · have hx4 : T.w₀ / 4 ≤ |q 0| := by nlinarith
    obtain ⟨g1, g2, g3⟩ := crease_far_out hz hq hx4 hy'
    have hdiv : 2 * (n : ℝ) + 1 < |q 0 / T.w₀| := by rwa [abs_div, abs_of_pos hw, lt_div_iff₀ hw]
    rcases lt_abs.1 hx with hp | hp
    · have hp' : 2 * (n : ℝ) + 1 < q 0 / T.w₀ := by rwa [lt_div_iff₀ hw]
      obtain ⟨f1, f2⟩ := h.right q hp.le
      have hm : ∀ m ∈ Finset.Icc (-(n : ℤ)) n, 1 ≤ q 0 / T.w₀ - 2 * m :=
        fun m hm ↦ by linarith [(mem_chain n hm).2]
      have k1 : chainΦ n (q 0 / T.w₀) = 0 :=
        Finset.sum_eq_zero fun m hm' ↦ bf_zero ((hm m hm').trans (le_abs_self _))
      have k2 : ∑ m ∈ Finset.Icc (-(n : ℤ)) n, bR (q 0 / T.w₀ - 2 * m) = (2 * n + 1) / 6 := by
        rw [Finset.sum_congr rfl fun m hm' ↦ bR_right (hm m hm'), Finset.sum_const, Int.card_Icc,
          nsmul_eq_mul]
        have : (((n : ℤ) + 1 - -n).toNat : ℝ) = 2 * n + 1 := by
          rw [show (n : ℤ) + 1 - -n = ((2 * n + 1 : ℕ) : ℤ) by push_cast; ring, Int.toNat_natCast]
          push_cast
          ring
        rw [this]
        ring
      refine ⟨by rw [f1, g1, e1, s1, k1]; ring, Fin.forall_fin_two.2 ⟨?_, ?_⟩⟩
      · rw [f2, g2, e2, k2, stp, ite_eq_left rfl]
        ring
      · rw [f2, g3, e3, k1, stp, ite_eq_right one_ne_zero]
        ring
    · have hp' : q 0 / T.w₀ < -(2 * (n : ℝ) + 1) := by rw [div_lt_iff₀ hw]; linarith
      obtain ⟨f1, f2⟩ := h.left q (by linarith)
      have hm : ∀ m ∈ Finset.Icc (-(n : ℤ)) n, q 0 / T.w₀ - 2 * m ≤ -1 :=
        fun m hm ↦ by linarith [(mem_chain n hm).1]
      have k1 : chainΦ n (q 0 / T.w₀) = 0 :=
        Finset.sum_eq_zero fun m hm' ↦ bf_zero (le_abs.2 (.inr (by linarith [hm m hm'])))
      have k2 : ∑ m ∈ Finset.Icc (-(n : ℤ)) n, bR (q 0 / T.w₀ - 2 * m) = 0 :=
        Finset.sum_eq_zero fun m hm' ↦ bR_left (hm m hm')
      refine ⟨by rw [f1, g1, e1, s1, k1]; ring, Fin.forall_fin_two.2 ⟨?_, ?_⟩⟩
      · rw [f2, g2, e2, k2]
        ring
      · rw [f2, g3, e3, k1]
        ring

/-- The middle tooth. -/
def mid (n : ℕ) : Jx n := ⟨0, by simp⟩

lemma mid_eq (q : ℝ²) : T.Xi (mid n) q = q 0 / T.w₀ ∧ T.shi (mid n) q = q := by
  constructor
  · rw [Xi_eq, mid]
    simp
  · rw [shi, sh, cc, mid]
    simp

/-- In the strip of the middle tooth the cylinder is the unperturbed strip. -/
lemma mid_ref {ν : ℝ} (hν : ν = 1 ∨ ν = -1) {q : ℝ²}
    (hX : |q 0 / T.w₀| ≤ 1 / 2) (hy : 0 ≤ ν * q 1) :
    (T.tooth (mid n)).cG (T.shi (mid n) q) = Edge.G n T.d ν T.σ T.w₀ T.l 0 q := by
  have ha : |q 1| = ν * q 1 := by
    rw [← abs_of_nonneg hy, abs_mul]
    rcases hν with rfl | rfl <;> simp
  rw [(mid_eq q).2, (Edge.zero_eq q).1, chainΦ, chain_mid n (fun X h ↦ bf_zero h.le) hX, cG, ha]
  change T.d * (ν * q 1) + T.σ * (T.w₀ * T.l) * bf (q 0 / T.w₀) = _
  ring

/-- Near the end of the middle tooth the scalars agree to second order; here `m` is the distance to
the end. -/
theorem Row.ref_near (h : Row T n c C A K G V) {ν : ℝ} (hν : ν = 1 ∨ ν = -1) {q : ℝ²}
    (hX : |q 0 / T.w₀| ≤ 3 / 8) (hy : 0 ≤ ν * q 1) : ((T.tooth (mid n)).xb q ≤ |q 1| →
    G q = Edge.G n T.d ν T.σ T.w₀ T.l 0 q) ∧ (|q 1| < (T.tooth (mid n)).xb q →
    (T.tooth (mid n)).xb q - |q 1| < 3 * T.w₀ → |G q - Edge.G n T.d ν T.σ T.w₀ T.l 0 q| ≤
    A * (T.l / T.w₀) * ((T.tooth (mid n)).xb q - |q 1|) ^ 2) := by
  obtain ⟨e1, e2⟩ := mid_eq (T := T) (n := n) q
  rw [← mid_ref hν (by linarith) hy]
  refine ⟨fun h1 ↦ (h.cyl (mid n) q (by rw [e1]; linarith) (by rwa [e2])).1, fun h1 h2 ↦ ?_⟩
  have := h.near (mid n) q (by rwa [e1]) (by rwa [e2]) (by rwa [e2])
  rw [e2] at this ⊢
  exact this

end Th

end Confinement
