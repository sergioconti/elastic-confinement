/-
Copyright (c) 2026 Sergio Conti, Francesco Maggi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sergio Conti, Francesco Maggi
-/
import Confinement.Regions.JunctionField
import Confinement.Regions.TentsMesh

/-!
# The tents and the strips

[CM], Section 7.2, "Coverage and traces". A strip is defined also outside of its two outermost
rulings, where it is the pair of the sites. The pair of the rounded crease agrees with the extended
strip in a neighborhood of each point of the tent which is not in the core
(`Dyadic.Dart.TentPar.strip_near`). Therefore the contact of a tent with the cells and with the
corridor of the same edge follows from the one of the strip. At the points of the tent the scalar
has a locally Lipschitz gradient (`TentPar.regular`).
-/

open Set Metric Filter Topology
open scoped RealInnerProductSpace NNReal

namespace Confinement

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)

open GFrame (J inner_two)

namespace Dyadic.Dart

variable {a₀ κ K B : ℝ} {F : ℝ² → ℝ} {V : ℝ² → ℝ²} {R : Region} {N : ℕ}
  {x : Key × ℕ → ℝ} {Y : Coord R.β R.A a₀} {g : Fc R.β R.A a₀ → ℝ²}
  {A : Fc R.β R.A a₀ → ℝ² →L[ℝ] ℝ²} {M : MeshOK κ K N x Y} {r : ℝ} {m s : Dart N x Y → ℝ}

variable {K₀ : ℝ} {e : Dart N x Y} {n : ℕ} {k : Cst} {T : Th k}
  (hT : TentPar M F V g r m s K₀ e n T) {δ' C Cδ' : ℝ} {G₀ : ℝ² → ℝ} {V₀ : Fin 2 → ℝ² → ℝ}
  {Φ : ℝ² ≃ₜ ℝ²} {g' : ℝ² → ℝ} {v' : ℝ² → ℝ²} {R' : Region}
  (H : Th.Returned T (dd M g r e) n ((nums M F V g r m s e).p 0)
  ((nums M F V g r m s e).p 1) (nums M F V g r m s e).ω ((nums M F V g r m s e).b 0)
  ((nums M F V g r m s e).b 1) (nums M F V g r m s e).c δ' C Cδ' G₀ V₀ Φ g' v' R')

include hT H

/-- **The width is positive** at the points of the tent, except at the two sites. -/
theorem TentPar.ξ_pos {z : ℝ²} (hz : z ∈ tentP T Φ m e) (h1 : z ≠ e.s₁)
    (h2 : z ≠ e.s₂) : 0 < T.ξ (Φ.symm (eu m e z) 0) := by
  have s1 := hT.sl_pos
  have s2 := hT.sr_pos
  have hε := T.hε
  have hw := T.w₀_pos
  have v0 := (e.dir_spec M).1
  obtain ⟨t1, t2⟩ := hT.tips H
  obtain ⟨q, hq⟩ : ∃ q, q = Φ.symm (eu m e z) := ⟨_, rfl⟩
  have hq' : Φ q = eu m e z := by rw [hq, Homeomorph.apply_symm_apply]
  have hz : q ∈ T.tent (5 / 2) := by rw [hq]; exact hz
  rw [← hq]
  have h0 : 0 ≤ T.ξ (q 0) := by linarith [hz.1, abs_nonneg (q 1)]
  refine h0.lt_of_ne' fun h3 ↦ ?_
  have a1 : q 1 = 0 := by
    have := hz.1
    rw [h3, mul_zero] at this
    exact abs_nonpos_iff.1 this
  have inj : ∀ w, eu m e z = eu m e w → z = w := fun w hw ↦ by
    have := eu_dist M (m := m) e z w
    rw [hw, sub_self, norm_zero, mul_zero] at this
    exact sub_eq_zero.1 (norm_eq_zero.1 this)
  have eq : ∀ t, q 0 = t → q = !₂[t, 0] := fun t ht ↦ by
    ext i
    revert i
    exact Fin.forall_fin_two.2 ⟨ht, a1⟩
  rcases le_or_gt |q 0| ((2 * n + 1) * T.w₀) with h | h
  · have := (H.ξ_mid hT.z s1.le s2.le h).1
    linarith
  · have hnw : 0 ≤ (n : ℝ) * T.w₀ := by positivity
    rcases lt_abs.1 h with h | h
    · rw [(T.ξ_right (by linarith : T.w₀ / 4 ≤ q 0)).1, hT.z] at h3
      have h4 : 1 - T.sr * q 0 = 0 := by
        have := (mul_eq_zero.1 h3).resolve_left hε.ne'
        linarith
      refine h2 (inj _ ?_)
      rw [← t2, ← hq', eq (1 / T.sr) (by rw [eq_div_iff s2.ne']; linarith)]
    · rw [(T.ξ_left (by linarith : q 0 ≤ -(T.w₀ / 4))).1, hT.z] at h3
      have h4 : 1 + T.sl * q 0 = 0 := by
        have := (mul_eq_zero.1 h3).resolve_left hε.ne'
        linarith
      refine h1 (inj _ ?_)
      rw [← t1, ← hq', eq (-(1 / T.sl)) (by rw [← neg_div, eq_div_iff s1.ne']; linarith)]

/-- **The rounded crease and the strip** agree in a neighborhood of each point of the tent outside
of the core. -/
theorem TentPar.strip_near (hne : (e.op M).q ≠ e.q) {h : Dart N x Y} {ν : ℝ}
    (hS : Side M e h ν) {z : ℝ²} (hz : z ∈ tri (Y.S h.q)) (h1 : z ∈ tentP T Φ m e)
    (h2 : z ∉ core T Φ m e) (n1 : z ≠ e.s₁) (n2 : z ≠ e.s₂) {Yk ζ C₁ : ℝ}
    {P₁ : Six.Par} {F₁ : ℝ² → ℝ} {V₁ : ℝ² → ℝ²} {Φ₁ : ℝ² ≃ₜ ℝ²} {g₁ : ℝ² → ℝ}
    {v₁ : ℝ² → ℝ²} (hY : 3 * T.ε ≤ Yk) (St : let E := nums M F V g r m s e
      Th.Strand T n Yk (dd M g r e) ν 1 (E.p 0) (E.p 1) E.ω (E.b 0) (E.b 1) E.c ζ C₁ Φ g'
      v' P₁ F₁ V₁ Φ₁ g₁ v₁) : |eu m e z 1| < Yk ∧ ∀ᶠ y in 𝓝 z, eG M F V g A r m s e g' y =
      eG M F V g A r m s e g₁ y ∧ eV M F V g A r m s e g' v' y = eV M F V g A r m s e g₁ v₁ y := by
  have hε := T.hε
  have hξ := hT.ξ_pos H h1 n1 n2
  have hν : ν = 1 ∨ ν = -1 := by rcases hS with ⟨h, -⟩ | ⟨h, -⟩ <;> simp [h]
  have a0 := side_sign M (m := m) e hne hS hz
  have hs : ∀ y, Φ.symm (eu m e y) 1 = eu m e y 1 :=
    fun y ↦ by rw [← H.snd, Homeomorph.apply_symm_apply]
  have h1 : Φ.symm (eu m e z) ∈ T.tent (5 / 2) := h1
  have h2 : 9 / 4 * T.ξ (Φ.symm (eu m e z) 0) ≤ |Φ.symm (eu m e z) 1| := not_lt.1 h2
  obtain ⟨-, -, -, -, h3⟩ := H.tent_near hT.z hT.sl_pos hT.sr_pos (by norm_num) h1
  -- the side is strict
  have a1 : 0 < ν * eu m e z 1 := by
    refine a0.lt_of_ne' fun h4 ↦ ?_
    have h5 : eu m e z 1 = 0 := by rcases hν with h | h <;> rw [h] at h4 <;> linarith
    rw [hs, h5, abs_zero] at h2
    linarith
  have HS : HasSided M F V g r m s K₀ ζ n Yk C₁ e ν g₁ v₁ := by
    refine ⟨P₁, F₁, V₁, Φ₁, ?_⟩
    dsimp only
    rw [← hT.w, ← hT.l]
    exact St.sided
  have c0 : Continuous fun y ↦ Φ.symm (eu m e y) := Φ.symm.continuous.comp (continuous_eu M e)
  have hξc : Continuous T.ξ := continuous_iff_continuousAt.2 fun x ↦ (Th.dξ (T := T) x).continuousAt
  have c1 : Continuous fun y ↦ |Φ.symm (eu m e y) 1| := ((co 1).continuous.comp c0).abs
  have c2 : Continuous fun y ↦ T.ξ (Φ.symm (eu m e y) 0) := hξc.comp ((co 0).continuous.comp c0)
  have c3 : Continuous fun y ↦ ν * eu m e y 1 :=
    continuous_const.mul ((co 1).continuous.comp (continuous_eu M e))
  have h6 : |Φ.symm (eu m e z) 1| < 3 * T.ε := by linarith
  refine ⟨by rw [← hs]; exact h6.trans_le hY, ?_⟩
  filter_upwards [c1.continuousAt.eventually (gt_mem_nhds h6),
    (c2.continuousAt.prodMk c1.continuousAt).eventually
    ((isOpen_lt continuous_fst continuous_snd).mem_nhds
    (show T.ξ (Φ.symm (eu m e z) 0) < |Φ.symm (eu m e z) 1| by linarith)),
    ((c2.const_mul (20 / 9)).continuousAt.prodMk c1.continuousAt).eventually
    ((isOpen_lt continuous_fst continuous_snd).mem_nhds
    (show 20 / 9 * T.ξ (Φ.symm (eu m e z) 0) < |Φ.symm (eu m e z) 1| by linarith)),
    c3.continuousAt.eventually (lt_mem_nhds a1)] with y y1 y2 y3 y4
  have y2 : T.ξ (Φ.symm (eu m e y) 0) < |Φ.symm (eu m e y) 1| := y2
  have y3 : 20 / 9 * T.ξ (Φ.symm (eu m e y) 0) < |Φ.symm (eu m e y) 1| := y3
  have y5 : |eu m e y 1| < Yk := by rw [← hs]; exact y1.trans_le hY
  suffices g' (eu m e y) = g₁ (eu m e y) ∧ v' (eu m e y) = v₁ (eu m e y) from e_congr this.1 this.2
  rcases hT.outer' H (e := e) hν y4.le y1 y2.le y3.le with ⟨b1, b2, b3⟩ | ⟨-, -, b⟩ | ⟨b1, b2, b3⟩
  · obtain ⟨d1, d2⟩ := strip_outL HS y5 b1
    exact ⟨by rw [b2, d1]; ring, by rw [b3, d2]⟩
  · exact b _ _ _ _ _ _ _ _ _ _ hY St
  · obtain ⟨d1, d2⟩ := strip_outR HS hT.u.ne' hT.T₀.ne' y5 b1
    exact ⟨by rw [b2, d1], by rw [b3, d2]⟩

/-- **The regularity in the tent**, in the units of the edge. -/
theorem TentPar.regular {z : ℝ²} (hz : z ∈ tentP T Φ m e) (h1 : z ≠ e.s₁)
    (h2 : z ≠ e.s₂) : (∀ᶠ y in 𝓝 (eu m e z), DifferentiableAt ℝ g' y) ∧
    Lp (max (Cδ' / T.ε) (C / T.ξ (Φ.symm (eu m e z) 0))) (fderiv ℝ g') (eu m e z) := by
  have hε := T.hε
  have hξ := hT.ξ_pos H hz h1 h2
  obtain ⟨q, hq⟩ : ∃ q, q = Φ.symm (eu m e z) := ⟨_, rfl⟩
  have hq' : Φ q = eu m e z := by rw [hq, Homeomorph.apply_symm_apply]
  have hz : q ∈ T.tent (5 / 2) := by rw [hq]; exact hz
  obtain ⟨-, -, -, -, h3⟩ := H.tent_near hT.z hT.sl_pos hT.sr_pos (by norm_num) hz
  rw [← hq] at hξ ⊢
  rw [← hq']
  rcases le_or_gt |q 0| ((2 * n + 1) * T.w₀) with h | h
  · have hΛ := k.hΛ
    have hb : q ∈ T.bx := ⟨(h.trans H.cut).trans_lt
        (one_div_lt_one_div_of_lt (by positivity) (by linarith)), by linarith⟩
    exact ⟨(H.hess q hb).1, (H.hess q hb).2.mono (le_max_left _ _)⟩
  · obtain ⟨w1, w2, -⟩ := H.wing q (by linarith) h hξ
    exact ⟨w1, w2.mono (le_max_right _ _)⟩

end Dyadic.Dart

end Confinement
