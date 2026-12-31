/-
Copyright (c) 2026 Sergio Conti, Francesco Maggi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sergio Conti, Francesco Maggi
-/
import Confinement.Regions.ExactRegions
import Confinement.Regions.SitePoints
import Confinement.Regions.BuildCentered

/-!
# The second derivatives in the regions

[CM], Section 3.2, proof of (3.5). At a point `z` of a region, which is not a site, the gradient of
the scalar of the region has the local Lipschitz constant `C β / |z - s|`, where `s` is one of the
two sites of the edge of the region (`Build.Iso.region_hess`). The constant depends on `ρ`. In the
tents the width is linear in the distance to the tip (`TentPar.tip_dist`); in the strips and in the
junctions the bound is `C β / ℓ`.
-/

open Set Metric Filter Topology MeasureTheory
open scoped RealInnerProductSpace NNReal

namespace Confinement

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)

open GFrame (J inner_two)

/-- The Lipschitz constant of the gradient, after a change of frame. -/
lemma phG_lp {t C : ℝ²} {ℓ D K : ℝ} {γ : Aff} {g : ℝ² → ℝ} {z : ℝ²} (ht : ‖t‖ = 1)
    (hℓ : 0 < ℓ) (hD : 0 ≤ D) (h1 : ∀ᶠ y in 𝓝 (phx t C ℓ z), DifferentiableAt ℝ g y)
    (h2 : Lp K (fderiv ℝ g) (phx t C ℓ z)) : Lp (D / ℓ * K) (fderiv ℝ (phG γ t C ℓ D g)) z := by
  have hc : ContinuousAt (phx t C ℓ) z := (phx_deriv t C ℓ z).continuousAt
  filter_upwards [hc.eventually h1, hc.eventually h2] with y h3 h4
  rw [(phG_deriv (γ := γ) (D := D) hℓ h3).fderiv,
      (phG_deriv (γ := γ) (D := D) hℓ h1.self_of_nhds).fderiv, add_sub_add_right_eq_sub, ← smul_sub,
      ← ContinuousLinearMap.sub_comp, norm_smul, Real.norm_of_nonneg hD]
  have h5 : ‖Jn.frL t‖ ≤ 1 := ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun d ↦ by
    rw [Jn.frL_apply, norm_fr ht, one_mul]
  have h6 := (ContinuousLinearMap.opNorm_comp_le (fderiv ℝ g (phx t C ℓ y) -
      fderiv ℝ g (phx t C ℓ z)) (Jn.frL t)).trans (mul_le_of_le_one_right (norm_nonneg _) h5)
  rw [phx_dist ht hℓ] at h4
  calc _ ≤ D * (K * (ℓ⁻¹ * ‖y - z‖)) := by gcongr; exact h6.trans h4
    _ = _ := by ring

namespace Dyadic.Dart

variable {a₀ κ K : ℝ} {F : ℝ² → ℝ} {V : ℝ² → ℝ²} {R : Region} {N : ℕ}
  {x : Key × ℕ → ℝ} {Y : Coord R.β R.A a₀} {g : Fc R.β R.A a₀ → ℝ²}
  {A : Fc R.β R.A a₀ → ℝ² →L[ℝ] ℝ²} {M : MeshOK κ K N x Y} {r : ℝ} {m s : Dart N x Y → ℝ}

/-- The pairs in the units of an edge: a bound with the distance `d` to a point `p`. -/
lemma e_hess {e : Dart N x Y} {g' : ℝ² → ℝ} {z p : ℝ²} {C : ℝ} (hβ : 0 ≤ R.β e.s₁)
    (hp : z ≠ p) (h1 : ∀ᶠ y in 𝓝 (eu m e z), DifferentiableAt ℝ g' y)
    (h2 : Lp (C / ‖eu m e z - eu m e p‖) (fderiv ℝ g') (eu m e z)) :
    Lp (C * R.β e.s₁ / ‖z - p‖) (fderiv ℝ (eG M F V g A r m s e g')) z := by
  obtain ⟨v0, v1, -⟩ := e.dir_spec M
  refine (phG_lp (γ := gam M F V g A r m s e) (C := e.cut m) (D := R.β e.s₁) v1 v0 hβ h1 h2).mono
      (le_of_eq ?_)
  have e1 := eu_dist M (m := m) e z p
  have e2 : 0 < ‖z - p‖ := norm_pos_iff.2 (sub_ne_zero.2 hp)
  rw [e1] at e2 ⊢
  have e3 : 0 < ‖eu m e z - eu m e p‖ := (pos_iff_pos_of_mul_pos e2).1 v0
  field_simp

section Tent

variable {K₀ : ℝ} {e : Dart N x Y} {n : ℕ} {k : Cst} {T : Th k}
    (hT : TentPar M F V g r m s K₀ e n T) {δ' C Cδ' : ℝ} {G₀ : ℝ² → ℝ} {V₀ : Fin 2 → ℝ² → ℝ}
    {Φ : ℝ² ≃ₜ ℝ²} {g' : ℝ² → ℝ} {v' : ℝ² → ℝ²} {R' : Region} (H : let E := nums M F V g r m s e
    Th.Returned T (dd M g r e) n (E.p 0) (E.p 1) E.ω (E.b 0) (E.b 1) E.c δ' C Cδ' G₀ V₀ Φ g' v' R')

include hT H

/-- **The width of the tent is linear** in the distance to the tips. -/
theorem TentPar.tip_dist (hε1 : T.ε ≤ 1) {z : ℝ²} (hz : z ∈ tentP T Φ m e)
    (h1 : z ≠ e.s₁) (h2 : z ≠ e.s₂) : ∃ p, (p = e.s₁ ∨ p = e.s₂) ∧ ‖eu m e z - eu m e p‖ ≤
    16 * (T.ξ (Φ.symm (eu m e z) 0) / T.ε) ∧ T.ξ (Φ.symm (eu m e z) 0) ≤ T.ε := by
  have s1 := hT.sl_pos
  have s2 := hT.sr_pos
  have hε := T.hε
  have hw := T.w₀_pos
  have hξ := hT.ξ_pos H hz h1 h2
  obtain ⟨t1, t2⟩ := hT.tips H
  obtain ⟨q, hq⟩ : ∃ q, q = Φ.symm (eu m e z) := ⟨_, rfl⟩
  have hq' : Φ q = eu m e z := by rw [hq, Homeomorph.apply_symm_apply]
  have hz : q ∈ T.tent (5 / 2) := by rw [hq]; exact hz
  rw [← hq] at hξ ⊢
  rw [← hq']
  have hc : (2 * n + 1) * T.w₀ ≤ 1 / 320 := H.cut.trans (le_of_eq (by rw [hT.Λ]; norm_num))
  have hnw : 0 ≤ (n : ℝ) * T.w₀ := by positivity
  -- the distance of the tips
  have h12 : 1 / T.sl + 1 / T.sr ≤ 2 := by
    have b1 := (H.bilip !₂[-(1 / T.sl), 0] !₂[1 / T.sr, 0]).1
    have b2 : ‖eu m e e.s₁ - eu m e e.s₂‖ = 1 := by
      obtain ⟨c1, c2⟩ := eu_sites M (m := m) e
      rw [c1, c2, EuclideanSpace.norm_eq]
      simp
      ring_nf
      simp
    rw [t1, t2, b2] at b1
    have b3 := PiLp.norm_apply_le (!₂[-(1 / T.sl), 0] - !₂[1 / T.sr, 0] : ℝ²) 0
    have b4 : (!₂[-(1 / T.sl), 0] - !₂[1 / T.sr, 0] : ℝ²) 0 = -(1 / T.sl + 1 / T.sr) := by
      simp
      ring
    rw [b4, norm_neg, Real.norm_of_nonneg (by positivity)] at b3
    linarith
  have p1 : 0 < 1 / T.sl := by positivity
  have p2 : 0 < 1 / T.sr := by positivity
  have hq1 := hz.1
  have dist : ∀ t : ℝ, ‖Φ q - Φ !₂[t, 0]‖ ≤ 2 * (|q 0 - t| + |q 1|) := fun t ↦ by
    refine (H.bilip _ _).2.trans ?_
    gcongr
    have := vec_norm_le (q - !₂[t, 0])
    simpa using this
  obtain ⟨ξ, hξe⟩ : ∃ ξ, ξ = T.ξ (q 0) := ⟨_, rfl⟩
  have x1 : ξ ≤ ξ / T.ε := by
    rw [le_div_iff₀ hε]; exact mul_le_of_le_one_right (by rw [hξe]; exact hξ.le) hε1
  have hle := Th.ξ_le hT.z s1.le s2.le (q 0)
  rcases le_or_gt |q 0| ((2 * n + 1) * T.w₀) with h | h
  · obtain ⟨m1, m2⟩ := H.ξ_mid hT.z s1.le s2.le h
    refine ⟨e.s₁, .inl rfl, ?_, m2⟩
    rw [← t1]
    refine (dist _).trans ?_
    have m3 : 9 / 10 ≤ T.ξ (q 0) / T.ε := by rw [le_div_iff₀ hε]; exact m1
    have m4 : |q 0 - -(1 / T.sl)| ≤ |q 0| + 1 / T.sl := by
      rw [sub_neg_eq_add]
      exact (abs_add_le _ _).trans (by rw [abs_of_pos p1])
    linarith
  · rcases lt_abs.1 h with h | h
    · have e1 := (T.ξ_right (by linarith : T.w₀ / 4 ≤ q 0)).1
      rw [hT.z, add_zero] at e1
      have e2 : T.ξ (q 0) / T.ε = 1 - T.sr * q 0 := by rw [e1, mul_div_cancel_left₀ _ hε.ne']
      have e3 : |q 0 - 1 / T.sr| = 1 / T.sr * (T.ξ (q 0) / T.ε) := by
        rw [e2, show q 0 - 1 / T.sr = -(1 / T.sr * (1 - T.sr * q 0)) by field_simp; ring, abs_neg,
          abs_of_nonneg]
        rw [← e2]
        positivity
      refine ⟨e.s₂, .inr rfl, ?_, ?_⟩
      · rw [← t2]
        refine (dist _).trans ?_
        rw [e3]
        have e4 : 0 ≤ T.ξ (q 0) / T.ε := by positivity
        rw [hξe] at x1
        have e5 : 1 / T.sr * (T.ξ (q 0) / T.ε) ≤ 2 * (T.ξ (q 0) / T.ε) := by gcongr; linarith
        linarith
      · refine hle.2.trans (mul_le_of_le_one_right hε.le ?_)
        have : 0 ≤ T.sr * q 0 := mul_nonneg s2.le (by linarith)
        linarith
    · have e1 := (T.ξ_left (by linarith : q 0 ≤ -(T.w₀ / 4))).1
      rw [hT.z, add_zero] at e1
      have e2 : T.ξ (q 0) / T.ε = 1 + T.sl * q 0 := by rw [e1, mul_div_cancel_left₀ _ hε.ne']
      have e3 : |q 0 - -(1 / T.sl)| = 1 / T.sl * (T.ξ (q 0) / T.ε) := by
        rw [e2, show q 0 - -(1 / T.sl) = 1 / T.sl * (1 + T.sl * q 0) by field_simp; ring,
          abs_of_nonneg]
        rw [← e2]
        positivity
      refine ⟨e.s₁, .inl rfl, ?_, ?_⟩
      · rw [← t1]
        refine (dist _).trans ?_
        rw [e3]
        have e4 : 0 ≤ T.ξ (q 0) / T.ε := by positivity
        rw [hξe] at x1
        have e5 : 1 / T.sl * (T.ξ (q 0) / T.ε) ≤ 2 * (T.ξ (q 0) / T.ε) := by gcongr; linarith
        linarith
      · refine hle.1.trans (mul_le_of_le_one_right hε.le ?_)
        have : T.sl * q 0 ≤ 0 := mul_nonpos_of_nonneg_of_nonpos s1.le (by linarith)
        linarith

/-- **The second derivatives in the tent.** -/
theorem TentPar.hess {c c' : ℝ} (hC : 0 ≤ c) (hCδ : 0 ≤ c') (hc : C ≤ c) (hc' : Cδ' ≤ c')
    (hβ : 0 ≤ R.β e.s₁) (hε1 : T.ε ≤ 1) {z : ℝ²} (hz : z ∈ tentP T Φ m e)
    (h1 : z ≠ e.s₁) (h2 : z ≠ e.s₂) : ∃ p, (p = e.s₁ ∨ p = e.s₂) ∧
    Lp (16 * (c + c') / T.ε * R.β e.s₁ / ‖z - p‖) (fderiv ℝ (eG M F V g A r m s e g')) z := by
  obtain ⟨p, hp, d1, d2⟩ := hT.tip_dist H hε1 hz h1 h2
  have hzp : z ≠ p := by rcases hp with rfl | rfl <;> assumption
  have hε := T.hε
  have hξ := hT.ξ_pos H hz h1 h2
  obtain ⟨r1, r2⟩ := hT.regular H hz h1 h2
  refine ⟨p, hp, e_hess hβ hzp r1 (r2.mono ?_)⟩
  obtain ⟨ξ, hξe⟩ : ∃ ξ, ξ = T.ξ (Φ.symm (eu m e z) 0) := ⟨_, rfl⟩
  obtain ⟨d, hd⟩ : ∃ d, d = ‖eu m e z - eu m e p‖ := ⟨_, rfl⟩
  have d0 : 0 < d := by
    rw [hd]
    have e1 := eu_dist M (m := m) e z p
    have e2 : 0 < ‖z - p‖ := norm_pos_iff.2 (sub_ne_zero.2 hzp)
    rw [e1] at e2
    exact (pos_iff_pos_of_mul_pos e2).1 (e.dir_spec M).1
  rw [← hξe] at hξ d1 d2 ⊢
  rw [← hd] at d1 ⊢
  rw [mul_div_assoc', le_div_iff₀ hε] at d1
  have d3 : d ≤ 16 := by
    refine le_of_mul_le_mul_right ?_ hε
    linarith
  refine max_le ((div_le_div_of_nonneg_right hc' hε.le).trans ?_)
    ((div_le_div_of_nonneg_right hc hξ.le).trans ?_)
  · rw [div_div, div_le_div_iff₀ hε (by positivity)]
    have : c' * d ≤ (c + c') * 16 := mul_le_mul (by linarith) d3 d0.le (by positivity)
    calc _ = c' * d * T.ε := by ring
      _ ≤ (c + c') * 16 * T.ε := by gcongr
      _ = _ := by ring
  · rw [div_div, div_le_div_iff₀ hξ (by positivity)]
    calc _ = c * (d * T.ε) := by ring
      _ ≤ (c + c') * (16 * ξ) := mul_le_mul (by linarith) d1 (by positivity) (by positivity)
      _ = _ := by ring

end Tent

/-- **The second derivatives in the strips.** -/
lemma strip_hess {K₀ ζ : ℝ} {n : ℕ} {Yk Cs c : ℝ} {e : Dart N x Y} {ν : ℝ} {g' : ℝ² → ℝ}
    {v' : ℝ² → ℝ²} (H : HasSided M F V g r m s K₀ ζ n Yk Cs e ν g' v') (hK₀ : 0 < K₀)
    (hu : 0 < (nums M F V g r m s e).b 0) (hc : Cs ≤ c) (hc0 : 0 ≤ c) (hβ : 0 ≤ R.β e.s₁)
    {z p : ℝ²} (hp : z ≠ p) (h1 : |eu m e z 1| < Yk) {L : ℝ} (hL : ‖eu m e z - eu m e p‖ ≤ L) :
    Lp (L * c / Unit.ε K₀ n ((nums M F V g r m s e).b 0) * R.β e.s₁ / ‖z - p‖)
    (fderiv ℝ (eG M F V g A r m s e g')) z := by
  obtain ⟨P', F', V', Φ', St⟩ := H
  obtain ⟨q, hq⟩ := Φ'.surjective (eu m e z)
  have h3 : |q 1| < Yk := by
    rw [← hq, St.snd] at h1
    exact h1
  obtain ⟨h4, h5⟩ := St.side.hess q h3
  rw [hq] at h4 h5
  refine e_hess hβ hp h4 (h5.mono ?_)
  obtain ⟨w1, w2, w3, -⟩ := Unit.spec hK₀ hu n
  have l0 := Unit.l_pos hK₀ hu
  have d0 : 0 < ‖eu m e z - eu m e p‖ := by
    have e1 := eu_dist M (m := m) e z p
    have e2 : 0 < ‖z - p‖ := norm_pos_iff.2 (sub_ne_zero.2 hp)
    rw [e1] at e2
    exact (pos_iff_pos_of_mul_pos e2).1 (e.dir_spec M).1
  rw [w3, mul_div_mul_right _ _ l0.ne', div_div, div_le_div_iff₀ w1 (by positivity)]
  calc _ = Cs * (‖eu m e z - eu m e p‖ * Unit.ε K₀ n ((nums M F V g r m s e).b 0)) := by ring
    _ ≤ c * (L * Unit.ε K₀ n ((nums M F V g r m s e).b 0)) := by gcongr
    _ = _ := by ring

/-- A lower bound for the width of the crease, which depends only on `r`. -/
lemma _root_.Confinement.Unit.ε_ge {K u u' : ℝ} {n n' : ℕ} (hK : 0 < K) (hu : 0 < u') (h : u' ≤ u)
    (hn : n ≤ n') : Unit.ε K n' u' ≤ Unit.ε K n u := by
  have h1 : Unit.l K u' ≤ Unit.l K u := by
    rw [Unit.l, Unit.l]
    gcongr
  have h2 : (n : ℝ) ≤ n' := by exact_mod_cast hn
  have h3 := Unit.l_pos hK hu
  have h4 : 0 ≤ Unit.l K u ^ 3 := (pow_pos (h3.trans_le h1) 3).le
  rw [Unit.ε, Unit.ε]
  gcongr

/-- The dart of a region. -/
def _root_.Confinement.Dyadic.Dart.pd {D : Type*} : Pc4 D → D
  | .cell h => h
  | .cor h => h
  | .ten h => h
  | .jun h => h

namespace Build

variable {P : Dart N x Y → ℝ²} {K₀ ζ d₀ d₁ Yk Rk Rc θ δ' : ℝ} {N₀ : ℕ} {C₁ Cδ' Cs : ℕ → ℝ}
  {k : Cst} {G' : ℕ → ℕ → Pc.Th × ℝ² → ℝ} {W' : ℕ → ℕ → Pc.Th × ℝ² → ℝ²} {Tj : ℝ≥0}
  {X : Build M F V g A r P m s K₀ ζ d₀ d₁ Yk Rk Rc θ δ' N₀ C₁ Cδ' Cs k G' W' Tj}

/-- The constant for the second derivatives. It depends on `r`. -/
noncomputable def cH (K₀ r Yk c c' K d₀ Tj Cδj : ℝ) (N₀ : ℕ) : ℝ :=
  2 * (4 * Yk * c / Unit.ε K₀ N₀ (1 / 2 * (1 - r ^ 2))) + 2 * (16 * (c + c') /
    Unit.ε K₀ N₀ (1 / 2 * (1 - r ^ 2))) + 2 * (K * (Tj + Cδj * Tj) / (Unit.W K₀ (1 - r ^ 2) * d₀))

/-- The size of a junction. -/
lemma jun_Λ (h : Dart N x Y) : X.Λ (X.rep h) = Unit.W K₀ (1 - r ^ 2) * d₀ * (X.rep h).lu := by
  obtain ⟨Λ', H', U', hu, e1, -, -⟩ := (X.jun h).units
  have := hu.ℓ_pos
  obtain ⟨t, ht⟩ : ∃ t, t = K * (X.rep h).len := ⟨_, rfl⟩
  rw [e1, hu.eΛ, ch]
  rw [← ht] at this ⊢
  field_simp

/-- **The second derivatives in the regions.** -/
theorem Iso.region_hess {δ Cδ : ℝ} (hG : Good δ Cδ a₀ F V R) (hA : ∀ q d, ⟪A q d, d⟫ = ⟪g q, d⟫ ^ 2)
    (Un : Units M F V g r m s Yk) (hK₀ : 1 ≤ K₀) (hr : 0 < 1 - r ^ 2)
    (hl1 : 6 * K₀ * (1 - r ^ 2) ≤ 1) (ha : 4 * K * a₀ ≤ 1) (hd₀ : 0 < d₀) {c c' : ℝ} (hc : 0 ≤ c)
    (hc' : 0 ≤ c') (c1 : ∀ n ≤ N₀, C₁ n ≤ c) (c2 : ∀ n ≤ N₀, Cs n ≤ c) (c3 : ∀ n ≤ N₀, Cδ' n ≤ c')
    {δj Cj Cδj : ℝ} (I : X.Iso δj Cj Cδj) {D₀ : Dart N x Y → ℝ² → ℝ² →L[ℝ] ℝ}
    (hJD : ∀ h, JD Tj (X.Gf (X.rep h)) (X.dJ (X.rep h)) (D₀ (X.rep h)))
    (i : Pc4 (Dart N x Y)) {z : ℝ²}
    (hz : z ∈ Parts.set M X.Q X.t (ra M F V g r m s X.b) (rb M F V g r m s X.b) X.TT X.CC i)
    (h1 : z ≠ (pd i).s₁) (h2 : z ≠ (pd i).s₂) : ∃ p, (p = (pd i).s₁ ∨ p = (pd i).s₂) ∧
    ∀ᶠ y in 𝓝 z, y ∈ Parts.set M X.Q X.t (ra M F V g r m s X.b) (rb M F V g r m s X.b) X.TT X.CC i →
    ‖Parts.fD ⟨sG K F V g r s, sV K F V g A r s⟩ X.cF X.tF (X.jD (I.dG D₀)) i y -
    Parts.fD ⟨sG K F V g r s, sV K F V g A r s⟩ X.cF X.tF (X.jD (I.dG D₀)) i z‖ ≤
    cH K₀ r Yk c c' K d₀ Tj Cδj N₀ * R.β (pd i).s₁ / ‖z - p‖ * ‖y - z‖ := by
  have hK := M.one_le
  have hK0 : 0 < K₀ := by linarith
  have hs : ∀ h : Dart N x Y, h.s₁ ∈ tri (Y.S h.q) := fun h ↦ mem_T₁ h M
  have hYk : 0 ≤ Yk := (abs_nonneg _).trans (X.eu_lt Un (pd i) (hs _) 1).le
  have hT0 : (0 : ℝ) ≤ Tj := Tj.2
  have hCδj : 0 ≤ Cδj := by
    have h1 := (I.ok (pd i)).adm.A_pos
    rw [(I.ok (pd i)).A] at h1
    exact (pos_of_mul_pos_left h1 hT0).le
  have hW := (Unit.spec hK0 hr 0).2.2.2.2.2.2.1
  have hε₀ : 0 < Unit.ε K₀ N₀ (1 / 2 * (1 - r ^ 2)) := (Unit.spec hK0 (by positivity) N₀).1
  obtain ⟨e₁, he₁⟩ : ∃ e₁, e₁ = 4 * Yk * c / Unit.ε K₀ N₀ (1 / 2 * (1 - r ^ 2)) := ⟨_, rfl⟩
  obtain ⟨e₂, he₂⟩ : ∃ e₂, e₂ = 16 * (c + c') / Unit.ε K₀ N₀ (1 / 2 * (1 - r ^ 2)) := ⟨_, rfl⟩
  obtain ⟨e₃, he₃⟩ : ∃ e₃, e₃ = K * (Tj + Cδj * Tj) / (Unit.W K₀ (1 - r ^ 2) * d₀) := ⟨_, rfl⟩
  have p1 : 0 ≤ e₁ := by rw [he₁]; positivity
  have p2 : 0 ≤ e₂ := by rw [he₂]; positivity
  have p3 : 0 ≤ e₃ := by rw [he₃]; positivity
  have hcH : cH K₀ r Yk c c' K d₀ Tj Cδj N₀ = 2 * e₁ + 2 * e₂ + 2 * e₃ := by rw [cH, he₁, he₂, he₃]
  have hε : ∀ h, Unit.ε K₀ N₀ (1 / 2 * (1 - r ^ 2)) ≤
      Unit.ε K₀ (X.n h) ((nums M F V g r m s (ed M X.b h)).b 0) :=
    fun h ↦ Unit.ε_ge hK0 (by positivity) (Un.u_ge _) (X.teeth h).1
  have hβ : ∀ h, R.β (ed M X.b h).s₁ ≤ 2 * R.β h.s₁ :=
    fun h ↦ (tri_near hG M ha (hs h) (X.ed_mem h)).2.2
  -- the comparison of the constants
  have fin : ∀ (h : Dart N x Y) {c₀ ε e' : ℝ} (d : ℝ), 0 ≤ d → 0 ≤ c₀ →
      Unit.ε K₀ N₀ (1 / 2 * (1 - r ^ 2)) ≤ ε → e' = c₀ / Unit.ε K₀ N₀ (1 / 2 * (1 - r ^ 2)) →
      2 * e' ≤ cH K₀ r Yk c c' K d₀ Tj Cδj N₀ → c₀ / ε * R.β (ed M X.b h).s₁ / d ≤
      cH K₀ r Yk c c' K d₀ Tj Cδj N₀ * R.β h.s₁ / d := fun h c₀ ε e' d hd h0 h1 h2 h3 ↦ by
    have b0 := (Un.β_pos h).le
    have b1 := (Un.β_pos (ed M X.b h)).le
    refine div_le_div_of_nonneg_right ?_ hd
    calc _ ≤ e' * (2 * R.β h.s₁) := by
          rw [h2]
          exact mul_le_mul (div_le_div_of_nonneg_left h0 hε₀ h1) (hβ h) b1 (by positivity)
      _ = 2 * e' * R.β h.s₁ := by ring
      _ ≤ _ := by gcongr
  rcases i with h | h | h | h
  · refine ⟨h.s₁, .inl rfl, .of_forall fun y _ ↦ ?_⟩
    have b0 := (Un.β_pos h).le
    change ‖fderiv ℝ (sG K F V g r s h) y - fderiv ℝ (sG K F V g r s h) z‖ ≤ _
    have e1 : ∀ y, fderiv ℝ (sG K F V g r s h) y = fderiv ℝ (sG K F V g r s h) z := fun y ↦ by
      obtain ⟨p, c, hp⟩ : ∃ (p : ℝ²) (c : ℝ), sG K F V g r s h = fun z ↦ c + innerSL ℝ p z :=
        ⟨_, _, funext fun z ↦ by
          rw [(site_aff hA h 0 z).1, sub_zero]
          rfl⟩
      rw [hp, fderiv_const_add, fderiv_const_add, ContinuousLinearMap.fderiv,
        ContinuousLinearMap.fderiv]
    rw [e1 y, sub_self, norm_zero, hcH]
    change 0 ≤ (2 * e₁ + 2 * e₂ + 2 * e₃) * R.β h.s₁ / _ * _
    positivity
  · refine ⟨h.s₁, .inl rfl, ?_⟩
    have a1 := X.eu_lt Un h hz.1.1
    have a2 := X.eu_lt Un h (hs h)
    have hL : ‖eu m (ed M X.b h) z - eu m (ed M X.b h) h.s₁‖ ≤ 4 * Yk := by
      refine (vec_norm_le _).trans ?_
      have b1 := abs_sub (eu m (ed M X.b h) z 0) (eu m (ed M X.b h) h.s₁ 0)
      have b2 := abs_sub (eu m (ed M X.b h) z 1) (eu m (ed M X.b h) h.s₁ 1)
      rw [PiLp.sub_apply, PiLp.sub_apply]
      linarith [a1 0, a1 1, a2 0, a2 1]
    have key := strip_hess (A := A) (X.strip h) hK0 (Un.u_pos _) (c2 _ (X.teeth h).1) hc
        (Un.β_pos _).le h1 (a1 1) hL
    exact Filter.Eventually.mono (key.mono (fin h (e' := e₁) ‖z - h.s₁‖ (norm_nonneg _)
        (by positivity) (hε h) he₁ (by linarith))) fun y hy _ ↦ hy
  · obtain ⟨G₀, V₀, H⟩ := X.ret h hz.1
    have hT := X.par h hz.1
    obtain ⟨m1, m2⟩ := X.not_sites h1 h2
    have hε1 : (X.T (ed M X.b h)).ε ≤ 1 := by
      have l0 := (X.T (ed M X.b h)).hl
      have l1 := (X.T (ed M X.b h)).hl1
      rw [hT.l] at l0 l1
      rw [hT.ε, Unit.ε]
      have l2 := pow_le_one₀ (n := 3) l0.le l1
      have l3 : (0 : ℝ) ≤ X.n h := (X.n h).cast_nonneg
      rw [div_le_one (by positivity)]
      nlinarith
    obtain ⟨p, hp, key⟩ := hT.hess (A := A) H hc hc' (c1 _ (X.teeth h).1) (c3 _ (X.teeth h).1)
        (Un.β_pos _).le hε1 hz.2.1 m1 m2
    refine ⟨p, ?_, ?_⟩
    · change p = h.s₁ ∨ p = h.s₂
      rcases X.ends h with ⟨f1, f2⟩ | ⟨f1, f2⟩ <;> rw [f1, f2] at hp
      exacts [hp, hp.symm]
    · rw [hT.ε] at key
      exact Filter.Eventually.mono (key.mono (fin h (e' := e₂) ‖z - p‖ (norm_nonneg _)
          (by positivity) (hε h) he₂ (by linarith))) fun y hy _ ↦ hy
  · refine ⟨h.s₁, .inl rfl, .of_forall fun y hy ↦ ?_⟩
    have O := X.jun h
    have hΛ := O.Λ_pos
    have b0 := Un.β_pos h
    have b1 := Un.β_pos (X.rep h)
    have hRA := M.hA
    have ha0 := M.ha
    have maps : ∀ z ∈ junction X.Q X.t h,
        Aff.cX (X.O h) (X.Λ (X.rep h)) z ∈ closure (X.dJ (X.rep h)) := fun z hz ↦ by
      rw [← X.pJ_c h z] at hz
      exact (X.mem_junction h _).1 hz
    have q1 := (hJD h).2.2.2 _ (maps y hy) _ (maps z hz)
    have q2 :=
      (I.ok h).lip.dist_le_mul (Aff.cX (X.O h) (X.Λ (X.rep h)) y) (Aff.cX (X.O h) (X.Λ (X.rep h)) z)
    have q3 : ‖Aff.cX (X.O h) (X.Λ (X.rep h)) y - Aff.cX (X.O h) (X.Λ (X.rep h)) z‖ =
        (X.Λ (X.rep h))⁻¹ * ‖y - z‖ := by
      rw [Aff.cX, Aff.cX, ← smul_sub, sub_sub_sub_cancel_right, norm_smul,
        Real.norm_of_nonneg (inv_nonneg.2 hΛ.le)]
    rw [dist_eq_norm, dist_eq_norm, Real.coe_toNNReal _ (by positivity)] at q2
    rw [q3] at q1 q2
    change ‖X.jD (I.dG D₀) h y - X.jD (I.dG D₀) h z‖ ≤
      (cH K₀ r Yk c c' K d₀ Tj Cδj N₀) * R.β h.s₁ / ‖z - h.s₁‖ * ‖y - z‖
    have sm : ∀ (a : ℝ) (A B : ℝ² →L[ℝ] ℝ), a • A - a • B = a • (A - B) :=
      fun a A B ↦ (smul_sub a A B).symm
    rw [jD, Aff.jD, Aff.jD, add_sub_add_right_eq_sub, sm, norm_smul,
      Real.norm_of_nonneg (mul_nonneg O.H_pos.le (inv_nonneg.2 hΛ.le)), dG, dG, add_sub_add_comm]
    have q4 := (norm_add_le _ _).trans (add_le_add q1 q2)
    -- the units
    have u1 := (X.jun_units h hl1).1
    have u2 : X.H (X.rep h) * (X.Λ (X.rep h))⁻¹ ≤ R.β (X.rep h).s₁ := by
      rwa [← div_eq_mul_inv, div_le_iff₀ hΛ]
    have u3 : 0 < ‖z - h.s₁‖ := norm_pos_iff.2 (sub_ne_zero.2 h1)
    have hz' : z ∈ tri (Y.S h.q) := interior_subset (X.lines.junction_interior X.small h hz)
    have u4 := (tri_near hG M ha (hs h) hz').2.1
    have u5 : R.β (X.rep h).s₁ * (X.Λ (X.rep h))⁻¹ ≤
        K / (Unit.W K₀ (1 - r ^ 2) * d₀) * R.β h.s₁ / ‖z - h.s₁‖ := by
      rw [X.jun_Λ h, lu, le_div_iff₀ u3]
      calc
        _ ≤ R.β (X.rep h).s₁ * (Unit.W K₀ (1 - r ^ 2) * d₀ * (a₀ * R.β (X.rep h).s₁ / R.A))⁻¹ *
            (K * a₀ * (R.β h.s₁ / R.A)) := by gcongr
        _ = _ := by field_simp
    calc
      _ ≤ R.β (X.rep h).s₁ * (Tj * ((X.Λ (X.rep h))⁻¹ * ‖y - z‖) +
          Cδj * Tj * ((X.Λ (X.rep h))⁻¹ * ‖y - z‖)) := mul_le_mul u2 q4 (norm_nonneg _) b1.le
      _ = (Tj + Cδj * Tj) * (R.β (X.rep h).s₁ * (X.Λ (X.rep h))⁻¹) * ‖y - z‖ := by ring
      _ ≤ (Tj + Cδj * Tj) *
          (K / (Unit.W K₀ (1 - r ^ 2) * d₀) * R.β h.s₁ / ‖z - h.s₁‖) * ‖y - z‖ := by gcongr
      _ = e₃ * R.β h.s₁ / ‖z - h.s₁‖ * ‖y - z‖ := by rw [he₃]; ring
      _ ≤ _ := by
        have : e₃ ≤ cH K₀ r Yk c c' K d₀ Tj Cδj N₀ := by linarith
        gcongr

end Build

end Dyadic.Dart

end Confinement
