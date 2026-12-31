/-
Copyright (c) 2026 Sergio Conti, Francesco Maggi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sergio Conti, Francesco Maggi
-/
import Confinement.Strips.CapReturn
import Confinement.Strips.EdgeBounds

/-!
# The strips in the original coordinates

[CM], Sections 6.3 and 6.4. On each side `ν` of a crease with slope `d` the strip of
Lemma 6.2 is transformed by (6.10). This gives an exact pair for `|y| < Y`, with a scalar of class
`C^{1,1}`. Close to the cap it is the pair of Lemma 6.3 (`Th.Returned.agree`). For an artificial
edge `d = 0`, and there is no cap (`exists_artificial`).
-/

open Set Filter MeasureTheory Topology
open scoped NNReal

namespace Confinement

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)

open Lift

/-- **The strip on the side `ν`**, in the original coordinates. Here `(F, V)` is a pair which agrees
with the strip for `|y| < Y`, and `α`, `γ` are the coefficients in (6.6). -/
structure SideStrip (n : ℕ) (Y d ν σ w l α γ C : ℝ) (P : Six.Par) (F : ℝ² → ℝ) (V : ℝ² → ℝ²)
    (Φ : ℝ² ≃ₜ ℝ²) (g : ℝ² → ℝ) (v : ℝ² → ℝ²) : Prop where
  strip : ∀ q : ℝ², |q 1| < Y → F q = Edge.G n d ν σ w l P q ∧ ∀ j, V q j = Edge.Z n d ν σ w l P j q
  bilip : ∀ q q', 1 / 2 * ‖q - q'‖ ≤ ‖Φ q - Φ q'‖ ∧ ‖Φ q - Φ q'‖ ≤ 2 * ‖q - q'‖
  map : ∀ q, Φ q = Chg.map α γ F V q
  pair : ∀ q, g (Φ q) = Chg.sc γ F V q ∧ v (Φ q) = Chg.ve α V q
  lip_g : LipschitzWith C.toNNReal g
  lip_v : LipschitzWith C.toNNReal v
  hess : ∀ q : ℝ²,
    |q 1| < Y → (∀ᶠ x in 𝓝 (Φ q), DifferentiableAt ℝ g x) ∧ Lp (C * l / w) (fderiv ℝ g) (Φ q)
  exact : ∀ q : ℝ², |q 1| < Y → ∀ d, qs g (comps v) (Φ q) d = 0

/-- The strip has a Lipschitz extension to the plane. -/
lemma strip_extend {Y C₀ : ℝ} (hC₀ : 1 ≤ C₀) {G : ℝ² → ℝ} {Z : Fin 2 → ℝ² → ℝ}
    (H : ∀ q : ℝ², |q 1| < Y → (DifferentiableAt ℝ G q ∧ ‖fderiv ℝ G q‖ ≤ C₀) ∧
    ∀ j, DifferentiableAt ℝ (Z j) q ∧ ‖fderiv ℝ (Z j) q‖ ≤ C₀) : ∃ (F : ℝ² → ℝ) (V : ℝ² → ℝ²),
    (∀ x y, |F x - F y| ≤ 4 * C₀ * ‖x - y‖) ∧ (∀ x y, ‖V x - V y‖ ≤ 4 * C₀ * ‖x - y‖) ∧
    ∀ q : ℝ², |q 1| < Y → F q = G q ∧ ∀ j, V q j = Z j q := by
  have hC : (0 : ℝ) ≤ 2 * C₀ := by linarith
  have hc : Convex ℝ {q : ℝ² | |q 1| < Y} := by
    have := (convex_ball (0 : ℝ) Y).linear_preimage (co 1).toLinearMap
    convert this using 1
    ext q
    simp
  have hlp : ∀ {f : ℝ² → ℝ} {q : ℝ²},
      DifferentiableAt ℝ f q → ‖fderiv ℝ f q‖ ≤ C₀ → Lp (2 * C₀) f q := fun {f q} h1 h2 ↦ by
    exact (lp_of_hasFDerivAt h1.hasFDerivAt (δ := C₀) (by linarith) h2).mono
        (by linarith : C₀ + C₀ ≤ 2 * C₀)
  obtain ⟨F, F1, F2⟩ := extend_box hC hc fun q hq ↦ hlp (H q hq).1.1 (H q hq).1.2
  choose W W1 W2 using fun j ↦ extend_box hC hc fun q hq ↦ hlp ((H q hq).2 j).1 ((H q hq).2 j).2
  refine ⟨F, fun q ↦ !₂[W 0 q, W 1 q], fun x y ↦ ?_, fun x y ↦ ?_,
    fun q hq ↦ ⟨F2 q hq, Fin.forall_fin_two.2 ⟨W2 0 q hq, W2 1 q hq⟩⟩⟩
  · have := F1.dist_le_mul x y
    rw [Real.coe_toNNReal _ hC, Real.dist_eq, dist_eq_norm] at this
    exact this.trans (by gcongr; linarith)
  · have w : ∀ j, |W j x - W j y| ≤ 2 * C₀ * ‖x - y‖ := fun j ↦ by
      have := (W1 j).dist_le_mul x y
      rwa [Real.coe_toNNReal _ hC, Real.dist_eq, dist_eq_norm] at this
    refine (vec_norm_le _).trans ?_
    change |W 0 x - W 0 y| + |W 1 x - W 1 y| ≤ _
    linarith [w 0, w 1]

/-- The coefficients of the change of coordinates are small. -/
lemma coef_small {u u₂ h ζ : ℝ} (hu : 0 < u) (h1 : |u₂| ≤ ζ * u)
    (h2 : |h| ≤ ζ * u) : |u₂ / u| ≤ ζ ∧ |Lift.cc u h| ≤ 2 * ζ := by
  constructor
  · rw [abs_div, abs_of_pos hu, div_le_iff₀ hu]
    exact h1
  · rw [Lift.cc, abs_div, abs_of_pos hu, div_le_iff₀ hu, abs_mul, abs_two]
    linarith

/-- **The strip on one side of a crease.** The constants do not depend on `w` and `l`. -/
theorem exists_side (n : ℕ) {A Y C₁ : ℝ} (hA : 0 ≤ A)
    (hY : 0 < Y) (hC₁ : 0 < C₁) : ∃ C ζ₀ : ℝ, 0 < C ∧ 0 < ζ₀ ∧
    ∀ (d ν σ w l α γ ζ : ℝ) (P : Six.Par), |d| ≤ A → (ν = 1 ∨ ν = -1) → (σ = 1 ∨ σ = -1) →
    0 < w → w ≤ 1 → 0 < l → l ≤ 1 → 0 ≤ ζ → ζ ≤ ζ₀ → ‖P‖ ≤ C₁ * (ζ * w) → |α| ≤ ζ → |γ| ≤ 2 * ζ →
    (∀ q : ℝ², |q 1| < Y → ∀ v, qs (Edge.G n d ν σ w l P) (Edge.Z n d ν σ w l P) q v = 0) →
    ∃ F V Φ g v, SideStrip n Y d ν σ w l α γ C P F V Φ g v := by
  obtain ⟨C₀, ζ₁, hC₀, hζ₁, H₂⟩ := Edge.bounds_side n hA hY hC₁
  obtain ⟨C, hC⟩ : ∃ C, C = 200 * C₀ ^ 2 := ⟨_, rfl⟩
  have hC2 : C₀ ≤ C₀ ^ 2 := by nlinarith
  refine ⟨C, min ζ₁ (1 / (100 * C₀)), by rw [hC]; positivity, by positivity,
    fun d ν σ w l α γ ζ P hd hν hσ hw hw1 hl hl1 hζ hζ0 hP a1 a2 ex ↦ ?_⟩
  obtain ⟨z1, z3⟩ := le_min_iff.1 hζ0
  rw [le_div_iff₀ (by positivity)] at z3
  have B := H₂ d ν σ w l ζ P hd hν hσ hw hw1 hl hl1 hζ z1 hP
  obtain ⟨F, V, F1, V1, FV⟩ := strip_extend hC₀ fun q hq ↦
      ⟨⟨(B q hq).1.1, (B q hq).1.2.1⟩, fun j ↦ ⟨((B q hq).2 j).1, ((B q hq).2 j).2.1⟩⟩
  have hζ1 : ζ * 100 ≤ 1 := by nlinarith
  have hS : Chg.Sma α γ F V (4 * C₀) := by
    refine ⟨by linarith, F1, V1, by linarith, by linarith, ?_⟩
    calc |α| + |γ| * (2 * (4 * C₀)) ≤ ζ + 2 * ζ * (2 * (4 * C₀)) := by gcongr
      _ ≤ 1 / 2 := by nlinarith
  obtain ⟨Φ, hΦ, hb⟩ := hS.exists_homeo
  have ho : ∀ q : ℝ², |q 1| < Y → ∀ᶠ z : ℝ² in 𝓝 q, |z 1| < Y := fun q hq ↦
    ((co 1).continuous.abs.continuousAt (x := q)).eventually (gt_mem_nhds hq)
  have eF : ∀ q : ℝ², |q 1| < Y → F =ᶠ[𝓝 q] Edge.G n d ν σ w l P :=
    fun q hq ↦ (ho q hq).mono fun z hz ↦ (FV z hz).1
  have eV : ∀ q : ℝ², |q 1| < Y → ∀ j, comps V j =ᶠ[𝓝 q] Edge.Z n d ν σ w l P j :=
    fun q hq j ↦ (ho q hq).mono fun z hz ↦ (FV z hz).2 j
  have dF : ∀ q : ℝ², |q 1| < Y → DifferentiableAt ℝ F q :=
    fun q hq ↦ (eF q hq).differentiableAt_iff.2 (B q hq).1.1
  have dV : ∀ q : ℝ², |q 1| < Y → ∀ j, DifferentiableAt ℝ (comps V j) q := fun q hq j ↦
    (eV q hq j).differentiableAt_iff.2 ((B q hq).2 j).1
  have inv : ∀ x y, ‖Φ.symm x - Φ.symm y‖ ≤ 2 * ‖x - y‖ := fun x y ↦ by
    have := (hb (Φ.symm x) (Φ.symm y)).1
    rw [Φ.apply_symm_apply, Φ.apply_symm_apply] at this
    linarith
  have hC3 : 200 * C₀ ^ 2 ≤ C := hC.ge
  have hC0 : 0 ≤ C := by rw [hC]; positivity
  have hpair : ∀ q, Chg.g γ F V Φ (Φ q) = Chg.sc γ F V q ∧ Chg.v α V Φ (Φ q) = Chg.ve α V q :=
    fun q ↦ by
    rw [Chg.g, Chg.v, Φ.symm_apply_apply]
    exact ⟨rfl, rfl⟩
  refine ⟨F, V, Φ, Chg.g γ F V Φ, Chg.v α V Φ, FV, hb, hΦ, hpair, ?_,
    ?_, fun q hq ↦ ?_, fun q hq d ↦ ?_⟩
  · refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
    rw [Real.coe_toNNReal _ hC0, Real.dist_eq, dist_eq_norm]
    have f1 := F1 (Φ.symm x) (Φ.symm y)
    have f2 := hS.V' (Φ.symm x) (Φ.symm y) 0
    have f3 := inv x y
    have hc : |γ / 2| ≤ 1 := by rw [abs_div, abs_two]; linarith
    have e : Chg.g (γ) F V Φ x - Chg.g (γ) F V Φ y =
        (F (Φ.symm x) - F (Φ.symm y)) + γ / 2 * (V (Φ.symm x) 0 - V (Φ.symm y) 0) := by
      rw [Chg.g, Chg.g, Chg.sc, Chg.sc]
      ring
    rw [e]
    calc _ ≤ 4 * C₀ * ‖Φ.symm x - Φ.symm y‖ + 1 * (4 * C₀ * ‖Φ.symm x - Φ.symm y‖) := by
          refine (abs_add_le _ _).trans (add_le_add f1 ?_)
          rw [abs_mul]
          gcongr
      _ = 8 * C₀ * ‖Φ.symm x - Φ.symm y‖ := by ring
      _ ≤ 8 * C₀ * (2 * ‖x - y‖) := by gcongr
      _ = 16 * C₀ * ‖x - y‖ := by ring
      _ ≤ C * ‖x - y‖ := by gcongr; linarith
  · refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
    rw [Real.coe_toNNReal _ hC0, dist_eq_norm, dist_eq_norm]
    have f1 := hS.V' (Φ.symm x) (Φ.symm y) 0
    have f2 := hS.V' (Φ.symm x) (Φ.symm y) 1
    have f3 := inv x y
    refine (vec_norm_le _).trans ?_
    change |V (Φ.symm x) 0 - V (Φ.symm y) 0| +
      |V (Φ.symm x) 1 + α * V (Φ.symm x) 0 - (V (Φ.symm y) 1 + α * V (Φ.symm y) 0)| ≤ _
    have e : V (Φ.symm x) 1 + α * V (Φ.symm x) 0 - (V (Φ.symm y) 1 + α * V (Φ.symm y) 0) =
        (V (Φ.symm x) 1 - V (Φ.symm y) 1) + α * (V (Φ.symm x) 0 - V (Φ.symm y) 0) := by ring
    have ha : |α| ≤ 1 := by linarith
    rw [e]
    calc
      _ ≤ 4 * C₀ * ‖Φ.symm x - Φ.symm y‖ +
          (4 * C₀ * ‖Φ.symm x - Φ.symm y‖ + 1 * (4 * C₀ * ‖Φ.symm x - Φ.symm y‖)) := by
          refine add_le_add f1 ((abs_add_le _ _).trans (add_le_add f2 ?_))
          rw [abs_mul]
          gcongr
      _ = 12 * C₀ * ‖Φ.symm x - Φ.symm y‖ := by ring
      _ ≤ 12 * C₀ * (2 * ‖x - y‖) := by gcongr
      _ = 24 * C₀ * ‖x - y‖ := by ring
      _ ≤ C * ‖x - y‖ := by gcongr; linarith
  · have hA : 0 ≤ C₀ * l / w := by positivity
    obtain ⟨t1, t2⟩ := Chg.hess hΦ hb hS hA hA ((ho q hq).mono fun z hz ↦ dF z hz)
        (fun j ↦ (ho q hq).mono fun z hz ↦ dV z hz j)
        ((B q hq).1.2.2.congr (eF q hq).fderiv) (((B q hq).2 0).2.2.congr (eV q hq 0).fderiv)
    refine ⟨t1, t2.mono ?_⟩
    calc
      4 * (1 + 4 * (4 * C₀)) * (C₀ * l / w + C₀ * l / w) = (8 * C₀ + 128 * C₀ ^ 2) * l / w := by
        ring
      _ ≤ (200 * C₀ ^ 2) * l / w := by gcongr; nlinarith
      _ ≤ C * l / w := by gcongr
  · obtain ⟨-, -, -, p⟩ := Chg.pull hΦ hb (dF q hq) (dV q hq)
    have hdm := Chg.dm_bounds hΦ hb (dF q hq) (dV q hq 0)
    have inj : Function.Injective (Chg.dm (α) (γ) F V q) :=
      (injective_iff_map_eq_zero _).2 fun d hd ↦ by
      have := (hdm d).1
      rw [hd, norm_zero] at this
      exact norm_le_zero_iff.1 (by linarith)
    obtain ⟨d', rfl⟩ :=
      (LinearMap.injective_iff_surjective (f := (Chg.dm (α) (γ) F V q).toLinearMap)).1 inj d
    refine (p d').trans ?_
    rw [qs_congr (eF q hq) (eV q hq), ex q hq d']

/-- **The strip is the pair of Lemma 6.3 close to the cap.** -/
theorem Th.Returned.agree {k : Cst} {T : Th k} {d : ℝ} {n : ℕ}
    {p₁ p₂ ω u u₂ h δ C' Cδ Y C : ℝ} {P : ℝ → Six.Par} {F : ℝ² → ℝ} {V : Fin 2 → ℝ² → ℝ}
    {Φ : ℝ² ≃ₜ ℝ²} {g : ℝ² → ℝ} {v : ℝ² → ℝ²} {R : Region} {a : Fin 2 → ℝ} {a' : ℝ}
    {m : Fin 2 → ℝ² → ℝ} {c₁ C₁ A₁ K₁ : ℝ} (hR : Returned T d n p₁ p₂ ω u u₂ h δ C' Cδ F V Φ g v R)
    (hT : TRow T n P a a' m c₁ C₁ A₁ K₁ F V) {ν : ℝ} (hν : ν = 1 ∨ ν = -1)
    {F' : ℝ² → ℝ} {V' : ℝ² → ℝ²} {Φ' : ℝ² ≃ₜ ℝ²} {g' : ℝ² → ℝ} {v' : ℝ² → ℝ²}
    (S : SideStrip n Y T.d ν T.σ T.w₀ T.l (u₂ / u) (Lift.cc u h) C (P ν) F' V' Φ' g' v')
    {q : ℝ²} (hq : q ∈ T.bx) (hqε : 2 * T.ε ≤ ν * q 1)
    (hqY : |q 1| < Y) : Φ' q = Φ q ∧ g' (Φ q) = g (Φ q) ∧ v' (Φ q) = v (Φ q) := by
  obtain ⟨s1, s2⟩ := hT.side ν hν q hq.1.le hqε
  obtain ⟨r1, r2⟩ := S.strip q hqY
  have hqΩ : q ∉ T.Ωr n := fun h' ↦ by
    have h3 := (hT.bdd q h').2
    have h4 : ν * q 1 ≤ |q 1| := by
      rcases hν with rfl | rfl
      · rw [one_mul]; exact le_abs_self _
      · rw [neg_one_mul]; exact neg_le_abs _
    linarith
  obtain ⟨m1, m2, m3⟩ := hR.map q hq hqΩ
  have f : F' q = F q := r1.trans s1.symm
  have w : ∀ j, V' q j = V j q := fun j ↦ (r2 j).trans (s2 j).symm
  have e1 : Φ' q = Φ q := by
    rw [S.map, m1, Chg.map, Chg.s, f, w]
    obtain ⟨-, e0, e1⟩ := Chg.e_zero
    ext j
    revert j
    refine Fin.forall_fin_two.2 ⟨?_, ?_⟩
    · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, e0]
      change _ = q 0 - _ + _ + _
      ring
    · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, e1]
      change _ = q 1
      ring
  refine ⟨e1, ?_, ?_⟩
  · rw [← e1, (S.pair q).1, e1, m2, Chg.sc, f, w]
  · rw [← e1, (S.pair q).2, e1, m3, Chg.ve, w, w]

namespace SideStrip

variable {n : ℕ} {Y d ν σ w l u u₂ h C : ℝ} {P : Six.Par} {F : ℝ² → ℝ} {V : ℝ² → ℝ²} {Φ : ℝ² ≃ₜ ℝ²}
  {g : ℝ² → ℝ} {v : ℝ² → ℝ²} (S : SideStrip n Y d ν σ w l (u₂ / u) (cc u h) C P F V Φ g v)
include S

/-- On the left the strip is the pair of the first site. -/
theorem left {q : ℝ²} (hq : |q 1| < Y) (H : Edge.G n d ν σ w l P q = ν * d * q 1 ∧
    Edge.Z n d ν σ w l P 0 q = 0 ∧ Edge.Z n d ν σ w l P 1 q = d ^ 2 * q 1) :
    g (Φ q) = ν * d * q 1 ∧ v (Φ q) = !₂[0, d ^ 2 * q 1] := by
  obtain ⟨t1, t2, t3⟩ := H
  obtain ⟨s1, s2⟩ := S.pair q
  obtain ⟨r1, r2⟩ := S.strip q hq
  rw [s1, s2, Chg.sc, Chg.ve, r1, r2, r2, t1, t2, t3]
  exact ⟨by ring, by simp⟩

/-- On the right the strip is the pair of the second site. -/
theorem right {q : ℝ²} (hq : |q 1| < Y) {p₁ p₂ ω x : ℝ} (hx : q 0 = Lift.X (u₂ / u) (cc u h) x (q 1)
    (gR d p₁ p₂ h (ν * q 1) x (q 1)) (vR₁ d p₁ p₂ ω u (ν * q 1) x (q 1))) (H : Edge.G n d ν σ w l
    P q = Lift.H (cc u h) (gR d p₁ p₂ h (ν * q 1) x (q 1)) (vR₁ d p₁ p₂ ω u (ν * q 1) x (q 1)) ∧
    Edge.Z n d ν σ w l P 0 q = vR₁ d p₁ p₂ ω u (ν * q 1) x (q 1) ∧ Edge.Z n d ν σ w l P 1 q =
    Z₂ (u₂ / u) (vR₁ d p₁ p₂ ω u (ν * q 1) x (q 1)) (vR₂ d p₁ p₂ ω u₂ (ν * q 1) x (q 1))) :
    Φ q = !₂[x, q 1] ∧ g !₂[x, q 1] = gR d p₁ p₂ h (ν * q 1) x (q 1) ∧
    v !₂[x, q 1] = !₂[vR₁ d p₁ p₂ ω u (ν * q 1) x (q 1), vR₂ d p₁ p₂ ω u₂ (ν * q 1) x (q 1)] := by
  obtain ⟨t1, t2, t3⟩ := H
  obtain ⟨r1, r2⟩ := S.strip q hq
  obtain ⟨i1, i2, i3⟩ := Lift.inverse (u₂ / u) (cc u h) x (q 1) (gR d p₁ p₂ h (ν * q 1) x (q 1))
      (vR₁ d p₁ p₂ ω u (ν * q 1) x (q 1)) (vR₂ d p₁ p₂ ω u₂ (ν * q 1) x (q 1))
  rw [← hx] at i1
  rw [← r1] at t1
  rw [← r2] at t2 t3
  have e : Φ q = !₂[x, q 1] := by
    rw [S.map q, Chg.map, Chg.s, t1, t2]
    obtain ⟨-, e0, e1⟩ := Chg.e_zero
    ext j
    revert j
    refine Fin.forall_fin_two.2 ⟨?_, ?_⟩
    · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, e0]
      change _ = x
      linarith
    · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, e1]
      change _ = q 1
      ring
  obtain ⟨s1, s2⟩ := S.pair q
  rw [e] at s1 s2
  exact ⟨e, by rw [s1, Chg.sc, t1, t2, i2], by rw [s2, Chg.ve, t2, t3, i3]⟩

end SideStrip

/-- **The strip of an artificial edge.** It joins the pairs of the two sites, which are zero and
affine, along the whole edge. -/
theorem exists_artificial (n : ℕ) {Y : ℝ} (hY : 0 < Y) : ∃ C ζ₀ : ℝ, 0 < C ∧ 0 < ζ₀ ∧ ∀ w l p₁ p₂
    ω u u₂ h ζ : ℝ, 0 < w → w ≤ 1 → 0 < l → l ≤ 1 → u = (2 * n + 1) / 6 * (w * l ^ 2) → u ≤ 1 →
    0 ≤ ζ → ζ ≤ ζ₀ → |p₁| ≤ ζ * u → |p₂| ≤ ζ * u → |ω| ≤ ζ * u → |u₂| ≤ ζ * u → |h| ≤ ζ * u →
    ∃ P : Six.Par, ‖P‖ ≤ C * (ζ * w) ∧ ∃ F V Φ g v, SideStrip n Y 0 1 1 w l (u₂ / u) (cc u h) C
    P F V Φ g v ∧ (∀ q : ℝ², |q 1| < Y → q 0 ≤ -((2 * n + 1) * w) → g (Φ q) = 0 ∧ v (Φ q) = 0) ∧
    ∀ q : ℝ², |q 1| < Y → ∀ x, (2 * n + 1) * w ≤ q 0 → q 0 = Lift.X (u₂ / u) (cc u h) x (q 1)
    (gR 0 p₁ p₂ h 0 x (q 1)) (vR₁ 0 p₁ p₂ ω u 0 x (q 1)) → Φ q = !₂[x, q 1] ∧ g !₂[x, q 1] = gR 0 p₁
    p₂ h 0 x (q 1) ∧ v !₂[x, q 1] = !₂[vR₁ 0 p₁ p₂ ω u 0 x (q 1), vR₂ 0 p₁ p₂ ω u₂ 0 x (q 1)] := by
  obtain ⟨K, ζ₁, hK, hζ₁, H₁⟩ := exists_edge_strip n (le_refl (0 : ℝ)) hY
  obtain ⟨C₀, ζ₂, hC₀, hζ₂, H₂⟩ := exists_side n (le_refl (0 : ℝ)) hY hK
  refine ⟨K + C₀, min ζ₁ ζ₂, by positivity, by positivity,
    fun w l p₁ p₂ ω u u₂ h ζ hw hw1 hl hl1 hu hu1 hζ hζ0 h1 h2 h3 h4 h5 ↦ ?_⟩
  obtain ⟨z1, z2⟩ := le_min_iff.1 hζ0
  obtain ⟨P, P1, -, -, ex, lf, -, rg⟩ := H₁ 0 1 1 w l p₁ p₂ ω u u₂ h ζ (by simp) (.inl rfl)
      (.inl rfl) hw hw1 hl hl1 hu hu1 hζ z1 h1 h2 h3 h4 h5
  have hu0 : 0 < u := by rw [hu]; positivity
  obtain ⟨a1, a2⟩ := coef_small hu0 h4 h5
  obtain ⟨F, V, Φ, g, v, S⟩ := H₂ 0 1 1 w l (u₂ / u) (cc u h) ζ P (by simp) (.inl rfl) (.inl rfl) hw
      hw1 hl hl1 hζ z2 P1 a1 a2 ex
  have hle : C₀ ≤ K + C₀ := by linarith
  refine ⟨P, P1.trans (by gcongr; linarith), F, V, Φ, g, v, { S with
      lip_g := S.lip_g.weaken (Real.toNNReal_le_toNNReal hle)
      lip_v := S.lip_v.weaken (Real.toNNReal_le_toNNReal hle)
      hess := fun q hq ↦ ⟨(S.hess q hq).1, (S.hess q hq).2.mono (by gcongr)⟩ }, fun q hq hq0 ↦ ?_,
          fun q hq x hq0 hx ↦ ?_⟩
  · obtain ⟨t1, t2⟩ := S.left hq (lf q hq hq0)
    rw [t1, t2]
    refine ⟨by ring, ?_⟩
    ext j
    fin_cases j <;> simp
  · have g0 : ∀ t, gR 0 p₁ p₂ h t x (q 1) = gR 0 p₁ p₂ h 0 x (q 1) := fun t ↦ by simp [gR]
    have v1 : ∀ t, vR₁ 0 p₁ p₂ ω u t x (q 1) = vR₁ 0 p₁ p₂ ω u 0 x (q 1) := fun t ↦ by simp [vR₁]
    have v2 : ∀ t, vR₂ 0 p₁ p₂ ω u₂ t x (q 1) = vR₂ 0 p₁ p₂ ω u₂ 0 x (q 1) := fun t ↦ by simp [vR₂]
    rw [← g0 (1 * q 1), ← v1 (1 * q 1)] at hx
    have := S.right hq hx (rg q x hq hq0 hx)
    rwa [g0, v1, v2] at this

end Confinement
