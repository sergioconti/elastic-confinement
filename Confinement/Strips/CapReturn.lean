/-
Copyright (c) 2026 Sergio Conti, Francesco Maggi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sergio Conti, Francesco Maggi
-/
import Confinement.Strips.CapEdge
import Confinement.Strips.Shear
import Confinement.Strips.WingJet

/-!
# The cap in the original coordinates

[CM], Section 6.3: Lemma 6.3 for the row of teeth with the strips attached (`Th.exists_edge_cap`).
The pair of that theorem is defined in a box around the cut, and we extend it to the plane as a
Lipschitz pair. In the teeth the new pair is admissible, in the rest of the box it is exact, and its
scalar has bounded second derivatives in the entire box. On both sides of the row the pair is the
given one.
-/

open MeasureTheory Set Metric Filter Topology
open scoped NNReal ENNReal

namespace Confinement

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)

open Bx

/-- A function which is Lipschitz in a rectangle has a Lipschitz extension. -/
lemma extend_box {f : ℝ² → ℝ} {K : ℝ} (hK : 0 ≤ K) {S : Set ℝ²} (hS : Convex ℝ S)
    (h : ∀ q ∈ S, Lp K f q) : ∃ F : ℝ² → ℝ, LipschitzWith K.toNNReal F ∧ ∀ q ∈ S, F q = f q := by
  have hL : LipschitzOnWith K.toNNReal f S := LipschitzOnWith.of_dist_le_mul fun q hq q' hq' ↦ by
    rw [dist_eq_norm, dist_eq_norm, Real.coe_toNNReal _ hK]
    exact lp_segment fun z hz ↦ h z (hS.segment_subset hq' hq hz)
  obtain ⟨F, h1, h2⟩ := hL.extend_real
  exact ⟨F, h1, fun q hq ↦ (h2 hq).symm⟩

lemma volume_box_le {a b : ℝ} (ha : 0 ≤ a) :
    volume {q : ℝ² | |q 0| ≤ a ∧ |q 1| ≤ b} ≤ ENNReal.ofReal (4 * a * b) := by
  have e : {q : ℝ² | |q 0| ≤ a ∧ |q 1| ≤ b} =
      (WithLp.ofLp : ℝ² → Fin 2 → ℝ) ⁻¹' Icc ![-a, -b] ![a, b] := by
    ext q
    simp only [mem_ofPred_eq, mem_preimage, mem_Icc, Pi.le_def, Fin.forall_fin_two, abs_le]
    change _ ↔ (-a ≤ q 0 ∧ -b ≤ q 1) ∧ q 0 ≤ a ∧ q 1 ≤ b
    tauto
  rw [e, (PiLp.volume_preserving_ofLp (Fin 2)).measure_preimage measurableSet_Icc.nullMeasurableSet,
    Real.volume_Icc_pi, Fin.prod_univ_two]
  change ENNReal.ofReal (a - -a) * ENNReal.ofReal (b - -b) ≤ _
  rw [← ENNReal.ofReal_mul (by linarith)]
  exact ENNReal.ofReal_le_ofReal (le_of_eq (by ring))

namespace Th

open Lift

variable {k : Cst}

/-- The box around the cut. -/
def bx (T : Th k) : Set ℝ² := {q | |q 0| < 1 / (4 * k.Λ) ∧ |q 1| < 3 * T.ε}

/-- **The cap in the original coordinates.** The pair `(G, V)` is the one of `exists_edge_cap`, and
`(g, v)` is the pair in the original coordinates. -/
structure Returned (T : Th k) (d : ℝ) (n : ℕ) (p₁ p₂ ω u u₂ h δ C Cδ : ℝ) (G : ℝ² → ℝ)
    (V : Fin 2 → ℝ² → ℝ) (Φ : ℝ² ≃ₜ ℝ²) (g : ℝ² → ℝ) (v : ℝ² → ℝ²) (R : Region) : Prop where
  bilip : ∀ P Q, 1 / 2 * ‖P - Q‖ ≤ ‖Φ P - Φ Q‖ ∧ ‖Φ P - Φ Q‖ ≤ 2 * ‖P - Q‖
  snd : ∀ q, Φ q 1 = q 1
  cut : (2 * n + 1) * T.w₀ ≤ 1 / (40 * k.Λ)
  /-- outside of the teeth the change of coordinates and the pair are given by [CM], (6.10) -/
  map : ∀ q ∈ T.bx, q ∉ T.Ωr n →
    Φ q = !₂[q 0 - u₂ / u * q 1 + Lift.cc u h * G q + Lift.cc u h ^ 2 / 4 * V 0 q, q 1] ∧
    g (Φ q) = G q + Lift.cc u h / 2 * V 0 q ∧ v (Φ q) = !₂[V 0 q, V 1 q + u₂ / u * V 0 q]
  /-- the entire crease, up to the sites -/
  wide : ∀ q : ℝ², |q 1| < 3 * T.ε → (2 * n + 1) * T.w₀ ≤ |q 0| →
    Φ q = Chg.map (u₂ / u) (Lift.cc u h) (T.wG d p₁ p₂ ω u u₂ h) (T.wV d p₁ p₂ ω u u₂ h) q ∧
    g (Φ q) = Chg.sc (Lift.cc u h) (T.wG d p₁ p₂ ω u u₂ h) (T.wV d p₁ p₂ ω u u₂ h) q ∧
    v (Φ q) = Chg.ve (u₂ / u) (T.wV d p₁ p₂ ω u u₂ h) q
  /-- it is exact, and the second derivatives are bounded by `C` divided by the width -/
  wing : ∀ q : ℝ², |q 1| < 3 * T.ε → (2 * n + 1) * T.w₀ < |q 0| →
    0 < T.ξ (q 0) → (∀ᶠ x in 𝓝 (Φ q), DifferentiableAt ℝ g x) ∧
    Lp (C / T.ξ (q 0)) (fderiv ℝ g) (Φ q) ∧ ∀ d, qs g (comps v) (Φ q) d = 0
  region : R.Ω = Φ '' T.Ωr n
  bdd : ∀ q ∈ T.Ωr n, |q 0| < (2 * n + 1) * T.w₀ ∧ |q 1| < 2 * T.ε
  adm : Admissible δ Cδ g v R
  A_le : R.A ≤ Cδ / T.ε
  β_le : ∀ q, R.β q ≤ C * T.l
  lip_g : LipschitzWith C.toNNReal g
  lip_v : LipschitzWith C.toNNReal v
  hess : ∀ q ∈ T.bx, (∀ᶠ x in 𝓝 (Φ q), DifferentiableAt ℝ g x) ∧ Lp (Cδ / T.ε) (fderiv ℝ g) (Φ q)
  exact : ∀ᵐ x, x ∈ Φ '' T.bx → x ∉ R.Ω → ∀ d, qs g (comps v) x d = 0
  volume_le : volume R.Ω ≤ ENNReal.ofReal (C * (T.w₀ * T.ε))
  /-- the crease on the left of the teeth -/
  left : ∀ ν : ℝ, (ν = 1 ∨ ν = -1) → ∀ q ∈ T.bx, q 0 ≤ -((2 * n + 1) * T.w₀) → 2 * T.ε ≤ ν * q 1 →
    g (Φ q) = d * |(Φ q) 1| ∧ v (Φ q) = !₂[0, d ^ 2 * (Φ q) 1]
  /-- the pair of the other site on the right of the teeth -/
  right : ∀ ν : ℝ, (ν = 1 ∨ ν = -1) → ∀ x y : ℝ, 2 * T.ε ≤ ν * y →
    ∀ q ∈ T.bx, (2 * n + 1) * T.w₀ ≤ q 0 → q 1 = y → q 0 = Lift.X (u₂ / u) (Lift.cc u h)
    x y (gR d p₁ p₂ h |y| x y) (vR₁ d p₁ p₂ ω u |y| x y) → Φ q = !₂[x, y] ∧ g !₂[x, y] =
    gR d p₁ p₂ h |y| x y ∧ v !₂[x, y] = !₂[vR₁ d p₁ p₂ ω u |y| x y, vR₂ d p₁ p₂ ω u₂ |y| x y]

/-- **[CM], Lemma 6.3**, for the cap. The constants `δ₀`, `ζ₀` and `C` do not depend on `δ`. -/
theorem exists_cap (k : Cst) (n : ℕ) {Y : ℝ} (hY : 0 < Y) : ∃ δ₀ ζ₀ C : ℝ,
    0 < δ₀ ∧ 0 < ζ₀ ∧ 0 < C ∧ ∀ δ : ℝ, 0 < δ → ∃ Cδ : ℝ, 0 < Cδ ∧ ∀ T : Th k, T.z = 0 → T.l ≤ δ₀ →
    T.ε / T.l ^ 3 ≤ δ₀ → ∀ p₁ p₂ ω u u₂ h ζ : ℝ, u = (2 * n + 1) / 6 * (T.w₀ * T.l ^ 2) → u ≤ 1 →
    0 ≤ ζ → ζ ≤ ζ₀ → |p₁| ≤ ζ * u → |p₂| ≤ ζ * u → |ω| ≤ ζ * u → |u₂| ≤ ζ * u → |h| ≤ ζ * u →
    ∃ P : ℝ → Six.Par, (∀ ν, ν = 1 ∨ ν = -1 → ‖P ν‖ ≤ C * (ζ * T.w₀) ∧ (∀ q : ℝ², |q 1| < Y → ∀ v,
    qs (Edge.G n T.d ν T.σ T.w₀ T.l (P ν)) (Edge.Z n T.d ν T.σ T.w₀ T.l (P ν)) q v = 0) ∧ (∀ q : ℝ²,
    |q 1| < Y → q 0 ≤ -((2 * n + 1) * T.w₀) → Edge.G n T.d ν T.σ T.w₀ T.l (P ν) q = ν * T.d * q 1 ∧
    Edge.Z n T.d ν T.σ T.w₀ T.l (P ν) 0 q = 0 ∧ Edge.Z n T.d ν T.σ T.w₀ T.l (P ν) 1 q = T.d ^ 2 *
    q 1) ∧ ∀ (q : ℝ²) (x : ℝ), |q 1| < Y → (2 * n + 1) * T.w₀ ≤ q 0 → q 0 = Lift.X (u₂ / u)
    (Lift.cc u h) x (q 1) (gR T.d p₁ p₂ h (ν * q 1) x (q 1)) (vR₁ T.d p₁ p₂ ω u (ν * q 1) x (q 1)) →
    Edge.G n T.d ν T.σ T.w₀ T.l (P ν) q = Lift.H (Lift.cc u h) (gR T.d p₁ p₂ h (ν * q 1) x (q 1))
    (vR₁ T.d p₁ p₂ ω u (ν * q 1) x (q 1)) ∧ Edge.Z n T.d ν T.σ T.w₀ T.l (P ν) 0 q =
    vR₁ T.d p₁ p₂ ω u (ν * q 1) x (q 1) ∧ Edge.Z n T.d ν T.σ T.w₀ T.l (P ν) 1 q = Z₂ (u₂ / u)
    (vR₁ T.d p₁ p₂ ω u (ν * q 1) x (q 1)) (vR₂ T.d p₁ p₂ ω u₂ (ν * q 1) x (q 1))) ∧ ∃ G V,
    (∃ c C' K, TRow T n P (ga p₁ p₂ ω u u₂ h) (Ap p₁ u h) (gm T.d p₁ p₂ ω u u₂ h) c C' K K G V) ∧
    ∃ Φ g v R, Returned T T.d n p₁ p₂ ω u u₂ h δ C Cδ G V Φ g v R := by
  obtain ⟨δ₁, ζ₁, c, C₁, K, hδ₁, hζ₁, hc, hC₁, hK, H₁⟩ := exists_edge_cap k n hY
  obtain ⟨C₂, η, hC₂, hη, H₂⟩ := shear hc hC₁.le (2 * (K + wC k)).toNNReal
  have hΛ := k.hΛ
  have hn : (0 : ℝ) < 2 * n + 1 := by positivity
  have hwC := wC_pos k
  obtain ⟨Cw, hCw, HW⟩ := wing_jet k
  obtain ⟨L, hL⟩ : ∃ L, L = 2 * (K + wC k) := ⟨_, rfl⟩
  have hL0 : 0 ≤ L := by rw [hL]; positivity
  obtain ⟨Ce, hCe⟩ : ∃ Ce, Ce = 4 * (1 + 4 * L) * (Cw + Cw) := ⟨_, rfl⟩
  have hCe0 : 0 ≤ Ce := by rw [hCe]; positivity
  refine ⟨min δ₁ (min (Y / 3) (1 / (40 * k.Λ * (2 * n + 1)))),
    min ζ₁ (min (min (η / 3) (1 / (6 * (1 + 2 * L)))) (1 / 4)),
    K + C₂ + 32 * (2 * n + 1) + Ce, by positivity, by positivity, by positivity, fun δ hδ ↦ ?_⟩
  obtain ⟨Cδ, hCδ, H₃⟩ := H₂ δ hδ
  refine ⟨Cδ * (1 + K), by positivity,
    fun T hz hl hε3 p₁ p₂ ω u u₂ h ζ hu hu1 hζ hζ0 h1 h2 h3 h4 h5 ↦ ?_⟩
  simp only [le_min_iff] at hl hε3 hζ0
  have hl0 := T.hl
  have hl1 := T.hl1
  have hε := T.hε
  have hw := T.w₀_pos
  obtain ⟨P, HP, G, V, R⟩ := H₁ T hz hl.1 hε3.1 p₁ p₂ ω u u₂ h ζ hu hu1 hζ hζ0.1 h1 h2 h3 h4 h5
  have hC : K ≤ K + C₂ + 32 * (2 * n + 1) + Ce := by linarith
  have hC' : C₂ ≤ K + C₂ + 32 * (2 * n + 1) + Ce := by linarith
  refine ⟨P, fun ν hν ↦ ⟨(HP ν hν).1.trans (by gcongr), (HP ν hν).2⟩, G, V, ⟨c, C₁, K, R⟩, ?_⟩
  -- the box
  have e3 : T.ε ≤ T.ε / T.l ^ 3 := le_div_self hε.le (by positivity) (pow_le_one₀ hl0.le hl1)
  have hw3 : (2 * n + 1) * T.w₀ ≤ 1 / (40 * k.Λ) := by
    have := (w_le.trans e3).trans hε3.2.2
    calc (2 * n + 1) * T.w₀ ≤ (2 * n + 1) * (1 / (40 * k.Λ * (2 * n + 1))) := by gcongr
      _ = _ := by field_simp
  have hw4 : 1 / (40 * k.Λ) < 1 / (4 * k.Λ) :=
    one_div_lt_one_div_of_lt (by positivity) (by linarith)
  have hw2 : (2 * n + 1) * T.w₀ ≤ 1 / (4 * k.Λ) := hw3.trans hw4.le
  have hε1 : T.ε ≤ 1 := (e3.trans hε3.2.2).trans (by
    rw [div_le_one (by positivity)]
    have : (0 : ℝ) ≤ n := n.cast_nonneg
    nlinarith [mul_nonneg (by linarith : 0 ≤ k.Λ) this])
  have hu0 : 0 < u := by rw [hu]; positivity
  have hUo : IsOpen T.bx := isOpen_box _ _
  have hUc : Convex ℝ T.bx := convex_box _ _
  have hU : ∀ q ∈ T.bx, |q 0| ≤ 1 / (4 * k.Λ) ∧ |q 1| < 4 * T.ε :=
    fun q hq ↦ ⟨hq.1.le, by linarith [hq.2]⟩
  have hΩ : T.Ωr n ⊆ T.bx := fun q hq ↦ by
    obtain ⟨b1, b2⟩ := R.bdd q hq
    exact ⟨b1.trans_le hw2, by linarith⟩
  -- the crease in the entire strip
  obtain ⟨G', hG'⟩ : ∃ G' : ℝ² → ℝ,
      G' = fun q ↦ if |q 0| < 1 / (4 * k.Λ) then G q else T.wG T.d p₁ p₂ ω u u₂ h q := ⟨_, rfl⟩
  obtain ⟨Z', hZ'⟩ : ∃ Z' : Fin 2 → ℝ² → ℝ, Z' =
      fun j q ↦ if |q 0| < 1 / (4 * k.Λ) then V j q else T.wZ T.d p₁ p₂ ω u u₂ h j q := ⟨_, rfl⟩
  obtain ⟨Q, hQ⟩ : ∃ Q : Set ℝ², Q = {q | |q 1| < 3 * T.ε} := ⟨_, rfl⟩
  have hQo : IsOpen Q := by
    rw [hQ]
    exact isOpen_lt (co 1).continuous.abs continuous_const
  have hQc : Convex ℝ Q := by
    have := (convex_ball (0 : ℝ) (3 * T.ε)).linear_preimage (co 1).toLinearMap
    rw [hQ]
    convert this using 1
    ext q
    simp
  have hbQ : T.bx ⊆ Q := fun q hq ↦ by rw [hQ]; exact hq.2
  have in' : ∀ q ∈ T.bx, G' q = G q ∧ ∀ j, Z' j q = V j q := fun q hq ↦ by
    rw [hG', hZ']
    exact ⟨ite_eq_left hq.1, fun j ↦ ite_eq_left hq.1⟩
  have out' : ∀ q ∈ Q, (2 * n + 1) * T.w₀ ≤ |q 0| → G' q = T.wG T.d p₁ p₂ ω u u₂ h q ∧
      ∀ j, Z' j q = T.wZ T.d p₁ p₂ ω u u₂ h j q := fun q hq h0 ↦ by
    rw [hQ] at hq
    have hq : |q 1| < 3 * T.ε := hq
    rw [hG', hZ']
    dsimp only
    by_cases h6 : |q 0| < 1 / (4 * k.Λ)
    · obtain ⟨c1, c2⟩ := wing_cap hz hu R (by linarith) h6.le h0
      rw [ite_eq_left h6]
      exact ⟨c1, fun j ↦ by rw [ite_eq_left h6, c2]⟩
    · rw [ite_eq_right h6]
      exact ⟨rfl, fun j ↦ ite_eq_right h6⟩
  have lp' : ∀ q ∈ Q, Lp (K + wC k) G' q ∧ ∀ j, Lp (K + wC k) (Z' j) q := fun q hq ↦ by
    have hq' : |q 1| < 3 * T.ε := by rwa [hQ] at hq
    by_cases h6 : |q 0| < 1 / (4 * k.Λ)
    · have hq2 : q ∈ T.bx := ⟨h6, hq'⟩
      obtain ⟨r1, r2⟩ := R.lip q (hU q hq2).1 (hU q hq2).2
      have ev : ∀ᶠ z in 𝓝 q, z ∈ T.bx := hUo.mem_nhds hq2
      exact ⟨(r1.mono (by linarith)).congr (ev.mono fun z hz ↦ (in' z hz).1),
        fun j ↦ ((r2 j).mono (by linarith)).congr (ev.mono fun z hz ↦ (in' z hz).2 j)⟩
    · have h7 : (2 * n + 1) * T.w₀ < |q 0| := by linarith
      have h8 : T.w₀ / 4 < |q 0| := by
        have : 0 ≤ (n : ℝ) * T.w₀ := by positivity
        linarith
      obtain ⟨r1, r2⟩ := wing_pair_lp hε1 hu0 hu1 hζ hζ0.2.2 h1 h2 h3 h4 h5 h8
      have ev : ∀ᶠ z in 𝓝 q, z ∈ Q ∧ (2 * n + 1) * T.w₀ < |z 0| :=
        Filter.Eventually.and (hQo.mem_nhds hq)
          ((co 0).continuous.abs.continuousAt.eventually (lt_mem_nhds h7))
      exact ⟨(r1.mono (by linarith)).congr (ev.mono fun z hz ↦ (out' z hz.1 hz.2.le).1),
        fun j ↦ ((r2 j).mono (by linarith)).congr (ev.mono fun z hz ↦ (out' z hz.1 hz.2.le).2 j)⟩
  -- the extension to the plane
  have hKw : 0 ≤ K + wC k := by positivity
  obtain ⟨F, F1, F3⟩ := extend_box hKw hQc fun q hq ↦ (lp' q hq).1
  choose W W1 W3 using fun j ↦ extend_box hKw hQc fun q hq ↦ (lp' q hq).2 j
  have F2 : ∀ q ∈ T.bx, F q = G q := fun q hq ↦ (F3 q (hbQ hq)).trans (in' q hq).1
  have W2 : ∀ j, ∀ q ∈ T.bx, W j q = V j q := fun j q hq ↦ (W3 j q (hbQ hq)).trans ((in' q hq).2 j)
  obtain ⟨V', hV'⟩ : ∃ V' : ℝ² → ℝ², V' = fun q ↦ !₂[W 0 q, W 1 q] := ⟨_, rfl⟩
  have hcV : ∀ j, comps V' j = W j := by
    refine Fin.forall_fin_two.2 ⟨?_, ?_⟩ <;> funext q <;> rw [comps, hV'] <;> rfl
  have hF : LipschitzWith (2 * (K + wC k)).toNNReal F :=
    F1.weaken (Real.toNNReal_le_toNNReal (by linarith))
  have hV : LipschitzWith (2 * (K + wC k)).toNNReal V' := LipschitzWith.of_dist_le_mul fun x y ↦ by
    rw [Real.coe_toNNReal _ (by positivity), dist_eq_norm, dist_eq_norm]
    have w : ∀ j, |W j x - W j y| ≤ (K + wC k) * ‖x - y‖ := fun j ↦ by
      have := (W1 j).dist_le_mul x y
      rwa [Real.coe_toNNReal _ hKw, Real.dist_eq, dist_eq_norm] at this
    refine (vec_norm_le _).trans ?_
    have e0 : (V' x - V' y) 0 = W 0 x - W 0 y := by rw [← hcV]; rfl
    have e1 : (V' x - V' y) 1 = W 1 x - W 1 y := by rw [← hcV]; rfl
    rw [e0, e1]
    linarith [w 0, w 1]
  have eF : ∀ q ∈ T.bx, F =ᶠ[𝓝 q] G :=
    fun q hq ↦ by filter_upwards [hUo.mem_nhds hq] with z hz using F2 z hz
  have eW : ∀ q ∈ T.bx, ∀ j, comps V' j =ᶠ[𝓝 q] V j := fun q hq j ↦ by
    rw [hcV]
    filter_upwards [hUo.mem_nhds hq] with z hz using W2 j z hz
  have eq : ∀ q ∈ T.bx, ∀ d, qs F (comps V') q d = qs G V q d :=
    fun q hq d ↦ qs_congr (eF q hq) (eW q hq) d
  have hj : ∀ q ∈ T.bx, (∀ᶠ z in 𝓝 q, DifferentiableAt ℝ F z) ∧ Lp (K / T.ε) (fderiv ℝ F) q :=
    fun q hq ↦ jet_congr (eF q hq) (R.hess q (hU q hq).1 (hU q hq).2)
  obtain ⟨Rg, hRg⟩ : ∃ Rg : Region, Rg = ⟨T.Ωr n, T.βr n, K / T.ε⟩ := ⟨_, rfl⟩
  have hTS : TwoSided c C₁ F V' Rg := by
    rw [hRg]
    refine ⟨isOpen_Ωr, by positivity, fun q hq ↦ βr_pos hq, fun q hq ↦ βr_zero hq,
      R.β_lip, ⟨_, hF⟩, ⟨_, hV⟩, fun q hq ↦ (hj q (hΩ hq)).1.self_of_nhds,
      fun x y hxy ↦ lp_segment fun z hz ↦ (hj z (hΩ (hxy (by rwa [segment_symm] at hz)))).2, ?_⟩
    filter_upwards [R.defect] with q hq hqΩ d
    rw [eq q (hΩ hqΩ)]
    exact hq hqΩ d
  have ha : |u₂ / u| + |Lift.cc u h| ≤ η := by
    have a1 : |u₂ / u| ≤ ζ := by rw [abs_div, abs_of_pos hu0, div_le_iff₀ hu0]; exact h4
    have a2 : |Lift.cc u h| ≤ 2 * ζ := by
      rw [Lift.cc, abs_div, abs_of_pos hu0, div_le_iff₀ hu0, abs_mul, abs_two]
      linarith
    linarith [hζ0.2.1.1]
  obtain ⟨F₁, V₁, Φ, g, v, R', S⟩ := H₃ F V' Rg T.bx (u₂ / u) (Lift.cc u h) hTS hF hV
      (fun q ↦ by rw [hRg]; exact (βr_le (T := T) (n := n) q).trans hl1) hUo (by rw [hRg]; exact hΩ)
      (by rw [hRg]; exact hj) (by
      rw [hRg]
      filter_upwards [R.exact] with q hq hqU hqΩ d
      rw [eq q hqU]
      exact hq hqU.1 (hU q hqU).2 hqΩ d) ha
  have eΩ : Rg.Ω = T.Ωr n := by rw [hRg]
  have eA : Rg.A = K / T.ε := by rw [hRg]
  have hV0 : ∀ q ∈ T.bx, ∀ j, V' q j = V j q := fun q hq j ↦ (eW q hq j).self_of_nhds
  have hmap : ∀ q ∈ T.bx, q ∉ T.Ωr n →
      Φ q = !₂[q 0 - u₂ / u * q 1 + Lift.cc u h * G q + Lift.cc u h ^ 2 / 4 * V 0 q, q 1] ∧
      g (Φ q) = G q + Lift.cc u h / 2 * V 0 q ∧ v (Φ q) = !₂[V 0 q, V 1 q + u₂ / u * V 0 q] :=
    fun q hq hqΩ ↦ by
    have hqΩ' : q ∉ Rg.Ω := by rwa [eΩ]
    obtain ⟨a1, a2⟩ := S.off q hqΩ'
    obtain ⟨a3, a4⟩ := S.pair q hqΩ'
    have a5 := F2 q hq
    refine ⟨?_, ?_, ?_⟩
    · rw [S.map q, Chg.map, Chg.s, a1, a2, a5, hV0 q hq]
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
    · rw [a3, Chg.sc, a5, hV0 q hq]
    · rw [a4, Chg.ve, hV0 q hq, hV0 q hq]
  have hout : ∀ q : ℝ², (2 * n + 1) * T.w₀ ≤ |q 0| → q ∉ T.Ωr n :=
    fun q hq hqΩ ↦ by linarith [(R.bdd q hqΩ).1]
  have habs : ∀ {ν y : ℝ}, (ν = 1 ∨ ν = -1) → 2 * T.ε ≤ ν * y → |y| = ν * y := fun {ν y} hν hy ↦ by
    rcases hν with rfl | rfl
    · rw [abs_of_nonneg (by linarith)]; ring
    · rw [abs_of_nonpos (by linarith)]; ring
  have hYε : ∀ q ∈ T.bx, |q 1| < Y := fun q hq ↦ by linarith [hq.2, e3.trans hε3.2.1]
  have hwide : ∀ q : ℝ², |q 1| < 3 * T.ε → (2 * n + 1) * T.w₀ ≤ |q 0| →
      Φ q = Chg.map (u₂ / u) (Lift.cc u h) (T.wG T.d p₁ p₂ ω u u₂ h) (T.wV T.d p₁ p₂ ω u u₂ h) q ∧
      g (Φ q) = Chg.sc (Lift.cc u h) (T.wG T.d p₁ p₂ ω u u₂ h) (T.wV T.d p₁ p₂ ω u u₂ h) q ∧
      v (Φ q) = Chg.ve (u₂ / u) (T.wV T.d p₁ p₂ ω u u₂ h) q := fun q hq h0 ↦ by
    have hqQ : q ∈ Q := by rw [hQ]; exact hq
    have hqΩ' : q ∉ Rg.Ω := by rw [eΩ]; exact hout q h0
    obtain ⟨a1, a2⟩ := S.off q hqΩ'
    obtain ⟨a3, a4⟩ := S.pair q hqΩ'
    obtain ⟨b1, b2⟩ := out' q hqQ h0
    have a5 : F q = T.wG T.d p₁ p₂ ω u u₂ h q := (F3 q hqQ).trans b1
    have a6 : V' q = T.wV T.d p₁ p₂ ω u u₂ h q := by
      rw [hV', wV]
      dsimp only
      rw [W3 0 q hqQ, W3 1 q hqQ, b2, b2]
    refine ⟨?_, ?_, ?_⟩
    · rw [S.map q, Chg.map, Chg.map, Chg.s, Chg.s, a1, a2, a5, a6]
    · rw [a3, Chg.sc, Chg.sc, a5, a6]
    · rw [a4, Chg.ve, Chg.ve, a6]
  have hwing : ∀ q : ℝ², |q 1| < 3 * T.ε → (2 * n + 1) * T.w₀ < |q 0| → 0 < T.ξ (q 0) →
      (∀ᶠ x in 𝓝 (Φ q), DifferentiableAt ℝ g x) ∧ Lp ((K + C₂ + 32 * (2 * n + 1) + Ce) / T.ξ (q 0))
      (fderiv ℝ g) (Φ q) ∧ ∀ d, qs g (comps v) (Φ q) d = 0 := fun q hq h0 hξ ↦ by
    have hwq : T.w₀ / 4 < |q 0| := by
      have : 0 ≤ (n : ℝ) * T.w₀ := by positivity
      linarith
    have hζ4 := hζ0.2.2
    have a1 : |u₂ / u| ≤ ζ := by rw [abs_div, abs_of_pos hu0, div_le_iff₀ hu0]; exact h4
    have a2 : |Lift.cc u h| ≤ 2 * ζ := by
      rw [Lift.cc, abs_div, abs_of_pos hu0, div_le_iff₀ hu0, abs_mul, abs_two]
      linarith
    have a3 : ζ * (1 + 2 * L) ≤ 1 / 6 := by
      have := hζ0.2.1.2
      rw [le_div_iff₀ (by positivity)] at this
      linarith
    have hP : |P₁ p₁ u h| ≤ 1 := by
      obtain ⟨-, -, s1, -⟩ := sizes (ν := 1) hu0 hu1 hζ hζ4
          (by rw [abs_of_pos T.d_pos]; exact T.hd1 : |T.d| ≤ k.D) abs_one h1 h2 h3 h4 h5
      have : ζ * u ≤ 1 / 4 * 1 := by gcongr
      linarith
    have hSma : Chg.Sma (u₂ / u) (Lift.cc u h) F V' L := by
      refine ⟨hL0, fun P Q ↦ ?_, fun P Q ↦ ?_, by linarith, by linarith, ?_⟩
      · have := hF.dist_le_mul P Q
        rwa [Real.coe_toNNReal _ (by positivity), Real.dist_eq, dist_eq_norm, ← hL] at this
      · have := hV.dist_le_mul P Q
        rwa [Real.coe_toNNReal _ (by positivity), dist_eq_norm, dist_eq_norm, ← hL] at this
      · have : |Lift.cc u h| * (2 * L) ≤ 2 * ζ * (2 * L) := by gcongr
        have : 0 ≤ ζ * L := by positivity
        linarith
    have ev : ∀ᶠ z in 𝓝 q, z ∈ Q ∧ (2 * n + 1) * T.w₀ < |z 0| :=
      Filter.Eventually.and (hQo.mem_nhds (by rw [hQ]; exact hq))
        ((co 0).continuous.abs.continuousAt.eventually (lt_mem_nhds h0))
    have eF : F =ᶠ[𝓝 q] T.wG T.d p₁ p₂ ω u u₂ h :=
      ev.mono fun z hz ↦ (F3 z hz.1).trans (out' z hz.1 hz.2.le).1
    have eV : ∀ j, comps V' j =ᶠ[𝓝 q] T.wZ T.d p₁ p₂ ω u u₂ h j := fun j ↦ ev.mono fun z hz ↦ by
      rw [hcV]
      exact (W3 j z hz.1).trans ((out' z hz.1 hz.2.le).2 j)
    obtain ⟨b1, b2, b3, b4⟩ := HW T hε1 p₁ p₂ ω u u₂ h hP q hwq hξ
    obtain ⟨c1, c2⟩ := jet_congr eF ⟨b1, b2⟩
    obtain ⟨-, c4⟩ := jet_congr (eV 0) ⟨b3 0, b4⟩
    have hA : 0 ≤ Cw / T.ξ (q 0) := by positivity
    obtain ⟨t1, t2, t3⟩ := Chg.transfer hSma (Φ := Φ) (g := g) (v := v) (ev.mono fun z hz ↦ by
      have hzΩ : z ∉ Rg.Ω := by rw [eΩ]; exact hout z hz.2.le
      obtain ⟨a1, a2⟩ := S.off z hzΩ
      obtain ⟨a3, a4⟩ := S.pair z hzΩ
      exact ⟨by rw [S.map z, Chg.map, Chg.map, Chg.s, Chg.s, a1, a2], a3, a4⟩) hA hA c1 (fun j ↦
        ((b3 j).and (eV j).eventuallyEq_nhds).mono fun z hz ↦ hz.2.differentiableAt_iff.2 hz.1) c2
        c4 (fun d ↦ by rw [qs_congr eF eV]; exact wing_exact hε1 hwq hξ d)
    refine ⟨t1, t2.mono ?_, t3⟩
    rw [show 4 * (1 + 4 * L) * (Cw / T.ξ (q 0) + Cw / T.ξ (q 0)) = Ce / T.ξ (q 0) by rw [hCe]; ring]
    gcongr
    linarith
  refine ⟨Φ, g, v, R', S.bilip, fun q ↦ by rw [S.map q]; simp [Chg.map, Confinement.e], hw3,
    hmap, hwide, hwing, by rw [S.region, eΩ], fun q hq ↦ R.bdd q hq, ?_, ?_, fun x ↦ ?_,
    S.lip_g.weaken (Real.toNNReal_le_toNNReal hC'), S.lip_v.weaken (Real.toNNReal_le_toNNReal hC'),
    fun q hq ↦ ?_, ?_, ?_, fun ν hν q hq hq0 hy ↦ ?_, fun ν hν x y hy q hq hq0 hqy hx ↦ ?_⟩
  · refine { S.adm
        with fderiv_defect_le := fun q hq i j ↦ (S.adm.fderiv_defect_le q hq i j).trans ?_ }
    have a1 := (S.adm.β_pos q hq).le
    have a2 := S.adm.A_pos.le
    have : Cδ ≤ Cδ * (1 + K) := le_mul_of_one_le_right hCδ.le (by linarith)
    gcongr
  · refine S.A_le.trans ?_
    rw [eA, ← mul_div_assoc]
    gcongr
    linarith
  · obtain ⟨q, rfl⟩ := Φ.surjective x
    refine (S.β_le q).trans ?_
    rw [hRg]
    change C₂ * T.βr n q ≤ _
    have := βr_le (n := n) (T := T) q
    calc _ ≤ C₂ * T.l := by gcongr
      _ ≤ _ := by gcongr
  · obtain ⟨j1, j2⟩ := S.hess q hq
    refine ⟨j1, j2.mono ?_⟩
    rw [eA, ← mul_div_assoc]
    gcongr
    linarith
  · rw [S.region]
    exact S.exact
  · refine S.volume_le.trans ?_
    rw [eΩ]
    have b1 : volume (T.Ωr n) ≤ ENNReal.ofReal (4 * ((2 * n + 1) * T.w₀) * (2 * T.ε)) :=
      (measure_mono (t := {q : ℝ² | |q 0| ≤ (2 * n + 1) * T.w₀ ∧ |q 1| ≤ 2 * T.ε})
        fun q hq ↦ ⟨(R.bdd q hq).1.le, (R.bdd q hq).2.le⟩).trans
        (volume_box_le (by positivity))
    calc
      4 * volume (T.Ωr n) ≤
          ENNReal.ofReal 4 * ENNReal.ofReal (4 * ((2 * n + 1) * T.w₀) * (2 * T.ε)) := by
          rw [show ENNReal.ofReal 4 = 4 by simp]
          gcongr
      _ = ENNReal.ofReal (4 * (4 * ((2 * n + 1) * T.w₀) * (2 * T.ε))) :=
        (ENNReal.ofReal_mul (by norm_num)).symm
      _ ≤ _ := by
        refine ENNReal.ofReal_le_ofReal ?_
        calc _ = 32 * (2 * n + 1) * (T.w₀ * T.ε) := by ring
          _ ≤ _ := by gcongr; linarith
  · have hn' : (2 * n + 1) * T.w₀ ≤ |q 0| := by linarith [neg_le_abs (q 0)]
    obtain ⟨m1, m2, m3⟩ := hmap q hq (hout q hn')
    obtain ⟨s1, s2⟩ := R.side ν hν q (hU q hq).1 hy
    obtain ⟨t1, t2, t3⟩ := (HP ν hν).2.2.1 q (hYε q hq) hq0
    have e1 : (Φ q) 1 = q 1 := by rw [m1]; rfl
    rw [m2, m3, e1, s1, s2, s2, t1, t2, t3, habs hν hy]
    refine ⟨by ring, by simp⟩
  · subst hqy
    have hn' : (2 * n + 1) * T.w₀ ≤ |q 0| := hq0.trans (le_abs_self _)
    obtain ⟨m1, m2, m3⟩ := hmap q hq (hout q hn')
    obtain ⟨s1, s2⟩ := R.side ν hν q (hU q hq).1 hy
    rw [habs hν hy] at hx ⊢
    obtain ⟨t1, t2, t3⟩ := (HP ν hν).2.2.2 q x (hYε q hq) hq0 hx
    obtain ⟨i1, i2, i3⟩ :=
      Lift.inverse (u₂ / u) (Lift.cc u h) x (q 1) (gR T.d p₁ p₂ h (ν * q 1) x (q 1))
        (vR₁ T.d p₁ p₂ ω u (ν * q 1) x (q 1)) (vR₂ T.d p₁ p₂ ω u₂ (ν * q 1) x (q 1))
    rw [← hx] at i1
    rw [s1, s2, t1, t2] at m1 m2
    rw [s2, s2, t2, t3] at m3
    have e : Φ q = !₂[x, q 1] := by rw [m1, i1]
    rw [e] at m2 m3
    exact ⟨e, by rw [m2, i2], by rw [m3, i3]⟩

end Th

end Confinement
