/-
Copyright (c) 2026 Sergio Conti, Francesco Maggi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sergio Conti, Francesco Maggi
-/
import Confinement.Strips.ChainKnots
import Confinement.Strips.Near
import Confinement.Strips.SideStrip

/-!
# Lemma 6.4 for genuine and for artificial edges

The strips of `exists_side`, close to a junction and in the units of the junction, are members of
the fixed families of `Pc.exists_piece`, with parameters of size `C ζ`. This holds on both sides of
a genuine edge, and for artificial edges.
-/

open Set Filter Topology Metric

namespace Confinement

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)

open Six Pc

/-- The conclusion of Lemma 6.4 at the point `q` of the strip, for the pair `(g, v)` at the point
`x`. -/
def Edge.At (ν d σ w l y m : ℝ) (θ : Pc.Th) (N : Set ℝ²) (G : Pc.Th × ℝ² → ℝ)
    (W : Pc.Th × ℝ² → ℝ²) (x : ℝ²) (g : ℝ) (v : ℝ²) : Prop :=
  Edge.loc w y m x ∈ N ∧ g = ν * d * x 1 + σ * (w * l) * G (θ, Edge.loc w y m x) ∧
    v 0 = w * l ^ 2 * W (θ, Edge.loc w y m x) 0 ∧
    v 1 = 2 * ν * d * g - d ^ 2 * x 1 + w * l ^ 2 * W (θ, Edge.loc w y m x) 1

/-- **[CM], Lemma 6.4**, with uniform constants. -/
theorem Edge.near_uniform {n : ℕ} {S' b c ρ r' : ℝ} {K : Set ℝ²} {G : Pc.Th × ℝ² → ℝ}
    {W : Pc.Th × ℝ² → ℝ²} (H : IsPiece S' b c (chain n) K ρ r' G W) (hS : S' = -(2 * n + 1))
    {Y A C : ℝ} (hY : 0 < Y) (hA : 0 ≤ A) (hC : 0 < C) : ∃ C₂ ζ₁ : ℝ, 0 < C₂ ∧ 0 < ζ₁ ∧
    ∀ (d ν σ w l y α γ ζ : ℝ) (P : Six.Par), |d| ≤ A → (ν = 1 ∨ ν = -1) → (σ = 1 ∨ σ = -1) → 0 < w →
    w ≤ 1 → 0 < l → l ≤ 1 → 0 ≤ ζ → ζ ≤ ζ₁ → ‖P‖ ≤ C * (ζ * w) → |y| ≤ Y → |α| ≤ ζ → |γ| ≤ 2 * ζ →
    ‖Edge.par d ν σ w l y α γ P‖ ≤ C₂ * ζ ∧ (∀ x Y' : ℝ, |y + w * Y'| < Y → ∃ q : ℝ²,
    q 1 = y + w * Y' ∧ (1 / 4 ≤ |x| → q 0 = w * x) ∧ Edge.rul w y P q = !₂[x, Y']) ∧ ∀ (F : ℝ² → ℝ)
    (V : ℝ² → ℝ²) (q : ℝ²), F q = Edge.G n d ν σ w l P q → (∀ j, V q j = Edge.Z n d ν σ w l P j q) →
    |q 1| < Y → Edge.rul w y P q ∈ K → Same b c (chain n) (Edge.rul w y P q 0) → Edge.At ν d σ
    w l y (α - ν * γ * d) (Edge.par d ν σ w l y α γ P) (thickening r' K) G W (Chg.map α γ F V q)
    (Chg.sc γ F V q) (Chg.ve α V q) ∧ Edge.loc w y (α - ν * γ * d) (Chg.map α γ F V q) =
    Pc.pt S' b c (chain n) (Edge.par d ν σ w l y α γ P) (Edge.rul w y P q) := by
  obtain ⟨S, hS1, hSq⟩ := exists_ql_bound
  obtain ⟨C₂, hC₂⟩ : ∃ C₂, C₂ = C + C * Y + 2 * A + 2 := ⟨_, rfl⟩
  have hC₂0 : 0 < C₂ := by rw [hC₂]; positivity
  have hρ := H.hρ
  refine ⟨C₂, min (ρ / (2 * C₂)) (1 / (2 * S * C * Y)), hC₂0, by positivity,
    fun d ν σ w l y α γ ζ P hd hν hσ hw hw1 hl hl1 hζ hζ1 hP hy hα hγ ↦ ?_⟩
  obtain ⟨z1, z2⟩ := le_min_iff.1 hζ1
  rw [le_div_iff₀ (by positivity)] at z1 z2
  have hpar := Edge.par_le (y := y) hC.le hY.le hν hσ hw hw1 hl hl1 hζ hd hP hy hα hγ
  rw [← hC₂] at hpar
  refine ⟨hpar, ?_⟩
  have hP2 : ‖P.2‖ ≤ C * (ζ * w) := (norm_snd_le P).trans hP
  have O : Ruled.Ord (ql P.2) (S * (C * (ζ * w))) (S * (C * (ζ * w))) (Y / w) := by
    refine ⟨fun s ↦ ((hSq P.2).1 s).trans (by gcongr),
      fun s t ↦ ((hSq P.2).2 s t).trans (by gcongr), by positivity, ?_⟩
    have : S * (C * (ζ * w)) * (Y / w) = ζ * (2 * S * C * Y) / 2 := by field_simp
    rw [this]
    linarith
  refine ⟨fun x Y' hY' ↦ Edge.exists_rul hw O x (by rwa [mul_div_cancel₀ _ hw.ne']),
    fun F V q hF hV hq hK h ↦ ?_⟩
  have hq' : |q 1| < w * (Y / w) := by rwa [mul_div_cancel₀ _ hw.ne']
  have hθ : ‖Edge.par d ν σ w l y α γ P‖ < ρ := hpar.trans_lt (by linarith)
  obtain ⟨m0, m, e1, e2, e3⟩ := Edge.near H hS hν hσ hw O hF hV hq' hθ hK h
  have e : Chg.map α γ F V q 1 = q 1 := by simp [Chg.map, e]
  exact ⟨⟨m, by rw [e]; exact e1, e2, by rw [e]; exact e3⟩, m0⟩

/-- **Lemma 6.4** for the strips of `exists_side`, on both sides of genuine edges and for artificial
edges. Here `y` is the ordinate of the junction. -/
theorem SideStrip.near {n : ℕ} {S' b c ρ r' : ℝ}
    {K : Set ℝ²} {G : Pc.Th × ℝ² → ℝ} {W : Pc.Th × ℝ² → ℝ²}
    (H : IsPiece S' b c (chain n) K ρ r' G W) (hS : S' = -(2 * n + 1)) {Y A C : ℝ} (hY : 0 < Y)
    (hA : 0 ≤ A) (hC : 0 < C) : ∃ C₂ ζ₁ : ℝ, 0 < C₂ ∧ 0 < ζ₁ ∧ ∀ (d ν σ w l α γ ζ C' : ℝ)
    (P : Six.Par) (F : ℝ² → ℝ) (V : ℝ² → ℝ²) (Φ : ℝ² ≃ₜ ℝ²) (g : ℝ² → ℝ) (v : ℝ² → ℝ²),
    SideStrip n Y d ν σ w l α γ C' P F V Φ g v → |d| ≤ A → (ν = 1 ∨ ν = -1) → (σ = 1 ∨ σ = -1) →
    0 < w → w ≤ 1 → 0 < l → l ≤ 1 → 0 ≤ ζ → ζ ≤ ζ₁ → ‖P‖ ≤ C * (ζ * w) → |α| ≤ ζ → |γ| ≤ 2 * ζ →
    ∀ y : ℝ, |y| ≤ Y → ‖Edge.par d ν σ w l y α γ P‖ ≤ C₂ * ζ ∧ (∀ x Y' : ℝ, |y + w * Y'| < Y →
    ∃ q : ℝ², q 1 = y + w * Y' ∧ (1 / 4 ≤ |x| → q 0 = w * x) ∧ Edge.rul w y P q = !₂[x, Y']) ∧
    ∀ q : ℝ², |q 1| < Y → Edge.rul w y P q ∈ K → Same b c (chain n) (Edge.rul w y P q 0) →
    Edge.At ν d σ w l y (α - ν * γ * d) (Edge.par d ν σ w l y α γ P) (thickening r' K)
    G W (Φ q) (g (Φ q)) (v (Φ q)) ∧ Edge.loc w y (α - ν * γ * d) (Φ q) =
    Pc.pt S' b c (chain n) (Edge.par d ν σ w l y α γ P) (Edge.rul w y P q) := by
  obtain ⟨C₂, ζ₁, hC₂, hζ₁, H₁⟩ := Edge.near_uniform H hS hY hA hC
  refine ⟨C₂, ζ₁, hC₂,
    hζ₁, fun d ν σ w l α γ ζ C' P F V Φ g v S hd hν hσ hw hw1 hl hl1 hζ hζ1 hP a1 a2 y hy ↦ ?_⟩
  obtain ⟨b1, b0, b2⟩ := H₁ d ν σ w l y α γ ζ P hd hν hσ hw hw1 hl hl1 hζ hζ1 hP hy a1 a2
  refine ⟨b1, b0, fun q hq hK hs ↦ ?_⟩
  obtain ⟨s1, s2⟩ := S.strip q hq
  have := b2 F V q s1 s2 hq hK hs
  rwa [← S.map q, ← (S.pair q).1, ← (S.pair q).2] at this

end Confinement
