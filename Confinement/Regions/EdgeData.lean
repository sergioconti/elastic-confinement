/-
Copyright (c) 2026 Sergio Conti, Francesco Maggi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sergio Conti, Francesco Maggi
-/
import Confinement.Regions.TentsMesh
import Confinement.Strips.Sided
import Confinement.Junction.MeshJunction

/-!
# The strips and the tent of an edge

[CM], Section 7.2. For each edge and each admissible number of teeth there are two strips, one for
each side, and for a genuine edge also the rounded crease which connects them. For an artificial
edge the two strips are the same (`mesh_edge`). The constants depend only on the number of teeth.
-/

open Set Metric Filter Topology
open scoped RealInnerProductSpace NNReal

namespace Confinement

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)

open GFrame (J inner_two)

/-- The constant of a strip can be increased. -/
lemma Sided.mono_C {n : ℕ} {Y d ν w l p₁ p₂ ω u u₂ h ζ C C' : ℝ} {P : Six.Par}
    {F : ℝ² → ℝ} {V : ℝ² → ℝ²} {Φ' : ℝ² ≃ₜ ℝ²} {g' : ℝ² → ℝ} {v' : ℝ² → ℝ²}
    (S : Sided n Y d ν w l p₁ p₂ ω u u₂ h ζ C P F V Φ' g' v') (hC : C ≤ C') (hζ : 0 ≤ ζ)
    (hw : 0 ≤ w) (hl : 0 ≤ l) : Sided n Y d ν w l p₁ p₂ ω u u₂ h ζ C' P F V Φ' g' v' where
  small := S.small.trans (by gcongr)
  side :=
    { S.side with
      lip_g := S.side.lip_g.weaken (Real.toNNReal_le_toNNReal hC)
      lip_v := S.side.lip_v.weaken (Real.toNNReal_le_toNNReal hC)
      hess := fun q hq ↦ ⟨(S.side.hess q hq).1, (S.side.hess q hq).2.mono (by gcongr)⟩ }
  left := S.left
  right := S.right

lemma Unit.w_le_one {K₀ u : ℝ} (hK : 1 ≤ K₀) (hu : 0 < u) (hl : Unit.l K₀ u ≤ 1)
    (n : ℕ) : Unit.w K₀ n u ≤ 1 := by
  have hK0 : 0 < K₀ := by linarith
  have t0 := Unit.l_pos hK0 hu
  have h1 : Unit.l K₀ u ^ 4 ≤ 1 := pow_le_one₀ t0.le hl
  have h2 : 1 * 1 ≤ K₀ * (2 * n + 1) := by
    gcongr
    linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
  rw [Unit.w, div_le_one (by positivity)]
  linarith

namespace Dyadic.Dart

variable {a₀ κ K : ℝ} {R : Region} {N : ℕ} {x : Key × ℕ → ℝ} {Y : Coord R.β R.A a₀}

/-- The strips `gs ν`, `vs ν` on the two sides of the edge `e`, and the rounded crease. -/
structure EdgeData (M : MeshOK κ K N x Y) (F : ℝ² → ℝ) (V : ℝ² → ℝ²)
    (g : Fc R.β R.A a₀ → ℝ²) (r : ℝ) (m s : Dart N x Y → ℝ) (K₀ ζ Yk θ δ' Cs C₁ Cδ' : ℝ)
    {k : Cst} (e : Dart N x Y) (n : ℕ) (gs : ℝ → ℝ² → ℝ) (vs : ℝ → ℝ² → ℝ²) (T : Th k)
    (Φ : ℝ² ≃ₜ ℝ²) (gt : ℝ² → ℝ) (vt : ℝ² → ℝ²) (Rt : Region) : Prop where
  strip : ∀ ν, ν = 1 ∨ ν = -1 → HasSided M F V g r m s K₀ ζ n Yk Cs e ν (gs ν) (vs ν)
  art : (e.op M).q = e.q → gs (-1) = gs 1 ∧ vs (-1) = vs 1
  par : (e.op M).q ≠ e.q → TentPar M F V g r m s K₀ e n T
  ret : (e.op M).q ≠ e.q → let E := nums M F V g r m s e
    ∃ (G₀ : ℝ² → ℝ) (V₀ : Fin 2 → ℝ² → ℝ),
    Th.Returned T (dd M g r e) n (E.p 0) (E.p 1) E.ω (E.b 0) (E.b 1) E.c δ' C₁ Cδ' G₀ V₀ Φ gt vt Rt
  strand : (e.op M).q ≠ e.q → let E := nums M F V g r m s e
    ∀ ν, ν = 1 ∨ ν = -1 →
    ∃ (C₂ : ℝ) (P₁ : Six.Par) (F₁ : ℝ² → ℝ) (V₁ : ℝ² → ℝ²) (Φ₁ : ℝ² ≃ₜ ℝ²), Th.Strand T n Yk
    (dd M g r e) ν 1 (E.p 0) (E.p 1) E.ω (E.b 0) (E.b 1) E.c ζ C₂ Φ gt vt P₁ F₁ V₁ Φ₁ (gs ν) (vs ν)
  width : (e.op M).q ≠ e.q → 3 * T.ε ≤ Yk ∧ 80 * T.ε ≤ θ

/-- An artificial edge. -/
lemma edge_art (M : MeshOK κ K N x Y) {F : ℝ² → ℝ} {V : ℝ² → ℝ²} {g : Fc R.β R.A a₀ → ℝ²}
    {r : ℝ} {m s : Dart N x Y → ℝ} {K₀ ζ Yk θ δ' Cs C₁ C₂ Cδ' ζ₀ : ℝ} {k : Cst}
    (T0 : Th k) {n : ℕ} (HA : ∀ w l p₁ p₂ ω u u₂ h ζ : ℝ,
    0 < w → w ≤ 1 → 0 < l → l ≤ 1 → u = (2 * n + 1) / 6 * (w * l ^ 2) → u ≤ 1 → 0 ≤ ζ → ζ ≤ ζ₀ →
    |p₁| ≤ ζ * u → |p₂| ≤ ζ * u → |ω| ≤ ζ * u → |u₂| ≤ ζ * u → |h| ≤ ζ * u → ∃ P F V Φ g v, ∀ ν : ℝ,
    Sided n Yk 0 ν w l p₁ p₂ ω u u₂ h ζ C₂ P F V Φ g v) {e : Dart N x Y} (he : (e.op M).q = e.q)
    (hK₁ : 1 ≤ K₀) (hC : C₂ ≤ Cs) (hζ : 0 ≤ ζ) (hζ₀ : ζ ≤ ζ₀) (hu : 0 < (nums M F V g r m s e).b 0)
    (u1 : (nums M F V g r m s e).b 0 ≤ 1) (u2 : Unit.l K₀ ((nums M F V g r m s e).b 0) ≤ 1)
    (n3 : |(nums M F V g r m s e).p 0| ≤ ζ * (nums M F V g r m s e).b 0)
    (n4 : |(nums M F V g r m s e).p 1| ≤ ζ * (nums M F V g r m s e).b 0)
    (n6 : |(nums M F V g r m s e).ω| ≤ ζ * (nums M F V g r m s e).b 0)
    (n2 : |(nums M F V g r m s e).b 1| ≤ ζ * (nums M F V g r m s e).b 0)
    (n5 : |(nums M F V g r m s e).c| ≤ ζ * (nums M F V g r m s e).b 0) :
    ∃ (gs : ℝ → ℝ² → ℝ) (vs : ℝ → ℝ² → ℝ²) (T : Th k) (Φ : ℝ² ≃ₜ ℝ²) (gt : ℝ² → ℝ) (vt : ℝ² → ℝ²)
    (Rt : Region), EdgeData M F V g r m s K₀ ζ Yk θ δ' Cs C₁ Cδ' e n gs vs T Φ gt vt Rt := by
  have hK0 : 0 < K₀ := by linarith
  obtain ⟨t1, t2, t3, -, t5, t6, t7, -⟩ := Unit.spec hK0 hu n
  have t0 := Unit.l_pos hK0 hu
  obtain ⟨P', F', V', Φ', g', v', HA⟩ :=
    HA _ _ _ _ _ _ _ _ _ t2 (Unit.w_le_one hK₁ hu u2 n) t0 u2 t5 u1 hζ hζ₀ n3 n4 n6 n2 n5
  have h0 : dd M g r e = 0 := by
    rw [dd, jmp, he, sub_self, inner_zero_right, zero_div, mul_zero, zero_div]
  exact ⟨fun _ ↦ g', fun _ ↦ v', T0, Homeomorph.refl _, fun _ ↦ 0, fun _ ↦ 0, R,
    { strip := fun ν _ ↦ ⟨P', F', V', Φ', by rw [h0]; exact (HA ν).mono_C hC hζ t2.le t0.le⟩
      art := fun _ ↦ ⟨rfl, rfl⟩
      par := fun h ↦ absurd he h
      ret := fun h ↦ absurd he h
      strand := fun h ↦ absurd he h
      width := fun h ↦ absurd he h }⟩

/-- A genuine edge. -/
lemma edge_gen (M : MeshOK κ K N x Y) {F : ℝ² → ℝ} {V : ℝ² → ℝ²} {g : Fc R.β R.A a₀ → ℝ²}
    {r : ℝ} {m s : Dart N x Y → ℝ} {K₀ ζ Yk θ δ' Cs C₁ Cδ' : ℝ} {k : Cst}
    {n : ℕ} {e : Dart N x Y} (he : (e.op M).q ≠ e.q) (hC : C₁ ≤ Cs) (hζ : 0 ≤ ζ) (hθ :
    3 * Unit.ε K₀ n ((nums M F V g r m s e).b 0) ≤ 3 * θ / 80) (HT : let E := nums M F V g r m s e
        ∃ T : Th k, TentPar M F V g r m s K₀ e n T ∧ 3 * T.ε ≤ Yk ∧ ∃ (G' : ℝ² → ℝ)
        (V' : Fin 2 → ℝ² → ℝ) (Φ : ℝ² ≃ₜ ℝ²) (g' : ℝ² → ℝ) (v' : ℝ² → ℝ²) (R' : Region),
        Th.Returned T (dd M g r e) n (E.p 0) (E.p 1) E.ω (E.b 0) (E.b 1) E.c δ' C₁ Cδ' G' V'
        Φ g' v' R' ∧ ∀ ν : ℝ, ν = 1 ∨ ν = -1 → ∃ (P₁ : Six.Par) (F₁ : ℝ² → ℝ) (V₁ : ℝ² → ℝ²)
        (Φ₁ : ℝ² ≃ₜ ℝ²) (g₁ : ℝ² → ℝ) (v₁ : ℝ² → ℝ²), Th.Strand T n Yk (dd M g r e) ν 1 (E.p 0)
        (E.p 1) E.ω (E.b 0) (E.b 1) E.c ζ C₁ Φ g' v' P₁ F₁ V₁ Φ₁ g₁ v₁) : ∃ (gs : ℝ → ℝ² → ℝ)
        (vs : ℝ → ℝ² → ℝ²) (T : Th k) (Φ : ℝ² ≃ₜ ℝ²) (gt : ℝ² → ℝ) (vt : ℝ² → ℝ²) (Rt : Region),
        EdgeData M F V g r m s K₀ ζ Yk θ δ' Cs C₁ Cδ' e n gs vs T Φ gt vt Rt := by
  obtain ⟨T, p1, p2, G₀, V₀, Φ, gt, vt, Rt, p3, p4⟩ := HT
  choose! P₁ F₁ V₁ Φ₁ g₁ v₁ p4 using p4
  exact ⟨g₁, v₁, T, Φ, gt, vt, Rt,
    { strip := fun ν hν ↦ ⟨P₁ ν, F₁ ν, V₁ ν, Φ₁ ν, by
        have := (p4 ν hν).sided.mono_C hC hζ T.w₀_pos.le T.hl.le
        rwa [p1.w, p1.l] at this⟩
      art := fun h ↦ absurd h he
      par := fun _ ↦ p1
      ret := fun _ ↦ ⟨G₀, V₀, p3⟩
      strand := fun _ ν hν ↦ ⟨C₁, P₁ ν, F₁ ν, V₁ ν, Φ₁ ν, p4 ν hν⟩
      width := fun _ ↦ ⟨p2, by rw [p1.ε]; linarith⟩ }⟩

/-- **The strips and the rounded crease of every edge.** -/
theorem mesh_edge {κ K B C : ℝ} (hκ : 0 < κ) (hK : 1 ≤ K)
    (hB : 1 ≤ B) (hC : 0 < C) : ∃ k : Cst, ∀ Yk : ℝ,
    0 < Yk → ∃ C₁ Cs : ℕ → ℝ, (∀ n, 0 < C₁ n) ∧ (∀ n, 0 < Cs n) ∧ ∀ (n : ℕ) (θ : ℝ), 0 < θ →
    ∃ T₁ : ℝ, 1 ≤ T₁ ∧ ∀ δ' : ℝ, 0 < δ' → ∃ Cδ' : ℝ, 0 < Cδ' ∧ ∀ (δ Cδ a₀ K₀ r : ℝ) (F : ℝ² → ℝ)
    (V : ℝ² → ℝ²) (R : Region) (N : ℕ) (x : Key × ℕ → ℝ) (Y : Coord R.β R.A a₀) (G : ℝ² → ℝ)
    (Z : ℝ² → ℝ²) (g : Fc R.β R.A a₀ → ℝ²) (A : Fc R.β R.A a₀ → ℝ² →L[ℝ] ℝ²)
    (M : MeshOK κ K N x Y) (P : Dart N x Y → ℝ²) (m s : Dart N x Y → ℝ), Good δ Cδ a₀ F V R →
    ScalarOK B a₀ F R Y G g → (∀ q, ∀ z ∈ tri (Y.S q), Z z = V (Y.S q 0) + A q (z - Y.S q 0)) →
    (∀ q d, ⟪A q d, d⟫ = ⟪g q, d⟫ ^ 2) → (∀ q q', Crease q q' → R.β (eA q.1) ≤ ‖g q - g q'‖) →
    1 / 2 ≤ r → r < 1 → Junctions M F V G g r (C * (δ + a₀)) P m s →
    T₁ * (δ + a₀) ≤ 1 → T₁ ≤ K₀ → T₁ * (6 * K₀ * (1 - r ^ 2)) ≤ 1 → ∀ e : Dart N x Y,
    (|m e| ≤ 1 / 4 ∧ 0 < (nums M F V g r m s e).b 0 ∧ 0 < Lift.T₀ ((nums M F V g r m s e).p 0)
    ((nums M F V g r m s e).b 0) (nums M F V g r m s e).c ∧ (nums M F V g r m s e).b 0 ≤ 5 / 4 *
    (1 - r ^ 2) ∧ 1 / 2 * (1 - r ^ 2) ≤ (nums M F V g r m s e).b 0) ∧ ∃ (gs : ℝ → ℝ² → ℝ) (vs : ℝ →
    ℝ² → ℝ²) (T : Th k) (Φ : ℝ² ≃ₜ ℝ²) (gt : ℝ² → ℝ) (vt : ℝ² → ℝ²) (Rt : Region), EdgeData M F V g
    r m s K₀ (2 * (c₅ κ K B C * (δ + a₀))) Yk θ δ' (Cs n) (C₁ n) Cδ' e n gs vs T Φ gt vt Rt := by
  obtain ⟨k, ⟨T0⟩, HT⟩ := mesh_tent hκ hK hB hC
  refine ⟨k, fun Yk hYk ↦ ?_⟩
  choose Ta C₁ hTa hC₁ HT using fun n ↦ HT n Yk hYk
  choose C₂ ζ₀ hC₂ hζ₀ HA using fun n ↦ exists_artificial_sided n hYk
  refine ⟨C₁, fun n ↦ max (C₁ n) (C₂ n), hC₁, fun n ↦ lt_max_of_lt_left (hC₁ n), fun n θ hθ ↦ ?_⟩
  obtain ⟨-, -, -, -, k5⟩ := const_pos hκ hK hB hC
  obtain ⟨Tb, q1, q2, q3, q4, Hb⟩ :=
    tent_const (Yk := 3 * θ / 80) k5 hC one_pos (hζ₀ n) (by positivity)
  refine ⟨Ta n + Tb, by linarith [hTa n], fun δ' hδ' ↦ ?_⟩
  obtain ⟨Cδ', hCδ', HT⟩ := HT n δ' hδ'
  refine ⟨Cδ', hCδ', ?_⟩
  intro δ Cδ a₀ K₀ r F V R N x Y G Z g A M P m s hG S hZ hA hJ hr hr1 Ju hTε hK₁ hTK e
  obtain ⟨ε0, -⟩ := sum_pos hG S M
  have a0 := hTa n
  have hr0 : 0 ≤ r := by linarith
  have hτ : 0 < 1 - r ^ 2 := by nlinarith
  have hτ1 : 1 - r ^ 2 ≤ 1 := by linarith [sq_nonneg r]
  have hK0 : 0 < K₀ := by linarith
  have HA := HA n
  have b0 : 0 ≤ 6 * K₀ * (1 - r ^ 2) := by positivity
  have hTεa : Ta n * (δ + a₀) ≤ 1 := le_trans (by gcongr; linarith) hTε
  have hTεb : Tb * (δ + a₀) ≤ 1 := le_trans (by gcongr; linarith) hTε
  have hTKa : Ta n * (6 * K₀ * (1 - r ^ 2)) ≤ 1 := le_trans (by gcongr; linarith) hTK
  have hTKb : Tb * (6 * K₀ * (1 - r ^ 2)) ≤ 1 := le_trans (by gcongr; linarith) hTK
  have HT :=
    HT δ Cδ a₀ K₀ r F V R N x Y G Z g A M P m s hG S hZ hA hJ hr hr1 Ju hTεa (by linarith) hTKa e
  obtain ⟨s4, s5, s6⟩ := Hb _ ε0 hTεb
  have η0 : 0 < c₅ κ K B C * (δ + a₀) := by positivity
  have hm : |m e| ≤ 1 / 4 := (Ju.small e).2.1.trans s6
  obtain ⟨n1, n2, n3, n4, n5, n6, n7, n8⟩ := nums_small hG M S Ju hC hr0 hr1 s4 e
  obtain ⟨hu, huτ, up, hs, hh⟩ := small_num η0 s4 hτ n1 n5 n7 q1 (by linarith : Tb ≤ K₀) hTKb
  obtain ⟨u1, u2, u3, u4, u5⟩ :=
    unit_num (n := n) one_pos (by positivity) q1 q2 q3 q4 (by linarith : Tb ≤ K₀) hTKb hu huτ
  obtain ⟨t1, t2, t3, -, t5, t6, t7, -⟩ := Unit.spec hK0 hu n
  have t0 := Unit.l_pos hK0 hu
  have hTp := T₀_pos hu hh (by linarith : |(nums M F V g r m s e).p 0| ≤ 1 / 4)
  have huτ' : 1 / 2 * (1 - r ^ 2) ≤ (nums M F V g r m s e).b 0 := (le_of_eq (by ring)).trans n7.le
  refine ⟨⟨hm, hu, hTp, huτ, huτ'⟩, ?_⟩
  have hζ : 0 ≤ 2 * (c₅ κ K B C * (δ + a₀)) := by positivity
  by_cases he : (e.op M).q = e.q
  · exact edge_art M T0 HA he (by linarith) (le_max_right _ _) hζ s5 hu u1 u2 (n3.trans up)
      (n4.trans up) (n6.trans up) (n2.trans up) (n5.trans up)
  · exact edge_gen M he (le_max_left _ _) hζ u5 (HT he)

end Dyadic.Dart

end Confinement
