/-
Copyright (c) 2026 Sergio Conti, Francesco Maggi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sergio Conti, Francesco Maggi
-/
import Confinement.Mesh.Pair

/-!
# The piecewise affine pair: existence and bounds

[CM], Section 4.2, (4.2), and the boundary values. The gauge at an edge is the one with slope zero
at the larger endpoint.
-/

open Set Metric Topology Filter
open scoped RealInnerProductSpace

namespace Confinement

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)

namespace Dyadic

variable {β : ℝ² → ℝ} {A₀ a₀ : ℝ} {F : ℝ² → ℝ} {V : ℝ² → ℝ²}

/-- `(G, Z)` is the piecewise affine pair with the values `W`; outside of `Ω` it is `(F, V)`. -/
structure IsPair (W : Values F V β A₀ a₀) (G : ℝ² → ℝ) (Z : ℝ² → ℝ²) : Prop where
  G_eq : ∀ q, ∀ z ∈ tri (W.Y.S q), G z = aff (W.Y.S q) (W.vG q) z
  Z_eq : ∀ q, ∀ z ∈ tri (W.Y.S q), Z z = aff (W.Y.S q) (W.vZ q) z
  off : ∀ z, ¬ 0 < β z → G z = F z ∧ Z z = V z
  cont_G : ContinuousOn G {z | 0 < β z}
  cont_Z : ContinuousOn Z {z | 0 < β z}

/-- **The piecewise affine pair exists.** -/
theorem exists_pair (hA : 0 < A₀) (ha : 0 < a₀) (ha' : a₀ < 1 / 2)
    (hβ : ∀ z w, |β z - β w| ≤ A₀ * ‖z - w‖) (W : Values F V β A₀ a₀) : ∃ G Z, IsPair W G Z := by
  obtain ⟨G, h1, h2, h3⟩ := exists_interp (S := W.Y.S) (v := W.vG) F (W.Y.orient_S hA ha ha' hβ)
    (W.Y.iUnion_S hA ha ha' hβ) (fun i j _ ↦ W.Y.conform_S hA ha ha' hβ i j)
    (fun z hz ↦ W.Y.locallyFinite_S hA ha ha' hβ hz) (W.Y.compat hA ha ha' hβ F W.nG W.C.G)
  obtain ⟨Z, k1, k2, k3⟩ := exists_interp (S := W.Y.S) (v := W.vZ) V (W.Y.orient_S hA ha ha' hβ)
    (W.Y.iUnion_S hA ha ha' hβ) (fun i j _ ↦ W.Y.conform_S hA ha ha' hβ i j)
    (fun z hz ↦ W.Y.locallyFinite_S hA ha ha' hβ hz) (W.Y.compat hA ha ha' hβ V W.nZ W.C.Z)
  exact ⟨G, Z, h1, k1, fun z hz ↦ ⟨h2 z hz, k2 z hz⟩, h3, k3⟩

lemma Values.val_zero (W : Values F V β A₀ a₀) (q : Fc β A₀ a₀) :
    W.vG q 0 = F (W.Y.S q 0) ∧ W.vZ q 0 = V (W.Y.S q 0) := by
  obtain ⟨p, _ | s⟩ := q <;> exact ⟨rfl, rfl⟩

section

variable (hA : 0 < A₀) (ha : 0 < a₀) (ha' : a₀ < 1 / 2) (hβ : ∀ z w, |β z - β w| ≤ A₀ * ‖z - w‖)

include hA ha ha' hβ

/-- The pair is affine on each affine triangle, with the linear parts in `Parts`. -/
lemma IsPair.affine {W : Values F V β A₀ a₀} {G : ℝ² → ℝ} {Z : ℝ² → ℝ²} (hP : IsPair W G Z)
    {q : Fc β A₀ a₀} {K ε : ℝ} {g₀ g : ℝ² →L[ℝ] ℝ} {A : ℝ² →L[ℝ] ℝ²}
    (h : Parts W q K ε g₀ g A) {z : ℝ²} (hz : z ∈ tri (W.Y.S q)) :
    G z = F (W.Y.S q 0) + (eframe F V β (eA q.1) (eB q.1)).gOf (edgeL (eA q.1) (eB q.1))
    g (z - W.Y.S q 0) ∧ Z z = V (W.Y.S q 0) +
    (eframe F V β (eA q.1) (eB q.1)).AOf (edgeL (eA q.1) (eB q.1)) g A (z - W.Y.S q 0) := by
  rw [hP.G_eq q z hz, hP.Z_eq q z hz, ← (W.val_zero q).1, ← (W.val_zero q).2]
  exact ⟨aff_lin (W.Y.orient_S hA ha ha' hβ q) _ _ (h.val_G 1) (h.val_G 2) z,
    aff_lin (W.Y.orient_S hA ha ha' hβ q) _ _ (h.val_Z 1) (h.val_Z 2) z⟩

/-- At the vertices of the triangulation the pair has the given values. -/
lemma IsPair.vertex {W : Values F V β A₀ a₀} {G : ℝ² → ℝ} {Z : ℝ² → ℝ²} (hP : IsPair W G Z)
    (q : Fc β A₀ a₀) : G (W.Y.S q 0) = F (W.Y.S q 0) ∧ Z (W.Y.S q 0) = V (W.Y.S q 0) := by
  have h : W.Y.S q 0 ∈ tri (W.Y.S q) := subset_convexHull ℝ _ (mem_range_self 0)
  have hS := W.Y.orient_S hA ha ha' hβ q
  rw [hP.G_eq q _ h, hP.Z_eq q _ h, aff_vertex hS, aff_vertex hS]
  exact W.val_zero q

end

section

variable {δ Cδ : ℝ} {R : Region}

/-- The size of the affine triangles. -/
lemma Coord.subset_ball (h : Good δ Cδ a₀ F V R) (Y : Coord R.β R.A a₀) (q : Fc R.β R.A a₀) :
    tri (Y.S q) ⊆ closedBall (eA q.1) (starK * edgeH (eA q.1) (eB q.1)) := fun z hz ↦ by
  have hA := h.adm.A_pos
  have hβ := h.adm.β_lip
  obtain ⟨σ, -, h1⟩ := Y.near_T hA h.a_pos h.a_lt hβ hz
  obtain ⟨-, -, -, -, hball⟩ := edge_size h.adm h.a_pos h.a_le' (atEdge (sd σ q.1))
  rw [(sd_ends hA h.a_pos h.a_lt hβ σ q.1).1, (sd_ends hA h.a_pos h.a_lt hβ σ q.1).2] at hball
  refine convexHull_min ?_ (convex_closedBall _ _) h1
  rintro _ ⟨i, rfl⟩
  exact hball i

/-- **The estimates (4.2)** on one affine triangle: `l` is half the length of the edge, `D = β` at
its larger endpoint, and the gauge is the one of this point. -/
theorem IsPair.bounds (h : Good δ Cδ a₀ F V R) {W : Values F V R.β R.A a₀} {G : ℝ² → ℝ}
    {Z : ℝ² → ℝ²} (hP : IsPair W G Z) {q : Fc R.β R.A a₀} {K ε : ℝ} (hK : 0 ≤ K)
    (herr : err δ a₀ ≤ 1) {g₀ g : ℝ² →L[ℝ] ℝ} {A : ℝ² →L[ℝ] ℝ²} (hq : Parts W q K ε g₀ g A)
    {z : ℝ²} (hz : z ∈ tri (W.Y.S q)) : |G z - F z| ≤ (2 + 2 * starK * (1 + K)) *
    (edgeH (eA q.1) (eB q.1) * R.β (eA q.1)) ∧ ‖Z z - V z - (2 * (G z - F z)) • dvec F (eA q.1)‖ ≤
    (2 + 2 * starK * (1 + K)) * (edgeH (eA q.1) (eB q.1) * R.β (eA q.1) ^ 2) := by
  have hE := atEdge q.1
  have hl := edgeH_pos hE.facts.1
  obtain ⟨hD, -⟩ := edge_size h.adm h.a_pos h.a_le' hE
  have hsK := one_le_starK
  set a := eframe F V R.β (eA q.1) (eB q.1) with ha
  have al : a.l = edgeH (eA q.1) (eB q.1) := rfl
  have aD : a.D = R.β (eA q.1) := rfl
  have al0 : a.l ≠ 0 := hl.ne'
  have aD0 : a.D ≠ 0 := hD.ne'
  set L := edgeL (eA q.1) (eB q.1)
  have hsub := W.Y.subset_ball h q
  obtain ⟨x, hx⟩ : ∃ x, x = W.Y.S q 0 := ⟨_, rfl⟩
  have hxt : x ∈ tri (W.Y.S q) := hx ▸ subset_convexHull ℝ _ (mem_range_self 0)
  obtain ⟨n1, n2⟩ := star_near h.adm h.δ_nonneg h.a_pos h.a_le' hE (hsub hz)
  obtain ⟨m1, m2⟩ := star_near h.adm h.δ_nonneg h.a_pos h.a_le' hE (hsub hxt)
  rw [← ha] at n1 n2 m1 m2
  rw [← al] at n2 m2
  have hzx : ‖z - x‖ ≤ 2 * starK * a.l := by
    have h1 := mem_closedBall.1 (hsub hz)
    have h2 := mem_closedBall'.1 (hsub hxt)
    have h3 := dist_triangle z (eA q.1) x
    rw [← dist_eq_norm, al]
    linarith
  have hzx' : a.l⁻¹ * ‖z - x‖ ≤ 2 * starK := by
    rw [inv_mul_le_iff₀ (al ▸ hl)]
    linarith
  obtain ⟨e1, e2⟩ := hP.affine h.adm.A_pos h.a_pos h.a_lt h.adm.β_lip hq hz
  rw [← hx] at e1 e2
  obtain ⟨v1, v2⟩ := a.values_of al0 aD0 L g A x z (V x) (F x)
  rw [← e1] at v1 v2
  rw [← e2] at v2
  obtain ⟨d1, d2⟩ := a.sub_values al0 aD0 z (V z) (Z z) (F z) (G z)
  have hli : 0 ≤ a.l⁻¹ := (inv_pos.2 (al ▸ hl)).le
  have b1 : ‖a.l⁻¹ * g (L.symm (z - x))‖ ≤ K * (2 * starK) := by
    rw [norm_mul, Real.norm_of_nonneg hli]
    have h1 := g.le_of_opNorm_le hq.norm_g (L.symm (z - x))
    rw [L.symm.norm_map] at h1
    calc a.l⁻¹ * ‖g (L.symm (z - x))‖ ≤ a.l⁻¹ * (K * ‖z - x‖) := by gcongr
      _ = K * (a.l⁻¹ * ‖z - x‖) := by ring
      _ ≤ _ := by gcongr
  have b2 : ‖a.l⁻¹ • L (A (L.symm (z - x)))‖ ≤ K * (2 * starK) := by
    rw [norm_smul, Real.norm_of_nonneg hli, L.norm_map]
    have h1 := A.le_of_opNorm_le hq.norm_A (L.symm (z - x))
    rw [L.symm.norm_map] at h1
    calc a.l⁻¹ * ‖A (L.symm (z - x))‖ ≤ a.l⁻¹ * (K * ‖z - x‖) := by gcongr
      _ = K * (a.l⁻¹ * ‖z - x‖) := by ring
      _ ≤ _ := by gcongr
  constructor
  · rw [d1, abs_mul, abs_of_pos (mul_pos (al ▸ hl) (aD ▸ hD)), v1, mul_comm, ← al, ← aD]
    refine mul_le_mul_of_nonneg_right ?_ (mul_pos (al ▸ hl) (aD ▸ hD)).le
    rw [Real.norm_eq_abs] at b1
    have h1 := abs_sub (a.S x (F x) + a.l⁻¹ * g (L.symm (z - x))) (a.S z (F z))
    have h2 := abs_add_le (a.S x (F x)) (a.l⁻¹ * g (L.symm (z - x)))
    linarith
  · have ap : a.p = dvec F (eA q.1) := rfl
    have hpos : 0 < a.l * a.D ^ 2 := mul_pos (al ▸ hl) (pow_pos (aD ▸ hD) 2)
    rw [← ap, d2, norm_smul, Real.norm_of_nonneg hpos.le, v2, mul_comm, ← al, ← aD]
    refine mul_le_mul_of_nonneg_right ?_ hpos.le
    have e3 : a.T x (F x) (V x) + a.l⁻¹ • L (A (L.symm (z - x))) - a.T z (F z) (V z) =
        (a.T x (F x) (V x) - a.l⁻¹ • x) + a.l⁻¹ • L (A (L.symm (z - x))) -
          (a.T z (F z) (V z) - a.l⁻¹ • z) - a.l⁻¹ • (z - x) := by
      rw [smul_sub]
      abel
    have b3 : ‖a.l⁻¹ • (z - x)‖ ≤ 2 * starK := by
      rwa [norm_smul, Real.norm_of_nonneg hli]
    rw [e3]
    have h1 := norm_sub_le ((a.T x (F x) (V x) - a.l⁻¹ • x) + a.l⁻¹ • L (A (L.symm (z - x))) -
          (a.T z (F z) (V z) - a.l⁻¹ • z)) (a.l⁻¹ • (z - x))
    have h2 := norm_sub_le ((a.T x (F x) (V x) - a.l⁻¹ • x) + a.l⁻¹ • L (A (L.symm (z - x))))
          (a.T z (F z) (V z) - a.l⁻¹ • z)
    have h3 := norm_add_le (a.T x (F x) (V x) - a.l⁻¹ • x) (a.l⁻¹ • L (A (L.symm (z - x))))
    linarith

/-- The size of the affine triangles in terms of `β` at any of their points. -/
lemma size_S (h : Good δ Cδ a₀ F V R) (Y : Coord R.β R.A a₀) {q : Fc R.β R.A a₀} {z : ℝ²}
    (hz : z ∈ tri (Y.S q)) :
    R.β (eA q.1) ≤ 2 * R.β z ∧ edgeH (eA q.1) (eB q.1) * R.A ≤ a₀ * R.β z := by
  have hE := atEdge q.1
  obtain ⟨hD, -, h1, h2, -⟩ := edge_size h.adm h.a_pos h.a_le' hE
  have hA := h.adm.A_pos
  have hzb := Y.subset_ball h q hz
  have h3 := h.adm.β_lip (eA q.1) z
  have h4 := mem_closedBall'.1 hzb
  rw [dist_eq_norm] at h4
  have h5 : R.A * ‖eA q.1 - z‖ ≤ R.A * (starK * edgeH (eA q.1) (eB q.1)) := by gcongr
  have h6 := (abs_le.1 h3).2
  have h7 : R.β (eA q.1) ≤ 2 * R.β z := by linarith
  refine ⟨h7, ?_⟩
  have h8 : a₀ * R.β (eA q.1) ≤ a₀ * (2 * R.β z) := mul_le_mul_of_nonneg_left h7 h.a_pos.le
  linarith

/-- **The distance to the given pair**, on `ℝ²`, without a gauge. `M` is a bound for the slope of
`F`. -/
theorem IsPair.dist_le (h : Good δ Cδ a₀ F V R) {W : Values F V R.β R.A a₀} {G : ℝ² → ℝ}
    {Z : ℝ² → ℝ²} (hP : IsPair W G Z) {K ε M : ℝ} (hK : 0 ≤ K) (herr : err δ a₀ ≤ 1)
    (hq : ∀ q, ∃ g₀ g A, Parts W q K ε g₀ g A) (hM : ∀ x ∈ R.Ω, ‖dvec F x‖ ≤ M) (z : ℝ²) :
    |G z - F z| ≤ 2 * (2 + 2 * starK * (1 + K)) * (a₀ * R.β z ^ 2 / R.A) ∧
    ‖Z z - V z‖ ≤ 4 * (2 + 2 * starK * (1 + K)) * (a₀ * R.β z ^ 2 / R.A * (M + R.β z)) := by
  have hA := h.adm.A_pos
  have ha := h.a_pos
  by_cases hz : 0 < R.β z
  · obtain ⟨q, hzq⟩ : ∃ q, z ∈ tri (W.Y.S q) := by
      have h1 : z ∈ ⋃ q, tri (W.Y.S q) := by
        rw [W.Y.iUnion_S hA ha h.a_lt h.adm.β_lip]
        exact hz
      exact mem_iUnion.1 h1
    obtain ⟨g₀, g, A, hq⟩ := hq q
    obtain ⟨b1, b2⟩ := hP.bounds h hK herr hq hzq
    obtain ⟨s1, s2⟩ := size_S h W.Y hzq
    have hE := atEdge q.1
    have hl := edgeH_pos hE.facts.1
    obtain ⟨hD, hΩ, -⟩ := edge_size h.adm ha h.a_le' hE
    have hM := hM _ hΩ
    have hsK := one_le_starK
    set C := 2 + 2 * starK * (1 + K) with hC
    have hC0 : 0 ≤ C := by positivity
    set l := edgeH (eA q.1) (eB q.1)
    set D := R.β (eA q.1)
    set b := R.β z
    have s2' : l ≤ a₀ * b / R.A := by rwa [le_div_iff₀ hA]
    have hM0 : 0 ≤ M := (norm_nonneg _).trans hM
    have c1 : l * D ≤ 2 * (a₀ * b ^ 2 / R.A) := by
      calc l * D ≤ a₀ * b / R.A * (2 * b) := by gcongr
        _ = _ := by ring
    have c2 : l * D ^ 2 ≤ 4 * (a₀ * b ^ 2 / R.A * b) := by
      calc l * D ^ 2 ≤ a₀ * b / R.A * (2 * b) ^ 2 := by gcongr
        _ = _ := by ring
    have d1 : |G z - F z| ≤ 2 * C * (a₀ * b ^ 2 / R.A) := by
      calc _ ≤ C * (l * D) := b1
        _ ≤ C * (2 * (a₀ * b ^ 2 / R.A)) := by gcongr
        _ = _ := by ring
    refine ⟨d1, ?_⟩
    have d2 : ‖(2 * (G z - F z)) • dvec F (eA q.1)‖ ≤ 4 * C * (a₀ * b ^ 2 / R.A * M) := by
      rw [norm_smul, Real.norm_eq_abs, abs_mul, abs_two]
      calc 2 * |G z - F z| * ‖dvec F (eA q.1)‖ ≤ 2 * (2 * C * (a₀ * b ^ 2 / R.A)) * M := by gcongr
        _ = _ := by ring
    have d3 : C * (l * D ^ 2) ≤ 4 * C * (a₀ * b ^ 2 / R.A * b) := by
      calc _ ≤ C * (4 * (a₀ * b ^ 2 / R.A * b)) := by gcongr
        _ = _ := by ring
    have d4 := norm_add_le (Z z - V z - (2 * (G z - F z)) • dvec F (eA q.1))
      ((2 * (G z - F z)) • dvec F (eA q.1))
    rw [sub_add_cancel] at d4
    linarith
  · have hz0 : R.β z = 0 := by
      by_cases hzΩ : z ∈ R.Ω
      · exact absurd (h.adm.β_pos z hzΩ) hz
      · exact h.adm.β_zero z hzΩ
    obtain ⟨e1, e2⟩ := hP.off z hz
    rw [e1, e2, sub_self, sub_self, hz0]
    simp

/-- **The boundary values are attained**: the pair is continuous on `ℝ²`. -/
theorem IsPair.continuous (h : Good δ Cδ a₀ F V R) {W : Values F V R.β R.A a₀} {G : ℝ² → ℝ}
    {Z : ℝ² → ℝ²} (hP : IsPair W G Z) {K ε M : ℝ} (hK : 0 ≤ K) (herr : err δ a₀ ≤ 1)
    (hq : ∀ q, ∃ g₀ g A, Parts W q K ε g₀ g A) (hM : ∀ x ∈ R.Ω, ‖dvec F x‖ ≤ M) (hF : Continuous F)
    (hV : Continuous V) : Continuous G ∧ Continuous Z := by
  have hcβ : Continuous R.β := by
    refine (LipschitzWith.of_dist_le_mul (K := R.A.toNNReal) fun x y ↦ ?_).continuous
    rw [Real.dist_eq, dist_eq_norm, Real.coe_toNNReal _ h.adm.A_pos.le]
    exact h.adm.β_lip x y
  have hd := hP.dist_le h hK herr hq hM
  have hop : IsOpen {z | 0 < R.β z} := isOpen_lt continuous_const hcβ
  have key : ∀ {E : Type} [NormedAddCommGroup E] (f f₀ : ℝ² → E) (r : ℝ² → ℝ),
      Continuous f₀ → Continuous r → (∀ z, ¬ 0 < R.β z → r z = 0) → (∀ z, ‖f z - f₀ z‖ ≤ r z) →
      ContinuousOn f {z | 0 < R.β z} → Continuous f := by
    intro E _ f f₀ r h1 h2 h3 h4 h5
    refine continuous_iff_continuousAt.2 fun z ↦ ?_
    by_cases hz : 0 < R.β z
    · exact h5.continuousAt (hop.mem_nhds hz)
    · have h6 : Tendsto (fun y ↦ f y - f₀ y) (𝓝 z) (𝓝 0) := by
        refine squeeze_zero_norm h4 ?_
        have := h2.tendsto z
        rwa [h3 z hz] at this
      have h7 := h6.add (h1.tendsto z)
      simp only [sub_add_cancel, zero_add] at h7
      have h8 : f z = f₀ z := by
        have := h4 z
        rw [h3 z hz] at this
        exact sub_eq_zero.1 (norm_le_zero_iff.1 this)
      rw [ContinuousAt, h8]
      exact h7
  have hz0 : ∀ z, ¬ 0 < R.β z → R.β z = 0 := fun z hz ↦ by
    by_cases hzΩ : z ∈ R.Ω
    · exact absurd (h.adm.β_pos z hzΩ) hz
    · exact h.adm.β_zero z hzΩ
  exact ⟨key G F _ hF (by fun_prop)
    (fun z hz ↦ by rw [hz0 z hz]; simp) (fun z ↦ (hd z).1) hP.cont_G,
    key Z V _ hV (by fun_prop) (fun z hz ↦ by rw [hz0 z hz]; simp) (fun z ↦ (hd z).2) hP.cont_Z⟩

end

end Dyadic

end Confinement
