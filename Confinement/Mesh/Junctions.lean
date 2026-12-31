/-
Copyright (c) 2026 Sergio Conti, Francesco Maggi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sergio Conti, Francesco Maggi
-/
import Confinement.Mesh.AxisEq
import Confinement.Mesh.DartMesh

/-!
# The positions of the junctions

[CM], Section 4.5. The junctions, the cuts and the rotations at the sites can be chosen such that
each junction is on the axes of the three strips which meet there. The displacements are bounded by
`δ + a₀`, in units of the edges.
-/

open Set Metric
open scoped RealInnerProductSpace

namespace Confinement

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)

open GFrame (J inner_two)

namespace Dyadic

/-- What we need about the scalar `G` of the piecewise affine pair: `g q` is its gradient in the
affine triangle `q`. -/
structure ScalarOK (B a₀ : ℝ) (F : ℝ² → ℝ) (R : Region) (Y : Coord R.β R.A a₀) (G : ℝ² → ℝ)
    (g : Fc R.β R.A a₀ → ℝ²) : Prop where
  one_le : 1 ≤ B
  aff : ∀ q, ∀ z ∈ tri (Y.S q), G z = F (Y.S q 0) + ⟪g q, z - Y.S q 0⟫
  near : ∀ q, ∀ z ∈ tri (Y.S q), |G z - F z| ≤ B * (edgeH (eA q.1) (eB q.1) * R.β (eA q.1))
  grad : ∀ q, ‖g q - dvec F (eA q.1)‖ ≤ B * R.β (eA q.1)
  size : ∀ q, ∀ z ∈ tri (Y.S q), a₀ * R.β z ≤ B * edgeH (eA q.1) (eB q.1) * R.A

/-- The distance from the site to the points of the affine triangle, in units of the length in the
estimates. -/
noncomputable def cT (K : ℝ) : ℝ := 4 * (K + starK)

/-- The constant in the estimates for the data at the sites. -/
noncomputable def cE (K B : ℝ) : ℝ := 20000 * cT K * (1 + cT K * B)

lemma cT_ge {K : ℝ} (hK : 1 ≤ K) : 1 ≤ cT K := by
  have := one_le_starK
  rw [cT]
  linarith

lemma cE_ge {K B : ℝ} (hK : 1 ≤ K) (hB : 1 ≤ B) :
    20000 * cT K ≤ cE K B ∧ 20000 * cT K * (cT K * B) ≤ cE K B := by
  have h1 := cT_ge hK
  have h2 : 0 ≤ 20000 * cT K * (cT K * B) := by positivity
  have h3 : 0 ≤ 20000 * cT K := by positivity
  rw [cE, mul_add, mul_one]
  constructor <;> linarith

namespace Dart

section

variable {δ Cδ a₀ κ K B : ℝ} {F : ℝ² → ℝ} {V : ℝ² → ℝ²} {R : Region} {N : ℕ} {x : Key × ℕ → ℝ}
  {Y : Coord R.β R.A a₀} {G : ℝ² → ℝ} {g : Fc R.β R.A a₀ → ℝ²}

/-- The data at the first site. -/
noncomputable def jet (K : ℝ) (F : ℝ² → ℝ) (V : ℝ² → ℝ²) (h : Dart N x Y) : SiteJet :=
  sjet F V R (cT K * a₀) h.s₁

/-- The data at the second site. -/
noncomputable def jet' (K : ℝ) (F : ℝ² → ℝ) (V : ℝ² → ℝ²) (h : Dart N x Y) : SiteJet :=
  sjet F V R (cT K * a₀) h.s₂

/-- The vector of the edge. -/
def vec (h : Dart N x Y) : ℝ² := h.s₂ - h.s₁

/-- The vector from the midpoint of the edge to the circumcenter. -/
noncomputable def ht (h : Dart N x Y) : ℝ² := h.z - h.s₁ - (1 / 2 : ℝ) • h.vec

lemma ht_inner (h : Dart N x Y) : ⟪h.vec, h.ht⟫ = 0 := by
  have h1 := h.tr.v.gap_eq.1
  rw [gap_inner] at h1
  change ⟪h.vec, h.vec⟫ - 2 * ⟪h.z - h.s₁, h.vec⟫ = 0 at h1
  rw [ht, inner_sub_right, real_inner_smul_right, real_inner_comm]
  linarith

lemma ht_J (h : Dart N x Y) : ⟪J h.vec, h.ht⟫ = h.hgt := by
  rw [ht, inner_sub_right, real_inner_smul_right, inner_J_self, mul_zero, sub_zero]
  rfl

lemma ht_le (M : MeshOK κ K N x Y) (h : Dart N x Y) : ‖h.ht‖ ≤ 2 * (K * h.len) := by
  have h1 := h.radius_le M
  have h2 := h.edge_le M
  have h3 := norm_sub_le (h.z - h.s₁) ((1 / 2 : ℝ) • h.vec)
  rw [norm_smul, Real.norm_of_nonneg (by norm_num)] at h3
  change ‖h.vec‖ ≤ _ at h2
  rw [ht]
  have := norm_nonneg h.vec
  linarith

variable (hG : Good δ Cδ a₀ F V R) (M : MeshOK κ K N x Y) (S : ScalarOK B a₀ F R Y G g)

include hG M S

/-- **The estimates for the data at the two sites of an edge.** -/
theorem data (hsmall : cE K B * (δ + a₀) ≤ 1) (h : Dart N x Y) :
    0 < R.β h.s₁ ∧ |(R.β h.s₂ / R.β h.s₁) ^ 2 - 1| ≤ cE K B * (δ + a₀) ∧
      ‖SiteJet.dU (h.jet K F V) (h.jet' K F V) - R.β h.s₁ ^ 2 • h.vec‖ ≤
        cE K B * (δ + a₀) * R.β h.s₁ ^ 2 * (K * h.len) ∧
      |SiteJet.dW (h.jet K F V) (h.jet' K F V)| ≤ cE K B * (δ + a₀) * R.β h.s₁ ^ 2 ∧
      |SiteJet.dE (h.jet K F V) (h.jet' K F V)| ≤ cE K B * (δ + a₀) * R.β h.s₁ * (K * h.len) ∧
      ‖(h.jet' K F V).p - (h.jet K F V).p‖ ≤ cE K B * (δ + a₀) * R.β h.s₁ ∧
      |G h.s₁ - (h.jet K F V).f| ≤ 3 * B * R.β h.s₁ * (K * h.len) ∧
      ‖g h.q - (h.jet K F V).p‖ ≤ 3 * B * R.β h.s₁ := by
  have hA := hG.adm.A_pos
  have ha := hG.a_pos
  have hδ := hG.δ_nonneg
  have hK := M.one_le
  have hB := S.one_le
  have hsK := one_le_starK
  have hl := h.len_pos
  have hm := mem_T₁ h M
  obtain ⟨c1, c2⟩ := cE_ge hK hB
  have cT1 := cT_ge hK
  obtain ⟨t, ht⟩ : ∃ t, t = cT K * a₀ := ⟨_, rfl⟩
  have ht0 : 0 < t := by
    rw [ht]
    positivity
  have ht1 : 20000 * t ≤ cE K B * (δ + a₀) := by
    have h1 : cE K B * a₀ ≤ cE K B * (δ + a₀) := by
      have : 0 < cE K B := by linarith
      gcongr
      linarith
    have h2 : 20000 * cT K * a₀ ≤ cE K B * a₀ := by gcongr
    rw [ht]
    linarith
  have ht8 : t ≤ 1 / 8 := by linarith
  -- the sizes
  obtain ⟨s1, s2⟩ := size_S hG Y hm
  have hD : 0 < R.β h.s₁ := by
    have : 0 < edgeH (eA h.q.1) (eB h.q.1) * R.A := mul_pos hl hA
    exact (mul_pos_iff_of_pos_left ha).1 (this.trans_le s2)
  have hx : h.s₁ ∈ R.Ω := by
    by_contra h0
    exact hD.ne' (hG.adm.β_zero _ h0)
  have s3 : h.len ≤ a₀ * (R.β h.s₁ / R.A) := by
    rw [← mul_div_assoc, le_div_iff₀ hA]
    exact s2
  have hxy : ‖h.s₂ - h.s₁‖ ≤ t / 4 * (R.β h.s₁ / R.A) := by
    refine (h.edge_le M).trans ?_
    have h1 : K * h.len ≤ K * (a₀ * (R.β h.s₁ / R.A)) := by gcongr
    have h2 : K * (a₀ * (R.β h.s₁ / R.A)) ≤ (K + starK) * (a₀ * (R.β h.s₁ / R.A)) := by
      gcongr
      linarith
    refine h1.trans (h2.trans (le_of_eq ?_))
    rw [ht, cT]
    ring
  obtain ⟨o1, o2, o3, o4, o5, o6⟩ := hG.adm.offset hδ hx ht0 ht8 hxy
  rw [ht] at o3 o4 o5 o6
  have s4 : cT K * a₀ * (R.β h.s₁ / R.A) ≤ cT K * B * (K * h.len) := by
    have h1 := S.size h.q _ hm
    have h2 : a₀ * (R.β h.s₁ / R.A) ≤ B * h.len := by
      rw [← mul_div_assoc, div_le_iff₀ hA]
      exact h1
    calc _ = cT K * (a₀ * (R.β h.s₁ / R.A)) := by ring
      _ ≤ cT K * (B * h.len) := by gcongr
      _ ≤ cT K * (B * (K * h.len)) := by
        have : h.len ≤ K * h.len := le_mul_of_one_le_left hl.le hK
        gcongr
      _ = _ := by ring
  have s5 : δ + cT K * a₀ ≤ cT K * (δ + a₀) := by
    have : δ ≤ cT K * δ := le_mul_of_one_le_left hδ cT1
    linarith
  have hL : 0 < K * h.len := by positivity
  have hs : 0 < δ + a₀ := by linarith
  have s6 : cT K * a₀ ≤ cT K * (δ + a₀) := by
    gcongr
    linarith
  refine ⟨hD, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · have e : (R.β h.s₂ / R.β h.s₁) ^ 2 - 1 =
        (R.β h.s₂ - R.β h.s₁) / R.β h.s₁ * ((R.β h.s₂ - R.β h.s₁) / R.β h.s₁ + 2) := by
      field_simp
      ring
    have h1 : |(R.β h.s₂ - R.β h.s₁) / R.β h.s₁| ≤ t / 4 := by
      rw [abs_div, abs_of_pos hD, div_le_iff₀ hD]
      exact o2
    have h2 : |(R.β h.s₂ - R.β h.s₁) / R.β h.s₁ + 2| ≤ 3 := by
      have := abs_le.1 h1
      rw [abs_le]
      constructor <;> linarith
    rw [e, abs_mul]
    calc _ ≤ t / 4 * 3 := mul_le_mul h1 h2 (abs_nonneg _) (by positivity)
      _ ≤ _ := by linarith
  · refine o5.trans ?_
    calc _ ≤ 1000 * (cT K * (δ + a₀)) * R.β h.s₁ ^ 2 * (cT K * B * (K * h.len)) := by gcongr
      _ ≤ 20000 * (cT K * (δ + a₀)) * R.β h.s₁ ^ 2 * (cT K * B * (K * h.len)) := by
        gcongr
        norm_num
      _ = 20000 * cT K * (cT K * B) * ((δ + a₀) * R.β h.s₁ ^ 2 * (K * h.len)) := by ring
      _ ≤ cE K B * ((δ + a₀) * R.β h.s₁ ^ 2 * (K * h.len)) := by gcongr
      _ = _ := by ring
  · refine o6.trans ?_
    calc _ ≤ 20000 * (cT K * (δ + a₀)) * R.β h.s₁ ^ 2 := by gcongr
      _ = 20000 * cT K * ((δ + a₀) * R.β h.s₁ ^ 2) := by ring
      _ ≤ cE K B * ((δ + a₀) * R.β h.s₁ ^ 2) := by gcongr
      _ = _ := by ring
  · refine o4.trans ?_
    calc _ ≤ 4 * (cT K * (δ + a₀)) * R.β h.s₁ * (cT K * B * (K * h.len)) := by gcongr
      _ ≤ 20000 * (cT K * (δ + a₀)) * R.β h.s₁ * (cT K * B * (K * h.len)) := by
        gcongr
        norm_num
      _ = 20000 * cT K * (cT K * B) * ((δ + a₀) * R.β h.s₁ * (K * h.len)) := by ring
      _ ≤ cE K B * ((δ + a₀) * R.β h.s₁ * (K * h.len)) := by gcongr
      _ = _ := by ring
  · refine o3.trans ?_
    calc _ ≤ 4 * (cT K * (δ + a₀)) * R.β h.s₁ := by gcongr
      _ ≤ 20000 * (cT K * (δ + a₀)) * R.β h.s₁ := by
        gcongr
        norm_num
      _ = 20000 * cT K * ((δ + a₀) * R.β h.s₁) := by ring
      _ ≤ cE K B * ((δ + a₀) * R.β h.s₁) := by gcongr
      _ = _ := by ring
  · refine (S.near h.q _ hm).trans ?_
    change B * (h.len * R.β (eA h.q.1)) ≤ _
    calc _ ≤ B * (h.len * (2 * R.β h.s₁)) := by gcongr
      _ = 2 * B * R.β h.s₁ * h.len := by ring
      _ ≤ 3 * B * R.β h.s₁ * (K * h.len) := by
        have : h.len ≤ K * h.len := le_mul_of_one_le_left hl.le hK
        gcongr
        norm_num
  · -- the larger endpoint of the edge is close to the site
    have k1 := Y.subset_ball hG h.q hm
    have k2 : eA h.q.1 ∈ closedBall h.s₁ (t * (R.β h.s₁ / R.A)) := by
      rw [mem_closedBall]
      refine (mem_closedBall'.1 k1).trans ?_
      calc starK * h.len ≤ starK * (a₀ * (R.β h.s₁ / R.A)) := by gcongr
        _ ≤ cT K * (a₀ * (R.β h.s₁ / R.A)) := by
          gcongr
          rw [cT]
          linarith
        _ = _ := by rw [ht]; ring
    have k3 := (norm_grad_sub F h.s₁ (eA h.q.1)).trans (hG.adm.fderiv_near hx (by linarith) k2)
    have k4 := norm_add_le (g h.q - Confinement.dvec F (eA h.q.1))
        (Confinement.dvec F (eA h.q.1) - Confinement.dvec F h.s₁)
    rw [sub_add_sub_cancel] at k4
    have k5 := S.grad h.q
    have k6 : B * R.β (eA h.q.1) ≤ B * (2 * R.β h.s₁) := by gcongr
    have k7 : 4 * t * R.β h.s₁ ≤ B * R.β h.s₁ := by
      gcongr
      linarith
    change ‖g h.q - Confinement.dvec F h.s₁‖ ≤ _
    linarith

omit hG M S in
/-- The error in the equation of the dart, for the parameter `r = √(1 - τ)`. -/
noncomputable def err (K : ℝ) (F : ℝ² → ℝ) (V : ℝ² → ℝ²) (G : ℝ² → ℝ)
    (g : Fc R.β R.A a₀ → ℝ²) (r : ℝ) (h : Dart N x Y) : ℝ² → ℝ → ℝ → ℝ → ℝ := axE h.vec h.ht
    ((R.β h.s₁ ^ 2)⁻¹ • SiteJet.A₀ r (R.β h.s₁) (h.jet K F V) (h.jet' K F V) (G h.s₁) (g h.q))
    ((R.β h.s₁ ^ 2)⁻¹ • SiteJet.A₁ r (h.jet K F V) (h.jet' K F V) (g h.q))
    ((R.β h.s₂ / R.β h.s₁) ^ 2)

omit hG M S in
/-- The point on the line of the edge with the parameter `m`. For `m = 0` this is the midpoint. -/
noncomputable def cutPt (h : Dart N x Y) (m : ℝ) : ℝ² := h.s₁ + (1 / 2 + m) • h.vec

omit hG M S in
/-- The direction of the strip of the dart, [CM], (4.5), with the cut `m` and the rotations `s`, `t`
of the two sites. The axis is the line through the cut which is orthogonal to this vector. -/
noncomputable def ax (K : ℝ) (F : ℝ² → ℝ) (V : ℝ² → ℝ²) (G : ℝ² → ℝ)
    (g : Fc R.β R.A a₀ → ℝ²) (r : ℝ) (h : Dart N x Y) (m s t : ℝ) : ℝ² :=
  SiteJet.axis r ((h.jet K F V).rot (R.β h.s₁ ^ 2 * s)) ((h.jet' K F V).rot (R.β h.s₂ ^ 2 * t))
    (h.cutPt m) (G h.s₁ + (1 / 2 + m) * ⟪g h.q, h.vec⟫) 0 (g h.q)

omit hG S in
/-- The two darts of an edge have the same cut. -/
lemma cutPt_op (h : Dart N x Y) (m : ℝ) : (h.op M).cutPt (-m) = h.cutPt m := by
  rw [cutPt, cutPt, vec, vec, (h.op_spec M).1, (h.op_spec M).2.1]
  module

omit hG in
/-- The value of `G` at the cut, which is the same on both sides of a crease. -/
lemma G_cutPt (h : Dart N x Y) {m : ℝ} (hm : |m| ≤ 1 / 2) :
    G (h.cutPt m) = G h.s₁ + (1 / 2 + m) * ⟪g h.q, h.vec⟫ := by
  have h1 := mem_T₁ h M
  have h2 := sites_subset (M.sited h.q) h.tr.v.c₂.1
  have h3 := abs_le.1 hm
  have h4 : h.cutPt m ∈ tri (Y.S h.q) := by
    have e : h.cutPt m = (1 / 2 - m) • h.s₁ + (1 / 2 + m) • h.s₂ := by
      rw [cutPt, vec]
      module
    rw [e]
    exact (convex_convexHull ℝ _) h1 h2 (by linarith) (by linarith) (by ring)
  rw [S.aff _ _ h4, S.aff _ _ h1, cutPt, add_sub_right_comm, inner_add_right, real_inner_smul_right]
  ring

omit hG M S in
/-- **The axis equation** is the linear equation plus the error. -/
lemma axis_iff {r : ℝ} (hr : 0 ≤ r) (h : Dart N x Y) (hD : 0 < R.β h.s₁) (P : ℝ²) (m s t : ℝ) :
    ⟪h.ax K F V G g r m s t, h.z + P - h.cutPt m⟫ = (1 - r ^ 2) * R.β h.s₁ ^ 2 *
      (⟪h.vec, P⟫ - m * ‖h.vec‖ ^ 2 - (s + t) / 2 * h.hgt + h.err K F V G g r P m s t) := by
  have e : h.z + P - h.cutPt m = h.ht + P - m • h.vec := by
    rw [cutPt, ht]
    module
  have k := SiteJet.axis_form r (by positivity : 1 + r ≠ 0) (D := R.β h.s₁) (D' := R.β h.s₂) hD.ne'
      (h.jet K F V) (h.jet' K F V) (G h.s₁) m s t 0 (g h.q)
  change h.ax K F V G g r m s t = _ at k
  rw [e, k, real_inner_smul_left, ← ht_J, err, axE]
  change (1 - r ^ 2) * R.β h.s₁ ^ 2 * ⟪dirn h.vec _ _ _ m s t, _⟫ = _
  ring

end

end Dart

end Dyadic

end Confinement
