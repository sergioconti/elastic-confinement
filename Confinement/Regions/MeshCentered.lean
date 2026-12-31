/-
Copyright (c) 2026 Sergio Conti, Francesco Maggi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sergio Conti, Francesco Maggi
-/
import Confinement.Regions.CenteredGiven
import Confinement.Regions.NewSum

/-!
# The new pairs in the centered gauge

[CM], Section 3.2, proof of (3.4). The pairs of the sites, of the strips and tents, and of the
junctions are affine changes of gauge of pairs with bounded gradients in the units of an edge or of
a junction. The affine pairs are combinations of the affine pair `(G, Z)` in a triangle and of the
data at a site. Both are close to the gauge of the site `s₁` of the dart, for `(G, Z)` by (4.2),
which is the condition `VectorOK`. So all these pairs are bounded in this gauge, with a constant
`C β(s₁)`, and `C` does not depend on `ρ`.
-/

open Set Metric Filter Topology
open scoped RealInnerProductSpace NNReal

namespace Confinement

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)

open GFrame (J inner_two)

namespace Dyadic

/-- **The estimate (4.2) for the vector.** -/
def VectorOK (B a₀ : ℝ) (F : ℝ² → ℝ) (V : ℝ² → ℝ²) (R : Region)
    (Y : Coord R.β R.A a₀) (G : ℝ² → ℝ) (Z : ℝ² → ℝ²) : Prop :=
  ∀ q : Fc R.β R.A a₀, ∀ z ∈ tri (Y.S q), ‖Z z - V z - (2 * (G z - F z)) • dvec F (eA q.1)‖ ≤
    B * (edgeH (eA q.1) (eB q.1) * R.β (eA q.1) ^ 2)

namespace Dart

variable {δ Cδ a₀ κ K B : ℝ} {F : ℝ² → ℝ} {V : ℝ² → ℝ²} {R : Region} {N : ℕ} {x : Key × ℕ → ℝ}
  {Y : Coord R.β R.A a₀} {G : ℝ² → ℝ} {Z : ℝ² → ℝ²} {g : Fc R.β R.A a₀ → ℝ²}
  {A : Fc R.β R.A a₀ → ℝ² →L[ℝ] ℝ²}

/-- The sum of the errors. -/
lemma num_tri {K B D f l q v u a b y X Z : ℝ} (hB : 1 ≤ B) (hK : 1 ≤ K) (hq : 0 ≤ q)
    (hv : 0 ≤ v) (l1 : f ≤ q * v) (l2 : l ≤ q * v) (h0 : u ≤ 2 * K * l * D ^ 2)
    (h1 : a ≤ 4 * B * f * D ^ 2) (h2 : b ≤ 4 * B * f * D ^ 2) (h3 : y ≤ X + a)
    (h4 : X ≤ u + b) (h5 : Z ≤ 2 * (4 * B * f * D) * (9 * B * D)) :
    y + Z ≤ (2 * K + 80 * B ^ 2) * q * D ^ 2 * v := by
  have k1 : 2 * K * l * D ^ 2 ≤ 2 * K * (q * v) * D ^ 2 := by gcongr
  have k2 : 80 * B ^ 2 * f * D ^ 2 ≤ 80 * B ^ 2 * (q * v) * D ^ 2 := by gcongr
  have k3 : 8 * B * (q * v) * D ^ 2 ≤ 8 * B ^ 2 * (q * v) * D ^ 2 := by
    gcongr
    nlinarith
  have k4 : 8 * B * f * D ^ 2 ≤ 8 * B * (q * v) * D ^ 2 := by gcongr
  have k5 : 72 * B ^ 2 * f * D ^ 2 ≤ 72 * B ^ 2 * (q * v) * D ^ 2 := by gcongr
  linarith

/-- The constant for the affine pair. -/
noncomputable def cV (κ K B : ℝ) : ℝ := (2 * K + 80 * B ^ 2) * (K / κ) + 49 * B ^ 2

section

variable (hG : Good δ Cδ a₀ F V R) (M : MeshOK κ K N x Y) (S : ScalarOK B a₀ F R Y G g)

include M S in
lemma cV_ge : 7 * B ≤ cV κ K B ∧ 1 ≤ cV κ K B := by
  have hB := S.one_le
  have hK := M.one_le
  have hκ := M.κ_pos
  have h1 : 0 ≤ (2 * K + 80 * B ^ 2) * (K / κ) := by positivity
  rw [cV]
  constructor <;> nlinarith

include hG M in
/-- Points of a triangle are close to each other, and `β` is comparable there. -/
lemma tri_near (ha : 4 * K * a₀ ≤ 1) {q : Fc R.β R.A a₀} {y z : ℝ²} (hy : y ∈ tri (Y.S q))
    (hz : z ∈ tri (Y.S q)) : 0 < R.β y ∧ ‖z - y‖ ≤ K * a₀ * (R.β y / R.A) ∧ R.β z ≤ 2 * R.β y := by
  have hA := hG.adm.A_pos
  have ha0 := hG.a_pos
  have hK := M.one_le
  obtain ⟨-, s2⟩ := size_S hG Y hy
  have hl : 0 < edgeH (eA q.1) (eB q.1) := edgeH_e_pos q.1
  have h0 : 0 < R.β y := (mul_pos_iff_of_pos_left ha0).1 ((mul_pos hl hA).trans_le s2)
  have h1 : ‖z - y‖ ≤ K * a₀ * (R.β y / R.A) := by
    have := M.diam q _ hz _ hy
    rw [dist_eq_norm] at this
    refine this.trans ?_
    rw [mul_assoc, ← mul_div_assoc]
    gcongr
    rwa [le_div_iff₀ hA]
  refine ⟨h0, h1, ?_⟩
  have h2 := (le_abs_self _).trans (hG.adm.β_lip z y)
  have h3 : R.A * ‖z - y‖ ≤ K * a₀ * R.β y := by
    calc _ ≤ R.A * (K * a₀ * (R.β y / R.A)) := by gcongr
      _ = _ := by field_simp
  nlinarith

include hG M S

/-- **The affine pair is close to the gauge of a site.** The dart `f` is `e` or `e.op`. -/
theorem rel_tri (hZ : ∀ q, ∀ z ∈ tri (Y.S q), Z z = V (Y.S q 0) + A q (z - Y.S q 0))
    (hA : ∀ q d, ⟪A q d, d⟫ = ⟪g q, d⟫ ^ 2) (Ve : VectorOK B a₀ F V R Y G Z)
    (hsmall : cE K B * (δ + a₀) ≤ 1) (e : Dart N x Y) {f : Dart N x Y} (hf : f = e ∨ f = e.op M) :
    RelG (e.jet K F V).p (e.jet K F V).w (cV κ K B * R.β e.s₁) (g f.q) (f.rot g A) := by
  have hB := S.one_le
  have hK := M.one_le
  have hκ := M.κ_pos
  obtain ⟨hD, d1, d2, -, -, d3, -, d4⟩ := data hG M S hsmall e
  obtain ⟨D, hDe⟩ : ∃ D, D = R.β e.s₁ := ⟨_, rfl⟩
  obtain ⟨p, hp⟩ : ∃ p, p = (e.jet K F V).p := ⟨_, rfl⟩
  obtain ⟨w, hw⟩ : ∃ w, w = (e.jet K F V).w := ⟨_, rfl⟩
  have hl := f.len_pos
  have hle := e.len_pos
  obtain ⟨o1, o2, -⟩ := e.op_spec M
  -- the two sites are in the triangle
  have m1 : e.s₁ ∈ tri (Y.S f.q) ∧ e.s₂ ∈ tri (Y.S f.q) := by
    rcases hf with rfl | rfl
    · exact ⟨mem_T₁ f M, sites_subset (M.sited _) f.tr.v.c₂.1⟩
    · rw [← o1, ← o2]
      exact ⟨sites_subset (M.sited _) (e.op M).tr.v.c₂.1, mem_T₁ _ M⟩
  have hv0 : ‖f.s₂ - f.s₁‖ = ‖e.vec‖ := by
    rcases hf with rfl | rfl
    · rfl
    · rw [o1, o2, vec, norm_sub_rev]
  have v1 : κ * f.len ≤ K * ‖e.vec‖ := by rw [← hv0]; exact f.edge_ge M
  have v2 : κ * e.len ≤ K * ‖e.vec‖ := e.edge_ge M
  have l1 : f.len ≤ K / κ * ‖e.vec‖ := by rw [div_mul_eq_mul_div, le_div_iff₀ hκ]; linarith
  have l2 : e.len ≤ K / κ * ‖e.vec‖ := by rw [div_mul_eq_mul_div, le_div_iff₀ hκ]; linarith
  have v0 : 0 < ‖e.vec‖ := by
    have : 0 < K * ‖e.vec‖ := (mul_pos hκ hle).trans_le v2
    exact (mul_pos_iff_of_pos_left (by linarith)).1 this
  -- the slope
  obtain ⟨s1, -⟩ := size_S hG Y m1.1
  have b1 : ‖g f.q - p‖ ≤ 7 * B * D := by
    rcases hf with rfl | rfl
    · rw [hp, hDe]
      refine d4.trans ?_
      gcongr
      norm_num
    · obtain ⟨-, -, -, -, -, -, -, c4⟩ := data hG M S hsmall (e.op M)
      have c5 : ((e.op M).jet K F V).p = (e.jet' K F V).p := by rw [jet, jet', o1]
      rw [c5, o1] at c4
      have hβ : R.β e.s₂ ≤ 2 * D := by
        have h1 := (abs_le.1 (d1.trans hsmall)).2
        have h2 : (R.β e.s₂ / R.β e.s₁) ^ 2 ≤ 2 ^ 2 := by linarith
        have h3 := abs_le_of_sq_le_sq h2 zero_le_two
        have h4 := (le_abs_self _).trans h3
        rwa [div_le_iff₀ hD, ← hDe] at h4
      have h5 : ‖(e.jet' K F V).p - (e.jet K F V).p‖ ≤ 1 * D := d3.trans (by rw [hDe]; gcongr)
      have h6 := norm_add_le (g (e.op M).q - (e.jet' K F V).p) ((e.jet' K F V).p - (e.jet K F V).p)
      rw [sub_add_sub_cancel, ← hp] at h6
      have hD0 : 0 < D := hDe ▸ hD
      have h7 : 3 * B * R.β e.s₂ ≤ 3 * B * (2 * D) := by gcongr
      rw [← hp] at h5
      nlinarith
  have hD0 : 0 < D := hDe ▸ hD
  have s2 : R.β (eA f.q.1) ≤ 2 * D := by rw [hDe]; exact s1
  have s0 : 0 ≤ R.β (eA f.q.1) :=
    nonneg_of_mul_nonneg_right ((norm_nonneg _).trans (S.grad f.q)) (by linarith)
  have b2 : ‖dvec F (eA f.q.1) - p‖ ≤ 9 * B * D := by
    have h1 := S.grad f.q
    have h2 := norm_sub_le (g f.q - p) (g f.q - dvec F (eA f.q.1))
    rw [sub_sub_sub_cancel_left] at h2
    have h3 : B * R.β (eA f.q.1) ≤ B * (2 * D) := by gcongr
    linarith
  -- the increments
  obtain ⟨a, ha⟩ :
      ∃ a : ℝ² → ℝ², a = fun z ↦ Z z - V z - (2 * (G z - F z)) • dvec F (eA f.q.1) := ⟨_, rfl⟩
  have b3 : ∀ z ∈ tri (Y.S f.q), ‖a z‖ ≤ 4 * B * f.len * D ^ 2 ∧ |G z - F z| ≤ 2 * B * f.len * D :=
    fun z hz ↦ by
    constructor
    · rw [ha]
      refine (Ve f.q z hz).trans ?_
      change B * (f.len * _) ≤ _
      calc _ ≤ B * (f.len * (2 * D) ^ 2) := by gcongr
        _ = _ := by ring
    · refine (S.near f.q z hz).trans ?_
      change B * (f.len * _) ≤ _
      calc _ ≤ B * (f.len * (2 * D)) := by gcongr
        _ = _ := by ring
  have i1 : ⟪g f.q, e.vec⟫ = G e.s₂ - G e.s₁ := by
    rw [S.aff f.q _ m1.1, S.aff f.q _ m1.2, vec,
      show e.s₂ - e.s₁ = (e.s₂ - Y.S f.q 0) - (e.s₁ - Y.S f.q 0) by abel, inner_sub_right]
    ring
  have i2 : A f.q e.vec = Z e.s₂ - Z e.s₁ := by
    rw [hZ f.q _ m1.1, hZ f.q _ m1.2, vec,
      show e.s₂ - e.s₁ = (e.s₂ - Y.S f.q 0) - (e.s₁ - Y.S f.q 0) by abel, map_sub]
    abel
  obtain ⟨U, hU⟩ : ∃ U, U = SiteJet.dU (e.jet K F V) (e.jet' K F V) := ⟨_, rfl⟩
  have b4 : ‖U‖ ≤ 2 * K * e.len * D ^ 2 := by
    rw [← hU, ← hDe] at d2
    have h1 := norm_sub_norm_le U (D ^ 2 • e.vec)
    rw [norm_smul, Real.norm_of_nonneg (sq_nonneg D)] at h1
    have h2 : cE K B * (δ + a₀) * D ^ 2 * (K * e.len) ≤ 1 * D ^ 2 * (K * e.len) := by gcongr
    have h3 : D ^ 2 * ‖e.vec‖ ≤ D ^ 2 * (K * e.len) := by
      gcongr
      exact e.edge_le M
    linarith
  have hU' : U = V e.s₂ - V e.s₁ - (2 * (F e.s₂ - F e.s₁)) • p + ⟪p, e.vec⟫ • p - w • J e.vec := by
    rw [hU, hp, hw]; rfl
  have key : ⟪g f.q, e.vec⟫ • g f.q + f.rot g A • J e.vec - (2 * ⟪g f.q, e.vec⟫) • p +
      ⟪p, e.vec⟫ • p - w • J e.vec = U + a e.s₂ - a e.s₁ +
      (2 * ((G e.s₂ - F e.s₂) - (G e.s₁ - F e.s₁))) • (dvec F (eA f.q.1) - p) := by
    have h1 := exact_linear (hA f.q) e.vec
    rw [← rot, i2] at h1
    rw [← h1, i1, hU', ha]
    module
  have b5 : ‖⟪g f.q, e.vec⟫ • g f.q + f.rot g A • J e.vec - (2 * ⟪g f.q, e.vec⟫) • p +
      ⟪p, e.vec⟫ • p - w • J e.vec‖ ≤ (2 * K + 80 * B ^ 2) * (K / κ) * D ^ 2 * ‖e.vec‖ := by
    rw [key]
    obtain ⟨c1, c2⟩ := b3 _ m1.1
    obtain ⟨c3, c4⟩ := b3 _ m1.2
    refine (norm_add_le _ _).trans ?_
    have h1 := norm_sub_le (U + a e.s₂) (a e.s₁)
    have h2 := norm_add_le U (a e.s₂)
    have h3 : ‖(2 * ((G e.s₂ - F e.s₂) - (G e.s₁ - F e.s₁))) • (dvec F (eA f.q.1) - p)‖ ≤
        2 * (4 * B * f.len * D) * (9 * B * D) := by
      rw [norm_smul, Real.norm_eq_abs, abs_mul, abs_two]
      have := abs_sub (G e.s₂ - F e.s₂) (G e.s₁ - F e.s₁)
      gcongr
      linarith
    exact num_tri hB hK (by positivity) (norm_nonneg _) l1 l2 b4 c1 c3 h1 h2 h3
  obtain ⟨c1, c2⟩ := cV_ge M S
  rw [← hp, ← hw, ← hDe]
  refine ⟨b1.trans (by gcongr), (rel_of_incr b1 v0 b5).trans ?_⟩
  calc _ = cV κ K B * D ^ 2 := by rw [cV]; ring
    _ ≤ (cV κ K B * cV κ K B) * D ^ 2 := by
      gcongr
      exact le_mul_of_one_le_left (by linarith) c2
    _ = _ := by ring

variable {r : ℝ} {m s : Dart N x Y → ℝ}

omit hG in
/-- The data of a site, with the additional rotation. -/
lemma rel_ja (hs : ∀ h : Dart N x Y, |s h| ≤ 1) (e : Dart N x Y)
    (hD : 0 ≤ R.β e.s₁) : RelG (e.jet K F V).p (e.jet K F V).w (cV κ K B * R.β e.s₁)
    (e.ja K F V s).p (e.ja K F V s).w := by
  obtain ⟨-, c2⟩ := cV_ge M S
  constructor
  · change ‖(e.jet K F V).p - (e.jet K F V).p‖ ≤ _
    rw [sub_self, norm_zero]
    positivity
  · change |(e.jet K F V).w + R.β e.s₁ ^ 2 * s e - (e.jet K F V).w +
      ((e.jet K F V).p 0 * (e.jet K F V).p 1 - (e.jet K F V).p 1 * (e.jet K F V).p 0)| ≤ _
    rw [show (e.jet K F V).w + R.β e.s₁ ^ 2 * s e - (e.jet K F V).w +
      ((e.jet K F V).p 0 * (e.jet K F V).p 1 - (e.jet K F V).p 1 * (e.jet K F V).p 0) =
      R.β e.s₁ ^ 2 * s e by ring, abs_mul, abs_of_nonneg (sq_nonneg _), mul_pow, mul_comm]
    have : (1 : ℝ) ≤ cV κ K B ^ 2 := one_le_pow₀ c2
    have h1 := hs e
    gcongr
    linarith

end

end Dart

end Dyadic

end Confinement
