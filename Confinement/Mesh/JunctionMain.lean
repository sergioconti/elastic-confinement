/-
Copyright (c) 2026 Sergio Conti, Francesco Maggi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sergio Conti, Francesco Maggi
-/
import Confinement.Mesh.JunctionShift

/-!
# The junctions

[CM], Section 4.5. `exists_junctions` is the result of this section.
-/

open Set Metric
open scoped RealInnerProductSpace

namespace Confinement

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)

open GFrame (J inner_two)

namespace Dyadic

/-- **The positions of the junctions**: `P h` is the displacement of the junction of the triangle of
`h` from the circumcenter, `m h` the position of the cut on the edge, `s h` the rotation at the
first site. They are bounded by `ε`, in units of the length of the edges, and the junction is on the
axes of the three edges of the triangle. The parameter `r` stands for `√(1 - τ)`. -/
structure Junctions {R : Region} {a₀ κ K : ℝ} {N : ℕ} {x : Key × ℕ → ℝ} {Y : Coord R.β R.A a₀}
    (M : MeshOK κ K N x Y) (F : ℝ² → ℝ) (V : ℝ² → ℝ²) (G : ℝ² → ℝ) (g : Fc R.β R.A a₀ → ℝ²)
    (r ε : ℝ) (P : Dart N x Y → ℝ²) (m s : Dart N x Y → ℝ) : Prop where
  tri : ∀ h, P h.nxt = P h
  edge : ∀ h, m (h.op M) = -m h
  site : ∀ h h', h.s₁ = h'.s₁ → s h = s h'
  small : ∀ h, ‖P h‖ ≤ ε * h.len ∧ |m h| ≤ ε ∧ |s h| ≤ ε
  axis : ∀ h, ⟪h.ax K F V G g r (m h) (s h) (s h.nxt), h.z + P h - h.cutPt (m h)⟫ = 0
  trans : ∀ v b τ τ', Trans F V Y G N x v b τ → Trans F V Y G N x (-v) (-b) τ' →
    ∀ h h' : Dart N x Y, h'.s₁ = h.s₁ + v → h'.s₂ = h.s₂ + v → P h' = P h ∧ m h' = m h ∧ s h' = s h

section

variable {δ Cδ a₀ κ K B : ℝ} {F : ℝ² → ℝ} {V : ℝ² → ℝ²} {R : Region} {N : ℕ} {x : Key × ℕ → ℝ}
  {Y : Coord R.β R.A a₀} {G : ℝ² → ℝ} {g : Fc R.β R.A a₀ → ℝ²}

/-- The small terms in the equation of a dart. -/
lemma Dart.small_terms (hG : Good δ Cδ a₀ F V R)
    (M : MeshOK κ K N x Y) (S : ScalarOK B a₀ F R Y G g) {ε : ℝ}
    (hε1 : ε ≤ 1) (hε : 21 * B * (cE K B * (δ + a₀)) = ε) {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r ≤ 1)
    (h : Dart N x Y) : 0 < R.β h.s₁ ∧ |(R.β h.s₂ / R.β h.s₁) ^ 2 - 1| ≤ ε ∧ ‖(R.β h.s₁ ^ 2)⁻¹ •
    SiteJet.A₀ r (R.β h.s₁) (h.jet K F V) (h.jet' K F V) (G h.s₁) (g h.q)‖ ≤ ε * (K * h.len) ∧
    ‖(R.β h.s₁ ^ 2)⁻¹ • SiteJet.A₁ r (h.jet K F V) (h.jet' K F V) (g h.q)‖ ≤ ε * (K * h.len) := by
  have hB := S.one_le
  have h0 : 0 ≤ cE K B * (δ + a₀) := by
    have h1 := (cE_ge M.one_le hB).1
    have h2 := cT_ge M.one_le
    have h3 := hG.a_pos
    have h4 := hG.δ_nonneg
    have h5 : 0 ≤ cE K B := by linarith
    positivity
  have h1 : cE K B * (δ + a₀) ≤ ε := by
    rw [← hε]
    exact le_mul_of_one_le_left h0 (by linarith)
  obtain ⟨d1, d2, d3, d4, d5, d6, d7, d8⟩ := Dart.data hG M S (h1.trans hε1) h
  have hd : ‖(h.jet' K F V).x - (h.jet K F V).x‖ ≤ K * h.len := h.edge_le M
  have hB3 : 1 ≤ 3 * B := by linarith
  have := SiteJet.small (r := r) (D := R.β h.s₁) (L := K * h.len) (e := cE K B * (δ + a₀))
      (B := 3 * B) (a := h.jet K F V) (b := h.jet' K F V) (g₀ := G h.s₁) (g := g h.q) hr0 hr1 d1
      (h1.trans hε1) hB3 hd d3 d4 d5 d6 d7 d8
  have e : 7 * (3 * B) * (cE K B * (δ + a₀)) * (K * h.len) = ε * (K * h.len) := by
    rw [← hε]
    ring
  rw [e] at this
  exact ⟨d1, d2.trans h1, this⟩

/-- The constant of the right inverse. -/
noncomputable def Ci (κ K : ℝ) (N : ℕ) : ℝ := Darts.Cinv (Dart.cD κ K) (Dart.nD N)

lemma Ci_pos (hκ : 0 < κ) (hK : 1 ≤ K) (N : ℕ) : 0 < Ci κ K N := by
  refine Darts.Cinv_pos ?_ _
  have h1 : 0 ≤ K ^ 3 / κ ^ 2 + 2 * K ^ 6 / κ ^ 3 := by positivity
  rw [Dart.cD]
  linarith

/-- The error satisfies the hypotheses of `Darts.solve`. -/
lemma Dart.err_ok (hG : Good δ Cδ a₀ F V R) (M : MeshOK κ K N x Y)
    (S : ScalarOK B a₀ F R Y G g) {ε ζ : ℝ} (hε0 : 0 ≤ ζ) (hε1 : ε ≤ 1)
    (hε : 21 * B * (cE K B * (δ + a₀)) = ε) (hζ : ζ ≤ 1 / 2) {r : ℝ} (hr0 : 0 ≤ r)
    (hr1 : r ≤ 1) (h : Dart N x Y) : |h.err K F V G g r 0 0 0 0| ≤ 2 * ε * (K * h.len) ^ 2 ∧
    ∀ r' P m s t P' m' s' t', ‖P‖ ≤ ζ * (K * h.len) → |m| ≤ ζ → |s| ≤ ζ → |t| ≤ ζ → ‖P'‖ ≤
    ζ * (K * h.len) → |m'| ≤ ζ → |s'| ≤ ζ → |t'| ≤ ζ → ‖P - P'‖ ≤ r' * (K * h.len) → |m - m'| ≤ r' →
    |s - s'| ≤ r' → |t - t'| ≤ r' → |h.err K F V G g r P m s t - h.err K F V G g r P' m' s' t'| ≤
    (10 * ε + 25 * ζ) * r' * (K * h.len) ^ 2 := by
  obtain ⟨-, h2, h3, h4⟩ := h.small_terms hG M S hε1 hε hr0 hr1
  exact ⟨axE_zero h.ht_inner (h.edge_le M) (h.ht_le M) h3, fun r' P m s t P' m' s' t' a1 a2 _ a4 _
    a6 a7 a8 a9 a10 a11 a12 ↦ axE_lip h.ht_inner (h.edge_le M) (h.ht_le M) h3 h4 h2 hε1 hε0 hζ a1 a2
    a4 a6 a7 a8 a9 a10 a11 a12⟩

/-- The solution for a given small number `ε`. -/
theorem junctions_aux (hG : Good δ Cδ a₀ F V R) (M : MeshOK κ K N x Y) (S : ScalarOK B a₀ F R Y G g)
    {ε : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) (hε : 21 * B * (cE K B * (δ + a₀)) = ε)
    (hζ : 4 * Ci κ K N * ε ≤ 1 / 2) (hc : (10 * ε + 25 * (4 * Ci κ K N * ε)) * Ci κ K N ≤ 1 / 2)
    {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r ≤ 1) : ∃ (P : Dart N x Y → ℝ²) (m s : Dart N x Y → ℝ),
    (∀ h, P h.nxt = P h) ∧ (∀ h, m (h.op M) = -m h) ∧ (∀ h h', h.s₁ = h'.s₁ → s h = s h') ∧
    (∀ h, ‖P h‖ ≤ 4 * Ci κ K N * ε * (K * h.len) ∧ |m h| ≤ 4 * Ci κ K N * ε ∧ |s h| ≤ 4 * Ci κ K N *
    ε) ∧ (∀ h, ⟪h.ax K F V G g r (m h) (s h) (s h.nxt), h.z + P h - h.cutPt (m h)⟫ = 0) ∧
    ∀ v b τ τ', Trans F V Y G N x v b τ → Trans F V Y G N x (-v) (-b) τ' → ∀ h h' : Dart N x Y,
    h'.s₁ = h.s₁ + v → h'.s₂ = h.s₂ + v → P h' = P h ∧ m h' = m h ∧ s h' = s h := by
  have hCi := Ci_pos M.κ_pos M.one_le N
  have e2 : 2 * Darts.Cinv (Dart.cD κ K) (Dart.nD N) * (2 * ε) = 4 * Ci κ K N * ε := by
    rw [Ci]
    ring
  have H :=
    fun h : Dart N x Y ↦ h.err_ok hG M S (ζ := 4 * Ci κ K N * ε) (by positivity) hε1 hε hζ hr0 hr1
  have H2 := (Dart.darts M).solve (E := fun h ↦ h.err K F V G g r) (η := 2 * ε)
    (c := 10 * ε + 25 * (4 * Ci κ K N * ε)) (by positivity) hc (fun h ↦ (H h).1) (by
      rw [e2]
      exact fun h ↦ (H h).2)
  rw [e2] at H2
  obtain ⟨P, m, s, p1, p2, p3, p4, p5, p6⟩ := H2
  refine ⟨P, m, s, p1, p2, p3, p4, fun h ↦ ?_, fun v b τ τ' T T' h h' h1 h2 ↦ ?_⟩
  · rw [Dart.axis_iff hr0 h (h.small_terms hG M S hε1 hε hr0 hr1).1]
    exact mul_eq_zero_of_right _ (p5 h)
  · obtain rfl : h' = h.tl T := Dart.unique M h1 h2
    exact p6 _ (Dart.symm_tl M T T') (fun h ↦ Dart.err_tl S T r h) h

end

/-- **[CM], Section 4.5.** Let `δ + a₀` be small. For every `r ∈ [0, 1]`, which stands for
`√(1 - τ)`, there are for each triangle a displacement `P` of the junction, for each edge a position
`m` of the cut, and for each site a rotation `s`, such that the junction `z + P` is on the axis of
each of the three edges. They are bounded by `δ + a₀`, and they are invariant under translations. -/
theorem exists_junctions (κ K B : ℝ) (N : ℕ) (hκ : 0 < κ) (hK : 1 ≤ K) (hB : 1 ≤ B) :
    ∃ C η : ℝ, 0 < C ∧ 0 < η ∧ ∀ (δ Cδ a₀ : ℝ) (F : ℝ² → ℝ) (V : ℝ² → ℝ²) (R : Region)
    (x : Key × ℕ → ℝ) (Y : Coord R.β R.A a₀) (G : ℝ² → ℝ) (g : Fc R.β R.A a₀ → ℝ²),
    Good δ Cδ a₀ F V R → ∀ M : MeshOK κ K N x Y, ScalarOK B a₀ F R Y G g → δ + a₀ ≤ η →
    ∀ r : ℝ, 0 ≤ r → r ≤ 1 → ∃ P m s, Junctions M F V G g r (C * (δ + a₀)) P m s := by
  have hCi := Ci_pos hκ hK N
  obtain ⟨E, hE⟩ : ∃ E, E = 21 * B * cE K B := ⟨_, rfl⟩
  have hE0 : 0 < E := by
    have h1 := (cE_ge hK hB).1
    have h2 := cT_ge hK
    have h3 : 0 < cE K B := by linarith
    rw [hE]
    positivity
  obtain ⟨D, hD⟩ : ∃ D, D = 1 + 8 * Ci κ K N + 2 * Ci κ K N * (10 + 100 * Ci κ K N) := ⟨_, rfl⟩
  have hD0 : 0 < D := by
    rw [hD]
    positivity
  refine ⟨4 * Ci κ K N * E * K, 1 / (E * D), by positivity, by positivity,
    fun δ Cδ a₀ F V R x Y G g hG M S hη r hr0 hr1 ↦ ?_⟩
  obtain ⟨ε, hε⟩ : ∃ ε, ε = E * (δ + a₀) := ⟨_, rfl⟩
  have hs0 : 0 < δ + a₀ := by linarith [hG.a_pos, hG.δ_nonneg]
  have hε0 : 0 < ε := by
    rw [hε]
    positivity
  have hεD : ε * D ≤ 1 := by
    rw [le_div_iff₀ (by positivity)] at hη
    rw [hε]
    linarith
  have n1 : 0 ≤ ε * (8 * Ci κ K N) := by positivity
  have n2 : 0 ≤ ε * (2 * Ci κ K N * (10 + 100 * Ci κ K N)) := by positivity
  rw [hD, mul_add, mul_add, mul_one] at hεD
  obtain ⟨P, m, s, p1, p2, p3, p4, p5, p6⟩ := junctions_aux hG M S hε0.le (by linarith)
    (by rw [hε, hE]; ring) (by linarith) (by linarith) hr0 hr1
  have e3 : 4 * Ci κ K N * ε ≤ 4 * Ci κ K N * E * K * (δ + a₀) := by
    calc 4 * Ci κ K N * ε = 4 * Ci κ K N * E * 1 * (δ + a₀) := by rw [hε]; ring
      _ ≤ _ := by gcongr
  refine ⟨P, m, s, p1, p2,
    p3, fun h ↦ ⟨(p4 h).1.trans (le_of_eq ?_), (p4 h).2.1.trans e3, (p4 h).2.2.trans e3⟩, p5, p6⟩
  rw [hε]
  ring

end Dyadic

end Confinement
