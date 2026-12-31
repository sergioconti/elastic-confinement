/-
Copyright (c) 2026 Sergio Conti, Francesco Maggi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sergio Conti, Francesco Maggi
-/
import Confinement.Regions.Tents
import Confinement.Mesh.Creases

/-!
# The rounded creases of all genuine edges

[CM], Sections 6 and 7.2, "Outside the cuts". The jump of the slope at a genuine edge is bounded
from below, in the units of the edge (`dd_ge`). Therefore the construction of the cap applies to
every genuine edge, with constants depending on the number of teeth (`mesh_tent`). The slopes of the
width are chosen so that it vanishes at the two sites. The properties of the tents are in `TentPar`.
-/

open Set Metric Filter Topology
open scoped RealInnerProductSpace

namespace Confinement

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)

open GFrame (J inner_two)

namespace Dyadic.Dart

variable {δ Cδ a₀ κ K B : ℝ} {F : ℝ² → ℝ} {V : ℝ² → ℝ²} {R : Region} {N : ℕ} {x : Key × ℕ → ℝ}
  {Y : Coord R.β R.A a₀} {G : ℝ² → ℝ} {Z : ℝ² → ℝ²} {g : Fc R.β R.A a₀ → ℝ²}
  {A : Fc R.β R.A a₀ → ℝ² →L[ℝ] ℝ²}

/-- **The slope of a genuine crease** is bounded from below. -/
theorem dd_ge (hG : Good δ Cδ a₀ F V R) (M : MeshOK κ K N x Y) (S : ScalarOK B a₀ F R Y G g)
    (hZ : ∀ q, ∀ z ∈ tri (Y.S q), Z z = V (Y.S q 0) + A q (z - Y.S q 0))
    (hA : ∀ q d, ⟪A q d, d⟫ = ⟪g q, d⟫ ^ 2)
    (hJ : ∀ q q', Crease q q' → R.β (eA q.1) ≤ ‖g q - g q'‖) {r : ℝ} (hr : 1 / 2 ≤ r)
    {e : Dart N x Y} (hne : (e.op M).q ≠ e.q) : 1 / 5 ≤ |dd M g r e| := by
  obtain ⟨-, v1, -⟩ := e.dir_spec M
  rcases e.op_side M with h | ⟨l, m, ⟨n, hs⟩, -⟩
  · exact absurd h hne
  have h1 := hJ _ _ (by
    have hl := (by decide : ∀ l : Fin 3, l + 1 ≠ l + 2) l
    rcases hs with ⟨a1, a2⟩ | ⟨a1, a2⟩
    exacts [Y.crease M.hA M.ha M.ha' M.hβ n hl a1 a2, Y.crease M.hA M.ha M.ha' M.hβ n hl a1 a2])
  have c1 := (crease M S hZ hA (e := e) (h := e) (ν := 1) (.inl ⟨rfl, rfl⟩)).1
  have c2 := (crease M S hZ hA (e := e) (h := e.op M) (ν := -1) (.inr ⟨rfl, rfl⟩)).1
  have h2 : g e.q - g (e.op M).q = (2 * jmp M g e) • J e.dir := by
    rw [c1, c2]
    module
  rw [h2, norm_smul, Confinement.norm_J, v1, mul_one, Real.norm_eq_abs, abs_mul, abs_two] at h1
  -- the unit of slope at the site
  obtain ⟨b0, -, -, b1, -⟩ := edge_size hG.adm hG.a_pos hG.a_le' (atEdge e.q.1)
  have b3 := Y.subset_ball hG e.q (e.mem_T₁ M)
  rw [mem_closedBall, dist_eq_norm] at b3
  have b4 := (le_abs_self _).trans (hG.adm.β_lip e.s₁ (eA e.q.1))
  have b5 : R.A * ‖e.s₁ - eA e.q.1‖ ≤ R.A * (starK * edgeH (eA e.q.1) (eB e.q.1)) := by
    have := hG.adm.A_pos
    gcongr
  have b6 : R.β e.s₁ ≤ 5 / 4 * R.β (eA e.q.1) := by linarith
  have b7 : 0 < R.β e.s₁ := by
    have := (size_S hG Y (e.mem_T₁ M)).1
    linarith
  rw [dd, abs_div, abs_mul, abs_of_pos (by linarith : 0 < r), abs_of_pos b7, le_div_iff₀ b7]
  have h3 : 1 / 2 * |jmp M g e| ≤ r * |jmp M g e| := by gcongr
  linarith

/-! ### The regions which meet a tent -/

/-- The interval between two adjacent sites which belongs to a genuine edge. -/
lemma side_thin (M : MeshOK κ K N x Y) {e h : Dart N x Y} {ν : ℝ} (hne : (e.op M).q ≠ e.q)
    (hS : Side M e h ν) {θ : ℝ} {z : ℝ²} (hz : Thin θ e.s₁ e.s₂ z) :
    ∃ l, ∃ i ≤ N, Thin θ (sp (Y.S h.q) (qt N x h.q) l i) (sp (Y.S h.q) (qt N x h.q) l (i + 1)) z ∧
    ((e.s₁ = sp (Y.S h.q) (qt N x h.q) l i ∧ e.s₂ = sp (Y.S h.q) (qt N x h.q) l (i + 1)) ∨
    (e.s₁ = sp (Y.S h.q) (qt N x h.q) l (i + 1) ∧ e.s₂ = sp (Y.S h.q) (qt N x h.q) l i)) := by
  obtain ⟨o1, o2, -⟩ := e.op_spec M
  have key : ∀ f : Dart N x Y, (f.op M).q ≠ f.q → Thin θ f.s₁ f.s₂ z →
      ∃ l, ∃ i ≤ N, Thin θ (sp (Y.S f.q) (qt N x f.q) l i) (sp (Y.S f.q) (qt N x f.q) l (i + 1)) z ∧
      ((f.s₁ = sp (Y.S f.q) (qt N x f.q) l i ∧ f.s₂ = sp (Y.S f.q) (qt N x f.q) l (i + 1)) ∨
      (f.s₁ = sp (Y.S f.q) (qt N x f.q) l (i + 1) ∧ f.s₂ = sp (Y.S f.q) (qt N x f.q) l i)) :=
    fun f hf hz ↦ by
    rcases f.op_side M with h | ⟨l, m, -, i, hi, hs⟩
    · exact absurd h hf
    refine ⟨l, i, hi, ?_, hs⟩
    rcases hs with ⟨e1, e2⟩ | ⟨e1, e2⟩
    · rwa [e1, e2] at hz
    · rw [e1, e2] at hz
      exact hz.symm
  rcases hS with ⟨-, rfl⟩ | ⟨-, rfl⟩
  · exact key _ hne hz
  · obtain ⟨l, i, hi, h1, h2⟩ :=
      key (e.op M) (by rw [op_op]; exact hne.symm) (by rw [o1, o2]; exact hz.symm)
    rw [o1, o2] at h2
    exact ⟨l, i, hi, h1, h2.symm.imp And.symm And.symm⟩

/-- **The tents of two different edges** meet in a triangle only at a common site. -/
theorem tents_meet (M : MeshOK κ K N x Y) {e e' h h' : Dart N x Y} {ν ν' : ℝ}
    (hne : (e.op M).q ≠ e.q) (hne' : (e'.op M).q ≠ e'.q) (hS : Side M e h ν) (hS' : Side M e' h' ν')
    (hq : h'.q = h.q) (h1 : e' ≠ e) (h2 : e' ≠ e.op M) {θ : ℝ} (hθ0 : 0 ≤ θ)
    (hθ1 : θ ≤ 1 / 2) (hθ : 2 * K ^ 2 * θ ≤ mG κ K) (hθ2 : 8 * K ^ 2 * θ ^ 2 < κ) {z : ℝ²}
    (hz : z ∈ tri (Y.S h.q)) (t1 : Thin θ e.s₁ e.s₂ z)
    (t2 : Thin θ e'.s₁ e'.s₂ z) : (z = e.s₁ ∨ z = e.s₂) ∧ (z = e'.s₁ ∨ z = e'.s₂) := by
  obtain ⟨l, i, hi, a1, a2⟩ := side_thin M hne hS t1
  obtain ⟨l', i', hi', b1, b2⟩ := side_thin M hne' hS' t2
  rw [hq] at b1 b2
  have hn : ¬((e.s₁ = e'.s₁ ∧ e.s₂ = e'.s₂) ∨ (e.s₁ = e'.s₂ ∧ e.s₂ = e'.s₁)) := fun H ↦ by
    rcases eq_or_op M (h := e') (e := e) H with h | h
    · exact h1 h
    · exact h2 h
  obtain ⟨c1, c2⟩ := thin_thin M hi hi' hθ0 hθ1 hθ hθ2 hz a1 b1 (fun H ↦ hn (by
    rcases a2 with ⟨a, a'⟩ | ⟨a, a'⟩ <;> rcases b2 with ⟨b, b'⟩ | ⟨b, b'⟩ <;> rw [a, a', b, b'] <;>
      tauto))
  constructor
  · rcases a2 with ⟨a, a'⟩ | ⟨a, a'⟩ <;> rw [a, a'] <;> tauto
  · rcases b2 with ⟨b, b'⟩ | ⟨b, b'⟩ <;> rw [b, b'] <;> tauto

/-- **The other regions which meet a tent** are the cells of the two sites and the corridor of the
same edge. -/
theorem Lines.tent_regions {M : MeshOK κ K N x Y} {ε : ℝ} {Q t na nb : Dart N x Y → ℝ²}
    {L : Dart N x Y → ℝ} (H : Lines M ε Q t na nb L) (hε : Small κ K ε)
    {e h : Dart N x Y} {ν : ℝ} (hne : (e.op M).q ≠ e.q) (hS : Side M e h ν) {θ : ℝ} (hθ0 : 0 ≤ θ)
    (hθ : 2 * K ^ 2 * θ ≤ mG κ K) {z : ℝ²} (hz : z ∈ tri (Y.S h.q)) (h1 : Thin θ e.s₁ e.s₂ z) :
    (∀ s₀ ∈ sites N (Y.S h.q) (qt N x h.q), z ∈ cell Q na nb h.q s₀ → s₀ = e.s₁ ∨ s₀ = e.s₂) ∧
    (∀ h' : Dart N x Y, h'.q = h.q → z ∈ corridor M Q t na nb h' → h' = e ∨ h' = e.op M) ∧
    ∀ h' : Dart N x Y, h'.q = h.q → z ∉ junction Q t h' := by
  obtain ⟨l, i, hi, a1, a2⟩ := side_thin M hne hS h1
  refine ⟨fun s₀ hs h2 ↦ ?_, fun h' hq h2 ↦ ?_, fun h' hq ↦ H.thin_junction hε hi hθ0 hθ hz a1 hq⟩
  · have := H.thin_cell hε hi hθ0 hθ hz a1 hs h2
    rcases a2 with ⟨a, a'⟩ | ⟨a, a'⟩ <;> rw [a, a'] <;> tauto
  · have := H.thin_corridor hε hi hθ0 hθ hz a1 hq h2
    refine eq_or_op M ?_
    rcases a2 with ⟨a, a'⟩ | ⟨a, a'⟩ <;> rw [a, a'] <;> rcases this with ⟨b, b'⟩ | ⟨b, b'⟩ <;>
      rw [b, b'] <;> tauto

/-- The conditions for the units of the edge. -/
lemma unit_num {K₀ T τ u δ₀ Yk : ℝ} {n : ℕ} (hδ₀ : 0 < δ₀) (hYk : 0 < Yk) (h1 : 1 ≤ T)
    (h2 : 1 / δ₀ ≤ T) (h3 : 3 / Yk ≤ T) (h4 : 2 / min 1 δ₀ ^ 6 ≤ T) (hK : T ≤ K₀)
    (hT : T * (6 * K₀ * τ) ≤ 1) (hu : 0 < u) (huτ : u ≤ 5 / 4 * τ) : u ≤ 1 ∧ Unit.l K₀ u ≤ 1 ∧
    Unit.l K₀ u ≤ δ₀ ∧ Unit.ε K₀ n u / Unit.l K₀ u ^ 3 ≤ δ₀ ∧ 3 * Unit.ε K₀ n u ≤ Yk := by
  have hK0 : 0 < K₀ := by linarith
  have hm : 0 < min 1 δ₀ := by positivity
  have hT0 : 0 < T := by linarith
  have k1 : 6 * K₀ * τ ≤ 1 / T := by rw [le_div_iff₀ hT0]; linarith
  have k2 : 1 / T ≤ min 1 δ₀ ^ 6 / 2 := by
    rw [div_le_iff₀ (by positivity)] at h4
    rw [div_le_div_iff₀ hT0 two_pos]
    linarith
  have k3 : 6 * K₀ * u ≤ min 1 δ₀ ^ 6 := by
    have : 6 * K₀ * u ≤ 6 * K₀ * (5 / 4 * τ) := by gcongr
    have : 0 < min 1 δ₀ ^ 6 := by positivity
    linarith
  have k4 := Unit.l_le hK0 hu hm.le k3
  have hl0 := Unit.l_pos hK0 hu
  obtain ⟨s1, -, -, s4, -⟩ := Unit.spec hK0 hu n
  have hn : (1 : ℝ) ≤ 2 * n + 1 := by linarith [(n.cast_nonneg : (0 : ℝ) ≤ n)]
  have k5 : 1 / (K₀ * (2 * n + 1)) ≤ 1 / T :=
    one_div_le_one_div_of_le hT0 (hK.trans (le_mul_of_one_le_right hK0.le hn))
  have k6 : min 1 δ₀ ^ 6 ≤ 1 := pow_le_one₀ hm.le (min_le_left _ _)
  refine ⟨?_, k4.trans (min_le_left _ _), k4.trans (min_le_right _ _), ?_, ?_⟩
  · have : 6 * 1 * u ≤ 6 * K₀ * u := by gcongr; linarith
    linarith
  · rw [s4]
    refine k5.trans ?_
    rw [div_le_iff₀ hT0]
    rwa [div_le_iff₀ hδ₀, mul_comm] at h2
  · have k7 : Unit.ε K₀ n u = Unit.ε K₀ n u / Unit.l K₀ u ^ 3 * Unit.l K₀ u ^ 3 :=
      (div_mul_cancel₀ _ (by positivity)).symm
    have k8 : Unit.l K₀ u ^ 3 ≤ 1 := pow_le_one₀ hl0.le (k4.trans (min_le_left _ _))
    have k9 : Unit.ε K₀ n u ≤ 1 / T := by
      rw [k7, s4]
      calc _ ≤ 1 / T * 1 := by gcongr
        _ = _ := mul_one _
    have k10 : 3 / T ≤ Yk := by
      rw [div_le_iff₀ hT0]
      rwa [div_le_iff₀ hYk, mul_comm] at h3
    have : 3 * (1 / T) = 3 / T := by ring
    linarith

/-- The slopes of the width. -/
lemma slope_num {m t D₀ : ℝ} (hm : |m| ≤ 1 / 4) (h1 : |t - 1| ≤ 1 / 24) (h2 : |D₀| ≤ 1 / 24) :
    (1 / (1 / 2 + m) * (1 / 2 + m) = 1 ∧ 0 < 1 / (1 / 2 + m) ∧ 1 / (1 / 2 + m) ≤ 8) ∧
    1 / (t * (1 / 2 - m) - D₀) * (t * (1 / 2 - m) - D₀) = 1 ∧ 0 < 1 / (t * (1 / 2 - m) - D₀) ∧
    1 / (t * (1 / 2 - m) - D₀) ≤ 8 := by
  obtain ⟨m1, m2⟩ := abs_le.1 hm
  have key : ∀ a : ℝ, 1 / 8 ≤ a → 1 / a * a = 1 ∧ 0 < 1 / a ∧ 1 / a ≤ 8 := fun a ha ↦ by
    have : 0 < a := by linarith
    exact ⟨one_div_mul_cancel this.ne', by positivity, by rw [div_le_iff₀ this]; linarith⟩
  refine ⟨key _ (by linarith), key _ ?_⟩
  have a3 : 23 / 24 ≤ t := by linarith [(abs_le.1 h1).1]
  have a4 : 23 / 24 * (1 / 4) ≤ t * (1 / 2 - m) :=
    mul_le_mul a3 (by linarith) (by norm_num) (by linarith)
  linarith [(abs_le.1 h2).2]

lemma T₀_pos {p u h : ℝ} (hu : 0 < u) (h1 : 2 * |h| ≤ u)
    (h2 : |p| ≤ 1 / 4) : 0 < Lift.T₀ p u h := by
  have a1 : |Lift.cc u h * p| ≤ 1 / 4 := by
    have b1 : |Lift.cc u h| ≤ 1 := by
      rw [Lift.cc, abs_div, abs_mul, abs_two, abs_of_pos hu, div_le_one hu]
      exact h1
    rw [abs_mul]
    calc _ ≤ 1 * (1 / 4 : ℝ) := by gcongr
      _ = _ := by norm_num
  rw [Lift.T₀]
  linarith [(abs_le.1 a1).2]

/-- The constant, and the conditions on `ε = δ + a₀`. -/
lemma tent_const {c5 C δ₀ ζ₀ Yk : ℝ} (h5 : 0 < c5) (hC : 0 < C) (hδ₀ : 0 < δ₀) (hζ₀ : 0 < ζ₀)
    (hYk : 0 < Yk) : ∃ T₁ : ℝ, 1 ≤ T₁ ∧ 1 / δ₀ ≤ T₁ ∧ 3 / Yk ≤ T₁ ∧ 2 / min 1 δ₀ ^ 6 ≤ T₁ ∧
    ∀ ε, 0 < ε → T₁ * ε ≤ 1 → c5 * ε ≤ 1 / 4 ∧ 2 * (c5 * ε) ≤ ζ₀ ∧ C * ε ≤ 1 / 4 := by
  have p1 : 0 < c5 * (2 / ζ₀) := by positivity
  have p2 : 0 < 1 / δ₀ := by positivity
  have p3 : 0 < 3 / Yk := by positivity
  have p4 : 0 < 2 / min 1 δ₀ ^ 6 := by positivity
  obtain ⟨T₁, hT₁⟩ :
      ∃ T₁, T₁ = 1 + 4 * C + 4 * c5 + c5 * (2 / ζ₀) + 1 / δ₀ + 3 / Yk + 2 / min 1 δ₀ ^ 6 := ⟨_, rfl⟩
  refine ⟨T₁, by linarith, by linarith, by linarith, by linarith, fun ε ε0 h ↦ ?_⟩
  have small : ∀ q, q ≤ T₁ → q * ε ≤ 1 := fun q hq ↦ (mul_le_mul_of_nonneg_right hq ε0.le).trans h
  have s1 := small (4 * c5) (by linarith)
  have s2 := small (4 * C) (by linarith)
  have s3 := small (c5 * (2 / ζ₀)) (by linarith)
  refine ⟨by linarith, ?_, by linarith⟩
  have e : c5 * (2 / ζ₀) * ε = 2 * (c5 * ε) / ζ₀ := by ring
  rwa [e, div_le_one hζ₀] at s3

/-- The smallness in terms of the translation of the edge. -/
lemma small_num {η τ u h K₀ T : ℝ} (η0 : 0 < η) (s4 : η ≤ 1 / 4) (hτ : 0 < τ) (n1 : |u - τ| ≤ η * τ)
    (n5 : |h| ≤ η * τ) (n7 : τ / 2 < u) (hT : 1 ≤ T) (hK : T ≤ K₀) (hTK : T * (6 * K₀ * τ) ≤ 1) :
    0 < u ∧ u ≤ 5 / 4 * τ ∧ η * τ ≤ 2 * η * u ∧ η * τ ≤ 1 / 24 ∧ 2 * |h| ≤ u := by
  have hητ : η * τ ≤ 1 / 4 * τ := by gcongr
  have hK0 : 0 < K₀ := by linarith
  have b0 : 0 ≤ 6 * K₀ * τ := by positivity
  have b1 : 1 * (6 * K₀ * τ) ≤ T * (6 * K₀ * τ) := by gcongr
  have b2 : 6 * 1 * τ ≤ 6 * K₀ * τ := by gcongr; linarith
  have b3 := mul_le_mul_of_nonneg_left n7.le η0.le
  exact ⟨by linarith, by linarith [(abs_le.1 n1).2], by linarith, by linarith, by linarith⟩

/-- **The rounded creases of the genuine edges.** The constants depend on the mesh, on the number of
teeth and on the width `Yk` of the strips; only `Cδ'` depends on `δ'`. -/
theorem mesh_tent {κ K B C : ℝ} (hκ : 0 < κ) (hK : 1 ≤ K) (hB : 1 ≤ B) (hC : 0 < C) :
    ∃ k : Cst, Nonempty (Th k) ∧ ∀ (n : ℕ) (Yk : ℝ), 0 < Yk → ∃ T₁ C₁ : ℝ, 1 ≤ T₁ ∧
    0 < C₁ ∧ ∀ δ' : ℝ, 0 < δ' → ∃ Cδ' : ℝ, 0 < Cδ' ∧ ∀ (δ Cδ a₀ K₀ r : ℝ) (F : ℝ² → ℝ) (V : ℝ² → ℝ²)
    (R : Region) (N : ℕ) (x : Key × ℕ → ℝ) (Y : Coord R.β R.A a₀) (G : ℝ² → ℝ) (Z : ℝ² → ℝ²)
    (g : Fc R.β R.A a₀ → ℝ²) (A : Fc R.β R.A a₀ → ℝ² →L[ℝ] ℝ²) (M : MeshOK κ K N x Y)
    (P : Dart N x Y → ℝ²) (m s : Dart N x Y → ℝ), Good δ Cδ a₀ F V R → ScalarOK B a₀ F R Y G g →
    (∀ q, ∀ z ∈ tri (Y.S q), Z z = V (Y.S q 0) + A q (z - Y.S q 0)) → (∀ q d, ⟪A q d, d⟫ =
    ⟪g q, d⟫ ^ 2) → (∀ q q', Crease q q' → R.β (eA q.1) ≤ ‖g q - g q'‖) → 1 / 2 ≤ r →
    r < 1 → Junctions M F V G g r (C * (δ + a₀)) P m s → T₁ * (δ + a₀) ≤ 1 → T₁ ≤ K₀ → T₁ *
    (6 * K₀ * (1 - r ^ 2)) ≤ 1 → ∀ e : Dart N x Y, (e.op M).q ≠ e.q → let E := nums M F V g r m s e
        ∃ T : Th k, TentPar M F V g r m s K₀ e n T ∧ 3 * T.ε ≤ Yk ∧ ∃ (G' : ℝ² → ℝ)
        (V' : Fin 2 → ℝ² → ℝ) (Φ : ℝ² ≃ₜ ℝ²) (g' : ℝ² → ℝ) (v' : ℝ² → ℝ²) (R' : Region),
        Th.Returned T (dd M g r e) n (E.p 0) (E.p 1) E.ω (E.b 0) (E.b 1) E.c δ' C₁ Cδ' G' V' Φ g' v'
        R' ∧ ∀ ν : ℝ, ν = 1 ∨ ν = -1 → ∃ (P₁ : Six.Par) (F₁ : ℝ² → ℝ) (V₁ : ℝ² → ℝ²) (Φ₁ : ℝ² ≃ₜ ℝ²)
        (g₁ : ℝ² → ℝ) (v₁ : ℝ² → ℝ²), Th.Strand T n Yk (dd M g r e) ν 1 (E.p 0) (E.p 1) E.ω (E.b 0)
        (E.b 1) E.c (2 * (c₅ κ K B C * (δ + a₀))) C₁ Φ g' v' P₁ F₁ V₁ Φ₁ g₁ v₁ := by
  obtain ⟨D, hD⟩ : ∃ D, D = 5 * B := ⟨_, rfl⟩
  have D1 : 1 ≤ D := by linarith
  have D2 : 5 * B ≤ D := hD.ge
  have D3 : 1 / D ≤ 1 / 5 := one_div_le_one_div_of_le (by norm_num) (by linarith)
  clear hD
  obtain ⟨k, -, kΛ, HT⟩ := exists_th_signed D1 (by norm_num : (1 : ℝ) ≤ 8)
  have ne : Nonempty (Th k) := by
    obtain ⟨T, -⟩ := HT 1 1 1 0 0 0 (by rw [abs_one]; exact (div_le_one (by linarith)).2 D1)
        (by rw [abs_one]; exact D1) one_pos le_rfl one_pos (by simp) (by simp) (by simp)
    exact ⟨T⟩
  refine ⟨k, ne, fun n Yk hYk ↦ ?_⟩
  obtain ⟨δ₀, ζ₀, C₁, hδ₀, hζ₀, hC₁, H⟩ := Th.exists_crease k n hYk
  obtain ⟨-, -, -, -, k5⟩ := const_pos hκ hK hB hC
  obtain ⟨T₁, q1, q2, q3, q4, HT₁⟩ := tent_const k5 hC hδ₀ hζ₀ hYk
  refine ⟨T₁, C₁, q1, hC₁, fun δ' hδ' ↦ ?_⟩
  obtain ⟨Cδ', hCδ', H⟩ := H δ' hδ'
  refine ⟨Cδ', hCδ', ?_⟩
  intro δ Cδ a₀ K₀ r F V R N x Y G Z g A M P m s hG S hZ hA hJ hr hr1 Ju hTε hK₁ hTK e hne
  obtain ⟨ε0, -⟩ := sum_pos hG S M
  obtain ⟨s4, s5, s6⟩ := HT₁ _ ε0 hTε
  have hr0 : 0 ≤ r := by linarith
  have hτ : 0 < 1 - r ^ 2 := by nlinarith
  have hτ1 : 1 - r ^ 2 ≤ 1 := by linarith [sq_nonneg r]
  have η0 : 0 < c₅ κ K B C * (δ + a₀) := by positivity
  have hm : |m e| ≤ 1 / 4 := (Ju.small e).2.1.trans s6
  have d1 : 1 / D ≤ |dd M g r e| := D3.trans (dd_ge hG M S hZ hA hJ hr hne)
  have ns := nums_small hG M S Ju hC hr0 hr1 s4 e
  clear HT₁ hG S hZ hA hJ Ju hr hTε s6 D3
  dsimp only at ns ⊢
  have mk : ∀ T : Th k, T.z = 0 → _ := fun T h ↦ TentPar.mk (M := M) (F := F) (V := V) (g := g)
      (r := r) (m := m) (s := s) (K₀ := K₀) (e := e) (n := n) (T := T) h
  rw [tB] at mk
  generalize nums M F V g r m s e = E at ns mk ⊢
  generalize c₅ κ K B C * (δ + a₀) = η at s4 s5 η0 ns ⊢
  generalize dd M g r e = d at d1 ns ⊢
  generalize m e = me at hm mk
  generalize 1 - r ^ 2 = τ at hτ hτ1 hTK ns
  obtain ⟨n1, n2, n3, n4, n5, n6, n7, n8⟩ := ns
  obtain ⟨hu, huτ, up, hs, hh⟩ := small_num η0 s4 hτ n1 n5 n7 q1 hK₁ hTK
  obtain ⟨u1, u2, u3, u4, u5⟩ := unit_num (n := n) hδ₀ hYk q1 q2 q3 q4 hK₁ hTK hu huτ
  have hK0 : 0 < K₀ := by linarith
  obtain ⟨t1, t2, t3, -, t5, t6, -, -⟩ := Unit.spec hK0 hu n
  have t0 := Unit.l_pos hK0 hu
  obtain ⟨-, l2, l3, -⟩ := line_num (ν := 1) η0.le s4 hτ hτ1 n1 n3 n4 n6 n2 n5 n8 abs_one
  have hTp : 0 < Lift.T₀ (E.p 0) (E.b 0) E.c := T₀_pos hu hh (by linarith)
  obtain ⟨⟨a1, a2, a3⟩, b1, b2, b3⟩ := slope_num hm (l2.trans hs) (l3.trans hs)
  obtain ⟨T, T1, T2, T3, T4, T5, T6, T7⟩ :=
    HT d (Unit.l K₀ (E.b 0)) (Unit.ε K₀ n (E.b 0)) _ _ 0 d1 (n8.trans D2) t0 u2 t1
      (by rwa [abs_of_pos a2]) (by rwa [abs_of_pos b2]) (by rw [abs_zero]; positivity)
  have hw : T.w₀ = Unit.w K₀ n (E.b 0) := by rw [Th.w₀, T4, T3, t3]
  refine ⟨T, mk T T7 T4 hw T3 (by rw [hw]; exact t6) (by rw [T5]; exact a1) (by rw [T6]; exact b1)
    (by rwa [T5]) (by rwa [T6]) (by rwa [T5]) (by rwa [T6]) kΛ hu hTp, by rwa [T4], ?_⟩
  exact H T T7 (by rwa [T3]) (by rwa [T4, T3]) d (E.p 0) (E.p 1)
    E.ω (E.b 0) (E.b 1) E.c (2 * η) T1 (by rw [hw, T3]; exact t5) u1
    (by positivity) s5 (n3.trans up) (n4.trans up) (n6.trans up) (n2.trans up) (n5.trans up)

end Dyadic.Dart

end Confinement
