/-
Copyright (c) 2026 Sergio Conti, Francesco Maggi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sergio Conti, Francesco Maggi
-/
import Confinement.Regions.RegionHess
import Confinement.Regions.HessWeak

/-!
# The second derivatives of the new pair

[CM], Section 3.2, proof of (3.5). The estimates of the second derivatives in the regions are
combined: the scalar of the new pair satisfies the condition `HessOK`, from which (3.5) and the
distributional Hessian follow.
-/

open Set Metric Filter Topology MeasureTheory
open scoped RealInnerProductSpace NNReal

namespace Confinement

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)

namespace Dyadic.Dart

variable {a₀ κ K δ Cδ : ℝ} {F : ℝ² → ℝ} {V : ℝ² → ℝ²} {R : Region} {N : ℕ}
  {x : Key × ℕ → ℝ} {Y : Coord R.β R.A a₀} {g : Fc R.β R.A a₀ → ℝ²}
  {A : Fc R.β R.A a₀ → ℝ² →L[ℝ] ℝ²} {M : MeshOK κ K N x Y} {r : ℝ} {m s : Dart N x Y → ℝ}

/-- Two points in the closed square of a triangle, if one of them is in the triangle. -/
lemma sq_near (hG : Good δ Cδ a₀ F V R) (t : Idx R.β R.A a₀) {w z : ℝ²}
    (hw : ∀ i, t.1.1.2 i * (2 : ℝ) ^ t.1.1.1 ≤ w i ∧ w i ≤ (t.1.1.2 i + 1) * 2 ^ t.1.1.1)
    (hz : z ∈ tri (T R.β R.A a₀ t)) : ‖w - z‖ ≤ a₀ * (R.β z / R.A) := by
  have hA := hG.adm.A_pos
  obtain ⟨s1, -⟩ := size_T hA.le hG.a_pos.le hG.adm.β_lip t hz
  have h2 := mem_sq.1 (tri_piece_subset _ _ hz)
  obtain ⟨σ, hσ⟩ : ∃ σ, σ = (2 : ℝ) ^ t.1.1.1 := ⟨_, rfl⟩
  have h3 : ∀ i, |w i - z i| ≤ σ := fun i ↦ by
    have h4 := hw i
    have h5 := h2 i
    rw [← hσ] at h4 h5
    rw [abs_le]
    constructor <;> linarith [h4.1, h4.2, h5.1, h5.2]
  rw [← hσ] at s1
  refine (vec_norm_le _).trans ?_
  rw [PiLp.sub_apply, PiLp.sub_apply, ← mul_div_assoc, le_div_iff₀ hA]
  have h6 := mul_le_mul_of_nonneg_right (add_le_add (h3 0) (h3 1)) hA.le
  linarith

/-- The square of an edge is close to its first point, which is in the same triangle or in the other
triangle at the edge. -/
lemma hsq_near (hG : Good δ Cδ a₀ F V R) (M : MeshOK κ K N x Y) (h : Dart N x Y) {w : ℝ²}
    (hw : w ∈ hsq h.q.1.1.1.1) : ‖w - h.s₁‖ ≤ 3 * a₀ * (R.β h.s₁ / R.A) := by
  have hA := hG.adm.A_pos
  have ha := hG.a_pos
  obtain ⟨σ, -, h1⟩ := Y.near_T M.hA M.ha M.ha' M.hβ (mem_T₁ h M)
  -- the common endpoint
  have p1 := (endOf_ep true h.q.1).mem
  have p2 := (endOf_ep true (sd σ h.q.1)).mem
  rw [ep_sd M.hA M.ha M.ha' M.hβ] at p2
  obtain ⟨p, hp⟩ : ∃ p, p = ep true h.q.1 := ⟨_, rfl⟩
  rw [← hp] at p1 p2
  have k1 := sq_near hG _ (w := w) (fun i ↦ by
    have h0 : (0 : ℝ) < 2 ^ h.q.1.1.1.1.1 := by positivity
    have h4 := congrFun (show pos h.q.1.1.1.1.1 w = h.q.1.1.1.1.2 from hw) i
    simp only [pos, Int.floor_eq_iff, le_div_iff₀ h0, div_lt_iff₀ h0] at h4
    constructor <;> linarith [h4.1, h4.2]) p1
  have k2 := sq_near hG _ (mem_sq.1 (tri_piece_subset _ _ p2)) h1
  have k3 := (le_abs_self _).trans (hG.adm.β_lip p h.s₁)
  have hβ : 0 ≤ a₀ * R.β h.s₁ :=
    le_trans (by positivity) (size_T hA.le ha.le hG.adm.β_lip _ h1).1
  have k4 : R.β p ≤ 2 * R.β h.s₁ := by
    have h2 : R.A * ‖p - h.s₁‖ ≤ R.A * (a₀ * (R.β h.s₁ / R.A)) := by gcongr
    have h3 : R.A * (a₀ * (R.β h.s₁ / R.A)) = a₀ * R.β h.s₁ := by field_simp
    have h4 : 0 ≤ R.β h.s₁ := (mul_nonneg_iff_of_pos_left ha).1 hβ
    have h5 : a₀ * R.β h.s₁ ≤ 1 * R.β h.s₁ := by
      gcongr
      linarith [hG.a_lt]
    linarith
  calc ‖w - h.s₁‖ ≤ ‖w - p‖ + ‖p - h.s₁‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _
    _ ≤ a₀ * (2 * R.β h.s₁ / R.A) + a₀ * (R.β h.s₁ / R.A) :=
        add_le_add (k1.trans (by gcongr)) k2
    _ = _ := by ring

namespace Build

variable {P : Dart N x Y → ℝ²} {K₀ ζ d₀ d₁ Yk Rk Rc θ δ' : ℝ} {N₀ : ℕ} {C₁ Cδ' Cs : ℕ → ℝ}
  {k : Cst} {G' : ℕ → ℕ → Pc.Th × ℝ² → ℝ} {W' : ℕ → ℕ → Pc.Th × ℝ² → ℝ²} {Tj : ℝ≥0}
  {X : Build M F V g A r P m s K₀ ζ d₀ d₁ Yk Rk Rc θ δ' N₀ C₁ Cδ' Cs k G' W' Tj}

/-- The regions of an edge are close to its first point. -/
lemma set_near (hG : Good δ Cδ a₀ F V R) (ha : 4 * K * a₀ ≤ 1) {i : Pc4 (Dart N x Y)} {z : ℝ²}
    (hz : z ∈ Parts.set M X.Q X.t (ra M F V g r m s X.b) (rb M F V g r m s X.b) X.TT X.CC
    i) : ‖z - (pd i).s₁‖ ≤ K * a₀ * (R.β (pd i).s₁ / R.A) := by
  have hs : ∀ h : Dart N x Y, h.s₁ ∈ tri (Y.S h.q) := fun h ↦ mem_T₁ h M
  have key : ∀ (h : Dart N x Y) (q : Fc R.β R.A a₀),
      h.s₁ ∈ tri (Y.S q) → z ∈ tri (Y.S q) → ‖z - h.s₁‖ ≤ K * a₀ * (R.β h.s₁ / R.A) :=
    fun h q h1 h2 ↦ (tri_near hG M ha h1 h2).2.1
  rcases i with h | h | h | h
  · exact key h _ (hs h) hz.1.1
  · exact key h _ (hs h) hz.1.1
  · rcases hz.2.2 with a | a
    · exact key h _ (hs h) a
    · refine key h _ ?_ a
      have := sites_subset (M.sited _) (h.op M).tr.v.c₂.1
      rwa [(h.op_spec M).2.1] at this
  · exact key h _ (hs h) (interior_subset (X.lines.junction_interior X.small h hz))

/-- **The second derivatives of the new pair.** -/
theorem Iso.hess_ok (hG : Good δ Cδ a₀ F V R) (hA : ∀ q d, ⟪A q d, d⟫ = ⟪g q, d⟫ ^ 2)
    (Un : Units M F V g r m s Yk) (hK₀ : 1 ≤ K₀) (hr : 0 < 1 - r ^ 2)
    (hl1 : 6 * K₀ * (1 - r ^ 2) ≤ 1) (ha : 4 * K * a₀ ≤ 1) (hd₀ : 0 < d₀) {c c' : ℝ} (hc : 0 ≤ c)
    (hc' : 0 ≤ c') (c1 : ∀ n ≤ N₀, C₁ n ≤ c) (c2 : ∀ n ≤ N₀, Cs n ≤ c) (c3 : ∀ n ≤ N₀, Cδ' n ≤ c')
    {δj Cj Cδj : ℝ} (I : X.Iso δj Cj Cδj) {D₀ : Dart N x Y → ℝ² → ℝ² →L[ℝ] ℝ}
    (hJD : ∀ h, JD Tj (X.Gf (X.rep h)) (X.dJ (X.rep h)) (D₀ (X.rep h))) {θ' : ℝ}
    {St W : PairFam (Dart N x Y)} (hSt : St = ⟨sG K F V g r s, sV K F V g A r s⟩)
    (Pa : Parts M X.Q X.t (ra M F V g r m s X.b) (rb M F V g r m s X.b) θ' St X.cF
    X.tF W (X.jD (I.dG D₀)) X.TT X.CC) {F₂ : ℝ² → ℝ} (hF : ∀ z ∈ Parts.dom N x Y,
    ∀ i, z ∈ Parts.set M X.Q X.t (ra M F V g r m s X.b) (rb M F V g r m s X.b) X.TT X.CC i →
    HasFDerivAt F₂ (Parts.fD St X.cF X.tF (X.jD (I.dG D₀)) i z) z)
    {C L : ℝ} (hC : 0 ≤ C) (hCH : cH K₀ r Yk c c' K d₀ Tj Cδj N₀ ≤ C)
    (hL : ∀ z, (K + 3) * a₀ * (R.β z / R.A) ≤ L) : HessOK F₂ C L N x Y := by
  have H := X.lines
  have hε := X.small
  have ne : ∀ z ∈ Parts.dom N x Y, ∀ h : Dart N x Y, z ≠ h.s₁ ∧ z ≠ h.s₂ := fun z hz h ↦ ⟨fun e ↦
      hz.2 h.q (by rw [e]; exact h.tr.v.c₁.1), fun e ↦ hz.2 h.q (by rw [e]; exact h.tr.v.c₂.1)⟩
  have b0 : ∀ h : Dart N x Y, 0 ≤ R.β h.s₁ := fun h ↦ (Un.β_pos h).le
  have k0 : ∀ (h : Dart N x Y) z, 0 ≤ kap C h z :=
    fun h z ↦ mul_nonneg (mul_nonneg hC (b0 h)) (le_max_of_le_left (by positivity))
  have key := fun z (hz : z ∈ Parts.dom N x Y) ↦ lp_of_regions' (S :=
      Parts.set M X.Q X.t (ra M F V g r m s X.b) (rb M F V g r m s X.b) X.TT X.CC)
      (k := fun i ↦ kap C (pd i)) (Parts.isOpen_dom M) (fun z hz ↦ by
      obtain ⟨U, hU, -, h1⟩ := Parts.finite_near M X.Q X.t _ _ X.TT X.CC
          (fun h ↦ (H.junction_interior hε h).trans interior_subset) hz.1
      exact ⟨U, hU, h1⟩) (Parts.closed Pa) (fun z hz ↦ Parts.cover H hε Pa hz.1) hF
        (fun z hz i hi ↦ by
      obtain ⟨n1, n2⟩ := ne z hz (pd i)
      obtain ⟨p, hp, h3⟩ := I.region_hess hG hA Un hK₀ hr hl1 ha hd₀ hc hc' c1 c2 c3 hJD i hi n1 n2
      rw [hSt]
      filter_upwards [h3] with y hy hyi
      refine (hy hyi).trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
      rw [kap, div_eq_mul_one_div]
      have := b0 (pd i)
      refine mul_le_mul (by gcongr) ?_ (by positivity) (by positivity)
      rcases hp with rfl | rfl
      exacts [le_max_left _ _, le_max_right _ _]) (fun i z ↦ k0 _ z) (fun z hz i ↦ by
      obtain ⟨n1, n2⟩ := ne z hz (pd i)
      have q : ∀ p : ℝ², z ≠ p → ContinuousAt (fun z ↦ 1 / ‖z - p‖) z :=
        fun p hp ↦ continuousAt_const.div (continuousAt_id.sub continuousAt_const).norm
          (norm_pos_iff.2 (sub_ne_zero.2 hp)).ne'
      exact continuousAt_const.mul ((q _ n1).max (q _ n2))) hz
  refine ⟨fun z hz ↦ ?_, fun z hz ↦ ?_, fun z hz ↦ (key z hz).2⟩
  · obtain ⟨i, hi⟩ := Parts.cover H hε Pa hz.1
    exact (hF z hz i hi).differentiableAt
  · obtain ⟨i, hi, h1⟩ := (key z hz).1
    refine ⟨pd i, (ne z hz _).1, (ne z hz _).2, fun w hw ↦ ?_, h1⟩
    have h2 := hsq_near hG M (pd i) hw
    have h3 := set_near (X := X) hG ha hi
    have h4 := norm_sub_le_norm_sub_add_norm_sub w (pd i).s₁ z
    rw [norm_sub_rev (pd i).s₁ z] at h4
    refine le_trans ?_ (hL (pd i).s₁)
    linarith

end Build

end Dyadic.Dart

end Confinement
