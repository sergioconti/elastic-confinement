/-
Copyright (c) 2026 Sergio Conti, Francesco Maggi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sergio Conti, Francesco Maggi
-/
import Confinement.Regions.Cover

/-!
# The regions close to a side of the triangle

[CM], Section 7.2, "Outside the cuts". Close to an interval between two adjacent sites on a side of
the affine triangle only the cells of these two sites and the corridor of this edge are present
(`Lines.side_cell`, `Lines.side_corridor`, `Lines.side_junction`). The tents are contained in such
neighborhoods. In particular the junctions are in the interior of their triangles
(`Lines.junction_interior`), so that junctions of different triangles are disjoint.
-/

open Set Metric
open scoped RealInnerProductSpace

namespace Confinement

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)

open GFrame (inner_two)

/-- On the interval between two adjacent sites all other sites are further away than the closer one
of the two. -/
lemma side_far {N : ℕ} {P : Fin 3 → ℝ²} {t : Fin 3 → ℕ → ℝ} {c D : ℝ}
    (h : Sited c N P t) (hD : ∀ x ∈ tri P, ∀ y ∈ tri P, dist x y ≤ D) (hD0 : 0 < D)
    {l : Fin 3} {i : ℕ} (hi : i ≤ N) {b : ℝ²} (hb : b ∈ segment ℝ (sp P t l i) (sp P t l (i + 1))) :
    ∃ s, (s = sp P t l i ∨ s = sp P t l (i + 1)) ∧
    ∀ v ∈ sites N P t, v ≠ sp P t l i → v ≠ sp P t l (i + 1) → min ((c / D) ^ 2) c ≤ gap s v b := by
  have m1 := sp_mem h l (by omega : i ≤ N + 1)
  have m2 := sp_mem h l (by omega : i + 1 ≤ N + 1)
  have key : ∀ {s s' v : ℝ²} {τ : ℝ}, s ∈ sites N P t → v ∈ sites N P t → v ≠ s →
      c ≤ ⟪v - s, v - s'⟫ → 0 ≤ τ → τ ≤ 1 / 2 → min ((c / D) ^ 2) c ≤ gap s v (s + τ • (s' - s)) :=
    fun {s s' v τ} hs hv hvs h1 h0 hτ ↦ by
    have h2 := h.dist_ge hD hD0 hs hv hvs.symm
    have e : gap s v (s + τ • (s' - s)) = (1 - 2 * τ) * dist s v ^ 2 + 2 * τ * ⟪v - s, v - s'⟫ := by
      simp only [gap, dist_sq_two, inner_two, PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply,
        smul_eq_mul]
      ring
    rw [e]
    have h3 := mul_le_mul_of_nonneg_left ((min_le_left ((c / D) ^ 2) c).trans h2)
        (by linarith : 0 ≤ 1 - 2 * τ)
    have h4 :=
      mul_le_mul_of_nonneg_left ((min_le_right ((c / D) ^ 2) c).trans h1) (by linarith : 0 ≤ 2 * τ)
    linarith
  rw [segment_eq_image'] at hb
  obtain ⟨τ, ⟨h0, h1⟩, rfl⟩ := hb
  dsimp only
  rcases le_total τ (1 / 2) with hτ | hτ
  · exact ⟨_, .inl rfl, fun v hv n1 n2 ↦ key m1 hv n1 (h.inner_ge hi hv n1 n2) h0 hτ⟩
  · refine ⟨_, .inr rfl, fun v hv n1 n2 ↦ ?_⟩
    have h2 := h.inner_ge hi hv n1 n2
    rw [real_inner_comm] at h2
    have h3 := key m2 hv n2 h2 (by linarith : 0 ≤ 1 - τ) (by linarith)
    convert h3 using 2
    module

namespace Dyadic.Dart

variable {a₀ κ K : ℝ} {R : Region} {N : ℕ} {x : Key × ℕ → ℝ} {Y : Coord R.β R.A a₀}

section

variable (M : MeshOK κ K N x Y)

include M

/-- **Close to a side** only the two adjacent sites are almost closest. -/
theorem tied_side {q : Fc R.β R.A a₀} {l : Fin 3} {i : ℕ} (hi : i ≤ N) {b z u : ℝ²}
    (hb : b ∈ segment ℝ (sp (Y.S q) (qt N x q) l i) (sp (Y.S q) (qt N x q) l (i + 1)))
    {θ η : ℝ} (hη : η < mG κ K) (hθ : 2 * K * θ ≤ mG κ K)
    (hz : ‖z - b‖ ≤ θ * edgeH (eA q.1) (eB q.1)) (hu : Tied N x Y q η z u) :
    u = sp (Y.S q) (qt N x q) l i ∨ u = sp (Y.S q) (qt N x q) l (i + 1) := by
  by_contra! hne
  have hK := M.one_le
  have hκ := M.κ_pos
  obtain ⟨e, he⟩ : ∃ e, e = edgeH (eA q.1) (eB q.1) := ⟨_, rfl⟩
  have hl : 0 < e := he ▸ edgeH_e_pos q.1
  have hS := M.sited q
  have hD := M.diam q
  obtain ⟨hu1, hu2⟩ := hu
  rw [← he] at hS hD hz hu2
  obtain ⟨s, hs, H⟩ := side_far hS hD (by positivity) hi hb
  have hs' : s ∈ sites N (Y.S q) (qt N x q) := by
    rcases hs with rfl | rfl
    · exact sp_mem hS l (by omega)
    · exact sp_mem hS l (by omega)
  have h1 := H u hu1 hne.1 hne.2
  have h2 := hu2 s hs'
  have h3 := gap_add s u b (z - b)
  rw [add_sub_cancel] at h3
  have h4 : ⟪z - b, u - s⟫ ≤ θ * e * (K * e) := by
    refine (real_inner_le_norm _ _).trans ?_
    have : ‖u - s‖ ≤ K * e := by
      rw [← dist_eq_norm]
      exact hD _ (sites_subset hS hu1) _ (sites_subset hS hs')
    exact mul_le_mul hz this (norm_nonneg _) ((norm_nonneg _).trans hz)
  have h5 : 2 * mG κ K * e ^ 2 ≤ min ((κ * e ^ 2 / (K * e)) ^ 2) (κ * e ^ 2) := by
    have hk := kap_q M q
    have b2 : κ / K ^ 2 ≤ 1 := (div_le_one (by positivity)).2 hk
    refine le_min ?_ ?_
    · have e1 : 2 * mG κ K * e ^ 2 = (κ * e ^ 2 / (K * e)) ^ 2 * (κ / K ^ 2) * (1 / 4) := by
        rw [mG]
        field_simp
        ring
      rw [e1]
      have : (κ * e ^ 2 / (K * e)) ^ 2 * (κ / K ^ 2) ≤ (κ * e ^ 2 / (K * e)) ^ 2 :=
        mul_le_of_le_one_right (by positivity) b2
      have : 0 ≤ (κ * e ^ 2 / (K * e)) ^ 2 * (κ / K ^ 2) := by positivity
      linarith
    · have e1 : 2 * mG κ K * e ^ 2 = κ * e ^ 2 * ((κ / K ^ 2) * (κ / K ^ 2)) * (1 / 4) := by
        rw [mG]
        field_simp
        ring
      rw [e1]
      have b3 : κ / K ^ 2 * (κ / K ^ 2) ≤ 1 := (mul_le_of_le_one_right (by positivity) b2).trans b2
      have : κ * e ^ 2 * ((κ / K ^ 2) * (κ / K ^ 2)) ≤ κ * e ^ 2 :=
        mul_le_of_le_one_right (by positivity) b3
      have : 0 ≤ κ * e ^ 2 * ((κ / K ^ 2) * (κ / K ^ 2)) := by positivity
      linarith
  have h6 : gap u s z = -gap s u z := by
    simp only [gap]
    ring
  have he2 : 0 < e ^ 2 := by positivity
  have h7 : η * e ^ 2 < mG κ K * e ^ 2 := by gcongr
  have h8 : 2 * K * θ * e ^ 2 ≤ mG κ K * e ^ 2 := by gcongr
  linarith

/-- Close to a circumcenter the three sites are almost closest. -/
lemma tied_of_center {h : Dart N x Y} {z u : ℝ²} {θ : ℝ} (hz : ‖z - h.z‖ ≤ θ * h.len)
    (hu : IsSite h u) : Tied N x Y h.q (2 * K * θ) z u := by
  obtain ⟨e, he, rfl⟩ := exists_tri hu
  obtain ⟨q1, q2, q3⟩ := tri_q he
  rw [← q1]
  refine ⟨e.tr.v.c₁.1, fun v hv ↦ ?_⟩
  have a1 := (closest_iff e.tr.v.c₁.1).1 e.tr.v.c₁ v hv
  have a2 := gap_add e.s₁ v e.z (z - e.z)
  rw [add_sub_cancel] at a2
  have a3 : ⟪z - e.z, v - e.s₁⟫ ≤ θ * e.len * (K * e.len) := by
    refine (real_inner_le_norm _ _).trans ?_
    have a4 : ‖v - e.s₁‖ ≤ K * e.len := by
      rw [← dist_eq_norm]
      exact M.diam e.q _ (sites_subset (M.sited _) hv) _ (mem_T₁ e M)
    have a5 : ‖z - e.z‖ ≤ θ * e.len := by rwa [q2, q3]
    exact mul_le_mul a5 a4 (norm_nonneg _) ((norm_nonneg _).trans a5)
  change -(2 * K * θ * e.len ^ 2) ≤ _
  linarith

/-- Points close to a circumcenter are not on a side. -/
lemma center_side {h : Dart N x Y} {l : Fin 3} {i : ℕ} (hi : i ≤ N) {b z : ℝ²}
    (hb : b ∈ segment ℝ (sp (Y.S h.q) (qt N x h.q) l i) (sp (Y.S h.q) (qt N x h.q) l (i + 1)))
    {θ θ' : ℝ} (hθ : 2 * K * θ ≤ mG κ K) (hθ' : 2 * K * θ' < mG κ K) (h1 : ‖z - b‖ ≤ θ * h.len)
    (h2 : ‖z - h.z‖ ≤ θ' * h.len) : False := by
  have k := fun u hu ↦ tied_side M hi hb hθ' hθ h1 (tied_of_center M (u := u) h2 hu)
  have n1 := h.tr.v.n₁₂
  have n2 := h.tr.v.n₁₃
  have n3 := h.tr.v.n₂₃
  rcases k _ (.inl rfl) with a | a <;> rcases k _ (.inr (.inl rfl)) with b | b <;>
    rcases k _ (.inr (.inr rfl)) with c | c <;> simp_all

/-- **The circumcenters are at a definite distance from the boundary.** -/
theorem center_ball (h : Dart N x Y) {θ : ℝ}
    (hθ : 2 * K * θ < mG κ K) : closedBall h.z (θ * h.len) ⊆ interior (tri (Y.S h.q)) := by
  have hl := h.len_pos
  rcases lt_or_ge θ 0 with h0 | h0
  · rw [closedBall_eq_empty.2 (mul_neg_of_neg_of_pos h0 hl)]
    exact empty_subset _
  have hS := M.sited h.q
  have hcl : IsClosed (tri (Y.S h.q)) := ((finite_range _).isCompact_convexHull ℝ).isClosed
  -- no point of the ball is on the boundary
  have key : ∀ z ∈ closedBall h.z (θ * h.len), z ∈ tri (Y.S h.q) → z ∈ interior (tri (Y.S h.q)) :=
    fun z hz hzt ↦ by
    rw [mem_closedBall, dist_eq_norm] at hz
    have hpos : ∀ l, 0 < lam (Y.S h.q) l z := fun l ↦ by
      refine lt_of_le_of_ne ((mem_tri_iff hS.orient).1 hzt l) fun hl0 ↦ ?_
      obtain ⟨i, hi, hs⟩ := exists_interval hS hzt hl0.symm
      exact center_side M hi hs (θ := 0) (by rw [mul_zero]; exact (mG_le M h).1.le) hθ (by simp) hz
    have hop : IsOpen {w : ℝ² | ∀ l, 0 < lam (Y.S h.q) l w} := by
      rw [ofPred_forall]
      exact isOpen_iInter_of_finite fun l ↦ isOpen_lt continuous_const (continuous_lam _ l)
    exact interior_maximal (fun w hw ↦ (mem_tri_iff hS.orient).2 fun l ↦ (hw l).le) hop hpos
  have hc : IsPreconnected (closedBall h.z (θ * h.len)) := (convex_closedBall _ _).isPreconnected
  refine hc.subset_left_of_subset_union isOpen_interior hcl.isOpen_compl ?_ (fun z hz ↦ ?_)
    ⟨h.z, mem_closedBall_self (by positivity), ?_⟩
  · exact disjoint_compl_right.mono_left interior_subset
  · by_cases hzt : z ∈ tri (Y.S h.q)
    · exact .inl (key z hz hzt)
    · exact .inr hzt
  · exact key _ (mem_closedBall_self (by positivity)) h.tr.v.mem

end

section

variable {M : MeshOK κ K N x Y} {ε : ℝ} {Q t na nb : Dart N x Y → ℝ²} {L : Dart N x Y → ℝ}
  (H : Lines M ε Q t na nb L) (hε : Small κ K ε)

include H hε

lemma Lines.small_ball : 2 * K * ε < mG κ K := by
  have hK := M.one_le
  have h1 : 2 * K * ε ≤ 100 * K ^ 2 * ε := by
    refine mul_le_mul_of_nonneg_right ?_ H.ε_nonneg
    nlinarith
  exact h1.trans_lt hε.far

/-- **The junctions are in the interior of their triangles.** -/
theorem Lines.junction_interior (h : Dart N x Y) : junction Q t h ⊆ interior (tri (Y.S h.q)) :=
  fun z hz ↦ by
  refine center_ball M h (H.small_ball hε) ?_
  rw [mem_closedBall, dist_eq_norm]
  exact H.junction_near hε hz

/-- **Two junctions** are disjoint, also in different triangles. -/
theorem Lines.junctions_disjoint {h h' : Dart N x Y} {z : ℝ²} (h1 : z ∈ junction Q t h)
    (h2 : z ∈ junction Q t h') : Tri h h' := by
  by_cases hq : h'.q = h.q
  · exact H.junction_junction hε hq h1 h2
  exfalso
  have k1 := H.junction_interior hε h h1
  have k2 := H.junction_interior hε h' h2
  have hS := M.sited h.q
  refine Y.no_common M.hA M.ha M.ha' M.hβ (Ne.symm hq) (z := z) (fun l ↦ ?_) (interior_subset k2)
  refine lt_of_le_of_ne ((mem_tri_iff hS.orient).1 (interior_subset k1) l) fun hl ↦ ?_
  obtain ⟨i, hi, hs⟩ := exists_interval hS (interior_subset k1) hl.symm
  exact center_side M hi hs (θ := 0) (by rw [mul_zero]; exact (mG_le M h).1.le) (H.small_ball hε)
      (by simp) (H.junction_near hε h1)

variable {q : Fc R.β R.A a₀} {l : Fin 3} {i : ℕ} (hi : i ≤ N) {b z : ℝ²}
  (hb : b ∈ segment ℝ (sp (Y.S q) (qt N x q) l i) (sp (Y.S q) (qt N x q) l (i + 1))) {θ : ℝ}
  (hθ : 2 * K * θ ≤ mG κ K) (hz : ‖z - b‖ ≤ θ * edgeH (eA q.1) (eB q.1))

include hi hb hθ hz

/-- Close to a side there are only the cells of the two adjacent sites. -/
theorem Lines.side_cell {s : ℝ²} (hs : s ∈ sites N (Y.S q) (qt N x q)) (h1 : z ∈ cell Q na nb q s) :
    s = sp (Y.S q) (qt N x q) l i ∨ s = sp (Y.S q) (qt N x q) l (i + 1) :=
  tied_side M hi hb hε.tied hθ hz (H.tied_cell hε.one hs h1)

/-- Close to a side there is only the corridor of the edge between the two adjacent sites. -/
theorem Lines.side_corridor {h : Dart N x Y} (hq : h.q = q) (h1 : z ∈ corridor M Q t na nb h) :
    (h.s₁ = sp (Y.S q) (qt N x q) l i ∧ h.s₂ = sp (Y.S q) (qt N x q) l (i + 1)) ∨
      (h.s₁ = sp (Y.S q) (qt N x q) l (i + 1) ∧ h.s₂ = sp (Y.S q) (qt N x q) l i) := by
  subst hq
  obtain ⟨t1, t2⟩ := H.tied_corridor hε.one h1
  have n := h.tr.v.n₁₂
  rcases tied_side M hi hb hε.tied hθ hz t1 with a | a <;>
    rcases tied_side M hi hb hε.tied hθ hz t2 with b | b
  · exact absurd (a.trans b.symm) n
  · exact .inl ⟨a, b⟩
  · exact .inr ⟨a, b⟩
  · exact absurd (a.trans b.symm) n

/-- Close to a side there are no junctions. -/
theorem Lines.side_junction {h : Dart N x Y} (hq : h.q = q) : z ∉ junction Q t h := fun h1 ↦ by
  subst hq
  exact center_side M hi hb hθ (H.small_ball hε) hz (H.junction_near hε h1)

end

/-! ### The regions are closed -/

section

variable (M : MeshOK κ K N x Y) (Q t na nb : Dart N x Y → ℝ²)

lemma continuous_la (h : Dart N x Y) :
    Continuous (la Q na h) ∧ Continuous (lb Q nb h) ∧ Continuous (lh Q t h) := by
  unfold la lb lh
  exact ⟨by fun_prop, by fun_prop, by fun_prop⟩

lemma isClosed_tri (q : Fc R.β R.A a₀) : IsClosed (tri (Y.S q)) :=
  ((finite_range _).isCompact_convexHull ℝ).isClosed

lemma isClosed_junction (h : Dart N x Y) : IsClosed (junction Q t h) := by
  have k :=
    fun h ↦ isClosed_le continuous_const (continuous_la Q t t t h).2.2 (f := fun _ ↦ (0 : ℝ))
  exact (k h).inter ((k h.nxt).inter (k h.nxt.nxt))

lemma isClosed_corridor (h : Dart N x Y) : IsClosed (corridor M Q t na nb h) := by
  obtain ⟨k1, k2, k3⟩ := continuous_la Q t na nb h
  change IsClosed (tri (Y.S h.q) ∩ ({z | 0 ≤ la Q na h z} ∩ ({z | lb Q nb h z ≤ 0} ∩
    ({z | lh Q t h z ≤ 0} ∩ {z | (h.op M).q = h.q → lh Q t (h.op M) z ≤ 0}))))
  refine (isClosed_tri h.q).inter ((isClosed_le continuous_const k1).inter
    ((isClosed_le k2 continuous_const).inter ((isClosed_le k3 continuous_const).inter ?_)))
  exact isClosed_imp isOpen_const (isClosed_le (continuous_la Q t na nb (h.op M)).2.2
    continuous_const)

lemma isClosed_cell (q : Fc R.β R.A a₀) (s : ℝ²) : IsClosed (cell Q na nb q s) := by
  change IsClosed (tri (Y.S q) ∩
    {z | ∀ h : Dart N x Y, h.q = q → (h.s₁ = s → la Q na h z ≤ 0) ∧ (h.s₂ = s → 0 ≤ lb Q nb h z)})
  refine (isClosed_tri q).inter ?_
  simp only [ofPred_forall, ofPred_and]
  refine isClosed_iInter fun h ↦ isClosed_iInter fun _ ↦ ?_
  obtain ⟨k1, k2, -⟩ := continuous_la Q na na nb h
  exact (isClosed_iInter fun _ ↦ isClosed_le k1 continuous_const).inter
    (isClosed_iInter fun _ ↦ isClosed_le continuous_const k2)

end

end Dyadic.Dart

end Confinement
