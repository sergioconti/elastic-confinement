/-
Copyright (c) 2026 Sergio Conti, Francesco Maggi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sergio Conti, Francesco Maggi
-/
import Confinement.Regions.Side

/-!
# Thin neighborhoods of the edges

[CM], Section 7.2, "Outside the cuts". `Thin θ s s' z` means that `z` is close to the segment
between the sites `s` and `s'`, with a distance which is small with respect to the distance from
both sites. The tents have this property. In a triangle, two such neighborhoods of different edges
meet at most at a common site (`thin_thin`). Close to one of them there are no other cells,
corridors, and junctions (`Lines.thin_cell`, `Lines.thin_corridor`, `Lines.thin_junction`).
-/

open Set Metric
open scoped RealInnerProductSpace

namespace Confinement

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)

/-- The thin neighborhood of the segment between `s` and `s'`. -/
def Thin (θ : ℝ) (s s' z : ℝ²) : Prop :=
  ∃ b ∈ segment ℝ s s', ‖z - b‖ ≤ θ * ‖z - s‖ ∧ ‖z - b‖ ≤ θ * ‖z - s'‖

lemma Thin.symm {θ : ℝ} {s s' z : ℝ²} (h : Thin θ s s' z) : Thin θ s' s z := by
  obtain ⟨b, h1, h2, h3⟩ := h
  exact ⟨b, by rwa [segment_symm], h3, h2⟩

/-- **Two thin neighborhoods with one common end** meet only there. -/
lemma thin_common {θ c D : ℝ} (hc : 0 < c) (hD : 0 < D)
    (hθ : θ ≤ 1 / 2) (hs : 8 * D ^ 2 * θ ^ 2 < c) {u v v' z : ℝ²} (h1 : ‖v - u‖ ≤ D)
    (h2 : ‖v' - u‖ ≤ D) (h3 : c ≤ ⟪v' - u, v' - v⟫) (h4 : c ≤ ⟪v - u, v - v'⟫) (hz : Thin θ u v z)
    (hz' : Thin θ u v' z) : z = u := by
  obtain ⟨b, hb, b1, -⟩ := hz
  obtain ⟨b', hb', b2, -⟩ := hz'
  rw [segment_eq_image'] at hb hb'
  obtain ⟨t, ⟨t0, -⟩, rfl⟩ := hb
  obtain ⟨t', ⟨t0', -⟩, rfl⟩ := hb'
  dsimp only at b1 b2
  obtain ⟨a, ha⟩ : ∃ a, a = v - u := ⟨_, rfl⟩
  obtain ⟨a', ha'⟩ : ∃ a', a' = v' - u := ⟨_, rfl⟩
  obtain ⟨p, hp⟩ : ∃ p, p = z - u := ⟨_, rfl⟩
  rw [show v' - v = a' - a by rw [ha, ha']; abel, ← ha', inner_sub_right,
    real_inner_self_eq_norm_sq] at h3
  rw [show v - v' = a - a' by rw [ha, ha']; abel, ← ha, inner_sub_right, real_inner_self_eq_norm_sq,
    real_inner_comm] at h4
  rw [← ha] at h1 b1
  rw [← ha'] at h2 b2
  rw [show z - (u + t • a) = p - t • a by rw [hp]; abel, ← hp] at b1
  rw [show z - (u + t' • a') = p - t' • a' by rw [hp]; abel, ← hp] at b2
  by_contra hne
  have p0 : 0 < ‖p‖ := by rw [hp]; exact norm_pos_iff.2 (sub_ne_zero.2 hne)
  have low : ∀ {τ : ℝ} {w : ℝ²}, 0 ≤ τ → ‖w‖ ≤ D → ‖p - τ • w‖ ≤ θ * ‖p‖ → ‖p‖ / (2 * D) ≤ τ :=
    fun {τ w} h0 hw h ↦ by
    have k1 : ‖p‖ ≤ ‖p - τ • w‖ + ‖τ • w‖ := by simpa using norm_add_le (p - τ • w) (τ • w)
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg h0] at k1
    have k2 : θ * ‖p‖ ≤ 1 / 2 * ‖p‖ := by gcongr
    have k3 : τ * ‖w‖ ≤ τ * D := by gcongr
    rw [div_le_iff₀ (by positivity)]
    linarith
  have l1 := low t0 h1 b1
  have l2 := low t0' h2 b2
  have q0 : 0 < ‖p‖ / (2 * D) := by positivity
  -- the distance of the two points
  have k1 : ‖t • a - t' • a'‖ ≤ 2 * θ * ‖p‖ := by
    have : t • a - t' • a' = (p - t' • a') - (p - t • a) := by abel
    rw [this]
    refine (norm_sub_le _ _).trans ?_
    linarith
  have k2 : 2 * (t * t') * c ≤ ‖t • a - t' • a'‖ ^ 2 := by
    rw [norm_sub_sq_real, real_inner_smul_left, real_inner_smul_right, norm_smul, norm_smul,
      Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg t0, abs_of_nonneg t0']
    have k3 : ⟪a, a'⟫ ≤ ‖a‖ * ‖a'‖ - c := by
      rcases le_total ‖a‖ ‖a'‖ with h | h
      · have := mul_le_mul_of_nonneg_left h (norm_nonneg a)
        rw [real_inner_comm] at h4
        linarith
      · have := mul_le_mul_of_nonneg_right h (norm_nonneg a')
        rw [real_inner_comm] at h3
        linarith
    have k4 := mul_le_mul_of_nonneg_left k3 (mul_nonneg t0 t0')
    nlinarith [sq_nonneg (t * ‖a‖ - t' * ‖a'‖)]
  have k3 : ‖p‖ / (2 * D) * (‖p‖ / (2 * D)) ≤ t * t' := mul_le_mul l1 l2 q0.le t0
  have k4 : ‖t • a - t' • a'‖ ^ 2 ≤ (2 * θ * ‖p‖) ^ 2 := by gcongr
  have k5 : 2 * (‖p‖ / (2 * D) * (‖p‖ / (2 * D))) * c ≤ 2 * (t * t') * c := by gcongr
  have e1 : 2 * (‖p‖ / (2 * D) * (‖p‖ / (2 * D))) * c = c * (‖p‖ ^ 2 / (2 * D ^ 2)) := by field_simp
  have e2 : (2 * θ * ‖p‖) ^ 2 = 8 * D ^ 2 * θ ^ 2 * (‖p‖ ^ 2 / (2 * D ^ 2)) := by field_simp; ring
  have k6 : 8 * D ^ 2 * θ ^ 2 * (‖p‖ ^ 2 / (2 * D ^ 2)) < c * (‖p‖ ^ 2 / (2 * D ^ 2)) := by gcongr
  linarith

/-- Adjacent sites are different. -/
lemma sp_ne {N : ℕ} {P : Fin 3 → ℝ²} {t : Fin 3 → ℕ → ℝ} {c : ℝ} (h : Sited c N P t) (l : Fin 3)
    {i : ℕ} (hi : i ≤ N) : sp P t l i ≠ sp P t l (i + 1) := fun e ↦ by
  have k : ∀ i, lam P (l + 2) (sp P t l i) = t l i := fun i ↦ by
    have n : ∀ l : Fin 3, l + 2 ≠ l + 1 ∧ l + 1 ≠ l + 2 := by decide
    rw [sp, lam_line, lam_vertex h.orient, lam_vertex h.orient]
    simp [(n l).2]
  have h1 := h.lt l i hi
  rw [← k i, ← k (i + 1), e] at h1
  exact lt_irrefl _ h1

namespace Dyadic.Dart

variable {a₀ κ K : ℝ} {R : Region} {N : ℕ} {x : Key × ℕ → ℝ} {Y : Coord R.β R.A a₀}

section

variable (M : MeshOK κ K N x Y)

include M

/-- The bound with the size of the triangle. -/
lemma thin_near {q : Fc R.β R.A a₀} {θ : ℝ} (hθ : 0 ≤ θ) {s s' z : ℝ²}
    (hs : s ∈ tri (Y.S q)) (hz : z ∈ tri (Y.S q)) (h : Thin θ s s' z) :
    ∃ b ∈ segment ℝ s s', ‖z - b‖ ≤ K * θ * edgeH (eA q.1) (eB q.1) := by
  obtain ⟨b, h1, h2, -⟩ := h
  refine ⟨b, h1, h2.trans ?_⟩
  have := M.diam q z hz s hs
  rw [dist_eq_norm] at this
  calc _ ≤ θ * (K * edgeH (eA q.1) (eB q.1)) := by gcongr
    _ = _ := by ring

/-- **The thin neighborhoods of two different edges** on the sides of a triangle meet only at a
common site. -/
theorem thin_thin {q : Fc R.β R.A a₀} {l l' : Fin 3} {i i' : ℕ}
    (hi : i ≤ N) (hi' : i' ≤ N) {θ : ℝ} (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1 / 2)
    (hθ : 2 * K ^ 2 * θ ≤ mG κ K) (hθ2 : 8 * K ^ 2 * θ ^ 2 < κ) {z : ℝ²} (hz : z ∈ tri (Y.S q))
    (h1 : Thin θ (sp (Y.S q) (qt N x q) l i) (sp (Y.S q) (qt N x q) l (i + 1)) z)
    (h2 : Thin θ (sp (Y.S q) (qt N x q) l' i') (sp (Y.S q) (qt N x q) l' (i' + 1)) z)
    (hne : ¬ ((sp (Y.S q) (qt N x q) l i = sp (Y.S q) (qt N x q) l' i' ∧ sp (Y.S q) (qt N x q)
    l (i + 1) = sp (Y.S q) (qt N x q) l' (i' + 1)) ∨ (sp (Y.S q) (qt N x q) l i = sp (Y.S q)
    (qt N x q) l' (i' + 1) ∧ sp (Y.S q) (qt N x q) l (i + 1) = sp (Y.S q) (qt N x q) l' i'))) :
    (z = sp (Y.S q) (qt N x q) l i ∨ z = sp (Y.S q) (qt N x q) l (i + 1)) ∧
    (z = sp (Y.S q) (qt N x q) l' i' ∨ z = sp (Y.S q) (qt N x q) l' (i' + 1)) := by
  have hK := M.one_le
  have hκ := M.κ_pos
  have hS := M.sited q
  have hl : 0 < edgeH (eA q.1) (eB q.1) := edgeH_e_pos q.1
  have mem : ∀ l, ∀ i ≤ N + 1, sp (Y.S q) (qt N x q) l i ∈ tri (Y.S q) :=
    fun l i hi ↦ sites_subset hS (sp_mem hS l hi)
  have m0 : 0 < mG κ K := by unfold mG; positivity
  -- a closest site
  obtain ⟨u, hu⟩ : ∃ u, Tied N x Y q 0 z u := by
    obtain ⟨u, hu, hu'⟩ := (sites_finite (N := N) (P := Y.S q) (t := qt N x q)).exists_minimalFor
        (fun v ↦ dist z v) _ ⟨_, sp_mem hS l (by omega : i ≤ N + 1)⟩
    refine ⟨u, hu, fun v hv ↦ ?_⟩
    have h3 : dist z u ≤ dist z v := by
      rcases le_total (dist z v) (dist z u) with h | h
      · exact hu' hv h
      · exact h
    have h4 := pow_le_pow_left₀ dist_nonneg h3 2
    simp only [gap]
    linarith
  obtain ⟨b, hb, b1⟩ := thin_near M hθ0 (mem l i (by omega)) hz h1
  obtain ⟨b', hb', b2⟩ := thin_near M hθ0 (mem l' i' (by omega)) hz h2
  have hθ' : 2 * K * (K * θ) ≤ mG κ K := by rw [← mul_assoc, mul_assoc 2, ← pow_two]; exact hθ
  have e1 := tied_side M hi hb m0 hθ' b1 hu
  have e2 := tied_side M hi' hb' m0 hθ' b2 hu
  -- the two other sites
  have key : ∀ v v', v ∈ sites N (Y.S q) (qt N x q) → v' ∈ sites N (Y.S q) (qt N x q) →
      u ∈ sites N (Y.S q) (qt N x q) → κ * edgeH (eA q.1) (eB q.1) ^ 2 ≤ ⟪v' - u, v' - v⟫ →
      κ * edgeH (eA q.1) (eB q.1) ^ 2 ≤ ⟪v - u, v - v'⟫ → Thin θ u v z → Thin θ u v' z → z = u := by
    intro v v' hv hv' hu a1 a2
    refine thin_common (c := κ * edgeH (eA q.1) (eB q.1) ^ 2) (D := K * edgeH (eA q.1) (eB q.1))
        (by positivity) (by positivity) hθ1 ?_ ?_ ?_ a1 a2
    · have : 0 < edgeH (eA q.1) (eB q.1) ^ 2 := by positivity
      calc _ = 8 * K ^ 2 * θ ^ 2 * edgeH (eA q.1) (eB q.1) ^ 2 := by ring
        _ < _ := by gcongr
    · rw [← dist_eq_norm]; exact M.diam q _ (sites_subset hS hv) _ (sites_subset hS hu)
    · rw [← dist_eq_norm]; exact M.diam q _ (sites_subset hS hv') _ (sites_subset hS hu)
  have s1 := sp_mem hS l (by omega : i ≤ N + 1)
  have s2 := sp_mem hS l (by omega : i + 1 ≤ N + 1)
  have s3 := sp_mem hS l' (by omega : i' ≤ N + 1)
  have s4 := sp_mem hS l' (by omega : i' + 1 ≤ N + 1)
  have n1 := sp_ne hS l hi
  have n2 := sp_ne hS l' hi'
  suffices h : z = u by
    rw [h]
    exact ⟨e1, e2⟩
  push Not at hne
  obtain ⟨ne1, ne2⟩ := hne
  rcases e1 with e1 | e1 <;> rcases e2 with e2 | e2
  · have n3 := ne1 (e1.symm.trans e2)
    refine key _ _ s2 s4 hu.1 ?_ ?_ (e1 ▸ h1) (e2 ▸ h2)
    · rw [e1]; exact hS.inner_ge hi s4 (fun h ↦ n2 (by rw [← e2, e1, h])) n3.symm
    · rw [e2]; exact hS.inner_ge hi' s2 (fun h ↦ n1 (by rw [← e1, e2, h])) n3
  · have n3 := ne2 (e1.symm.trans e2)
    refine key _ _ s2 s3 hu.1 ?_ ?_ (e1 ▸ h1) (e2 ▸ h2.symm)
    · rw [e1]; exact hS.inner_ge hi s3 (fun h ↦ n2 (by rw [← e2, e1, h])) n3.symm
    · rw [e2, real_inner_comm]
      have := hS.inner_ge hi' s2 n3 (fun h ↦ n1 (by rw [← e1, e2, h]))
      exact this
  · have n3 : sp (Y.S q) (qt N x q) l i ≠ sp (Y.S q) (qt N x q) l' (i' + 1) :=
      fun h ↦ ne2 h (e1.symm.trans e2)
    refine key _ _ s1 s4 hu.1 ?_ ?_ (e1 ▸ h1.symm) (e2 ▸ h2)
    · rw [e1, real_inner_comm]; exact hS.inner_ge hi s4 n3.symm (fun h ↦ n2 (by rw [← e2, e1, h]))
    · rw [e2]; exact hS.inner_ge hi' s1 (fun h ↦ n1 (by rw [← e1, e2, h])) n3
  · have n3 : sp (Y.S q) (qt N x q) l i ≠ sp (Y.S q) (qt N x q) l' i' :=
      fun h ↦ ne1 h (e1.symm.trans e2)
    refine key _ _ s1 s3 hu.1 ?_ ?_ (e1 ▸ h1.symm) (e2 ▸ h2.symm)
    · rw [e1, real_inner_comm]; exact hS.inner_ge hi s3 n3.symm (fun h ↦ n2 (by rw [← e2, e1, h]))
    · rw [e2, real_inner_comm]; exact hS.inner_ge hi' s1 n3 (fun h ↦ n1 (by rw [← e1, e2, h]))

end

section

variable {M : MeshOK κ K N x Y} {ε : ℝ} {Q t na nb : Dart N x Y → ℝ²} {L : Dart N x Y → ℝ}
  (H : Lines M ε Q t na nb L) (hε : Small κ K ε) {q : Fc R.β R.A a₀} {l : Fin 3} {i : ℕ}
  (hi : i ≤ N) {z : ℝ²} {θ : ℝ} (hθ0 : 0 ≤ θ) (hθ : 2 * K ^ 2 * θ ≤ mG κ K) (hz : z ∈ tri (Y.S q))
  (h : Thin θ (sp (Y.S q) (qt N x q) l i) (sp (Y.S q) (qt N x q) l (i + 1)) z)

include H hε hi hθ0 hθ hz h

/-- The cells, the corridors and the junctions which meet a thin neighborhood. -/
theorem Lines.thin_cell {s : ℝ²} (hs : s ∈ sites N (Y.S q) (qt N x q)) (h1 : z ∈ cell Q na nb q s) :
    s = sp (Y.S q) (qt N x q) l i ∨ s = sp (Y.S q) (qt N x q) l (i + 1) := by
  obtain ⟨b, hb, b1⟩ :=
    thin_near M hθ0 (sites_subset (M.sited q) (sp_mem (M.sited q) l (by omega))) hz h
  exact H.side_cell hε hi hb (by rw [← mul_assoc, mul_assoc 2, ← pow_two]; exact hθ) b1 hs h1

theorem Lines.thin_corridor {h' : Dart N x Y} (hq : h'.q = q) (h1 : z ∈ corridor M Q t na nb h') :
    (h'.s₁ = sp (Y.S q) (qt N x q) l i ∧ h'.s₂ = sp (Y.S q) (qt N x q) l (i + 1)) ∨
      (h'.s₁ = sp (Y.S q) (qt N x q) l (i + 1) ∧ h'.s₂ = sp (Y.S q) (qt N x q) l i) := by
  obtain ⟨b, hb, b1⟩ :=
    thin_near M hθ0 (sites_subset (M.sited q) (sp_mem (M.sited q) l (by omega))) hz h
  exact H.side_corridor hε hi hb (by rw [← mul_assoc, mul_assoc 2, ← pow_two]; exact hθ) b1 hq h1

theorem Lines.thin_junction {h' : Dart N x Y} (hq : h'.q = q) : z ∉ junction Q t h' := by
  obtain ⟨b, hb, b1⟩ :=
    thin_near M hθ0 (sites_subset (M.sited q) (sp_mem (M.sited q) l (by omega))) hz h
  exact H.side_junction hε hi hb (by rw [← mul_assoc, mul_assoc 2, ← pow_two]; exact hθ) b1 hq

end

end Dyadic.Dart

end Confinement
