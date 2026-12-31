/-
Copyright (c) 2026 Sergio Conti, Francesco Maggi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sergio Conti, Francesco Maggi
-/
import Confinement.Regions.Glue

/-!
# The position of the tents

[CM], Section 7.2, "Outside the cuts". A thin neighborhood of a genuine edge is contained in the
union of the two affine triangles of the edge (`thin_tri`). Indeed, each of them contains the
triangle with vertices at the two sites and at the circumcenter, and the circumcenter has a definite
distance from the edge (`apex`). Therefore the new sets in the tents are contained in the domain.
-/

open Set Metric Filter Topology
open scoped RealInnerProductSpace

namespace Confinement

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)

open GFrame (J inner_two)

/-- The slope of a thin neighborhood, in coordinates. -/
lemma thin_coord {x y u θ : ℝ} (hu0 : 0 ≤ u) (h0 : 0 ≤ θ) (h1 : θ ≤ 1 / 2)
    (h : (x - u) ^ 2 + y ^ 2 ≤ θ ^ 2 * (x ^ 2 + y ^ 2)) : 0 ≤ x ∧ |y| ≤ 2 * θ * x := by
  have h2 : θ ^ 2 ≤ 1 / 4 := by nlinarith
  have h3 : θ ^ 2 * y ^ 2 ≤ 1 / 4 * y ^ 2 := by gcongr
  rcases le_or_gt 0 x with hx | hx
  · refine ⟨hx,
      abs_le_of_sq_le_sq (by nlinarith [sq_nonneg (x - u), sq_nonneg (θ * x)]) (by positivity)⟩
  · exfalso
    have h4 : x ^ 2 ≤ (x - u) ^ 2 := by nlinarith
    have h5 : θ ^ 2 * x ^ 2 ≤ 1 / 4 * x ^ 2 := by gcongr
    nlinarith [sq_pos_of_neg hx, sq_nonneg y]

namespace Dyadic.Dart

variable {a₀ κ K : ℝ} {R : Region} {N : ℕ} {x : Key × ℕ → ℝ} {Y : Coord R.β R.A a₀}

lemma eu_comb₃ (m : Dart N x Y → ℝ) (e : Dart N x Y) (z w v : ℝ²) (a b c : ℝ) (h : a + b + c = 1) :
    eu m e (a • z + b • w + c • v) = a • eu m e z + b • eu m e w + c • eu m e v := by
  have h1 : a • z + b • w + c • v - e.cut m =
      a • (z - e.cut m) + b • (w - e.cut m) + c • (v - e.cut m) := by
    obtain rfl : c = 1 - a - b := by linarith
    module
  ext i
  revert i
  refine Fin.forall_fin_two.2 ⟨?_, ?_⟩ <;>
  · simp only [eu, fr, PiLp.smul_apply, PiLp.add_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one, smul_eq_mul]
    rw [h1, inner_add_right, inner_add_right, real_inner_smul_right, real_inner_smul_right,
      real_inner_smul_right]
    ring

lemma eu_comb (m : Dart N x Y → ℝ) (e : Dart N x Y) (z w : ℝ²) (a b : ℝ)
    (h : a + b = 1) : eu m e (a • z + b • w) = a • eu m e z + b • eu m e w := by
  simpa using eu_comb₃ m e z w 0 a b 0 (by rw [h, add_zero])

variable (M : MeshOK κ K N x Y)

include M

lemma eu_inj (m : Dart N x Y → ℝ) (e : Dart N x Y) {z w : ℝ²}
    (h : eu m e z = eu m e w) : z = w := by
  have := eu_dist M (m := m) e z w
  rw [h, sub_self, norm_zero, mul_zero] at this
  exact sub_eq_zero.1 (norm_eq_zero.1 this)

lemma Side.facts {e h : Dart N x Y} {ν : ℝ} (hS : Side M e h ν) : e.s₁ ∈ tri (Y.S h.q) ∧
    e.s₂ ∈ tri (Y.S h.q) ∧ ‖e.vec‖ ≤ K * h.len ∧ ‖h.z - e.s₁‖ = ‖h.z - e.s₂‖ := by
  have t2 : h.s₂ ∈ tri (Y.S h.q) := sites_subset (M.sited _) h.tr.v.c₂.1
  have h1 : ‖h.z - h.s₁‖ = ‖h.z - h.s₂‖ := by
    rw [← dist_eq_norm, ← dist_eq_norm]
    exact le_antisymm (h.tr.v.c₁.2 _ h.tr.v.c₂.1) (h.tr.v.c₂.2 _ h.tr.v.c₁.1)
  have h2 := h.edge_le M
  rcases hS with ⟨-, rfl⟩ | ⟨-, rfl⟩
  · exact ⟨mem_T₁ _ M, t2, h2, h1⟩
  · obtain ⟨o1, o2, -⟩ := e.op_spec M
    rw [o1, o2] at h2 h1
    rw [o2] at t2
    refine ⟨t2, o1 ▸ mem_T₁ _ M, ?_, h1.symm⟩
    rw [vec, norm_sub_rev]
    exact h2

/-- **The circumcenter**, in the units of the edge. -/
theorem apex {e h : Dart N x Y} {ν : ℝ} (hne : (e.op M).q ≠ e.q)
    (hS : Side M e h ν) {θ : ℝ} (hθ : 2 * K ^ 2 * θ ≤ mG κ K) :
    eu (fun _ ↦ 0) e h.z 0 = 0 ∧ θ ≤ ν * eu (fun _ ↦ 0) e h.z 1 := by
  obtain ⟨-, -, f3, f4⟩ := Side.facts M hS
  obtain ⟨v0, -, -⟩ := e.dir_spec M
  obtain ⟨s1, s2⟩ := eu_sites M (m := fun _ ↦ 0) e
  have hK := M.one_le
  have hl := h.len_pos
  have p0 : eu (fun _ ↦ 0) e h.z 0 = 0 := by
    rw [eu_dist M (m := fun _ ↦ 0) e h.z e.s₁, eu_dist M (m := fun _ ↦ 0) e h.z e.s₂, s1, s2] at f4
    have h1 := congrArg (· ^ 2) (mul_left_cancel₀ v0.ne' f4)
    simp only [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, Real.norm_eq_abs, sq_abs,
      PiLp.sub_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one] at h1
    linarith
  have hsg := side_sign M (m := fun _ ↦ 0) e hne hS h.tr.v.mem
  refine ⟨p0, ?_⟩
  by_contra! hlt
  -- the midpoint of the edge
  have hcut : e.cut (fun _ ↦ 0) ∈ segment ℝ e.s₁ e.s₂ :=
    ⟨1 / 2, 1 / 2, by norm_num, by norm_num, by norm_num, by rw [cut, cutPt, vec]; module⟩
  obtain ⟨l, i, hi, -, a2⟩ :=
    side_thin M hne hS (θ := 0) (z := e.cut fun _ ↦ 0) ⟨_, hcut, by simp, by simp⟩
  have hb : e.cut (fun _ ↦ 0) ∈
      segment ℝ (sp (Y.S h.q) (qt N x h.q) l i) (sp (Y.S h.q) (qt N x h.q) l (i + 1)) := by
    rcases a2 with ⟨a, a'⟩ | ⟨a, a'⟩
    · rwa [← a, ← a']
    · rw [segment_symm]
      rwa [← a, ← a']
  have hν : |ν| = 1 := by rcases hS with ⟨h, -⟩ | ⟨h, -⟩ <;> simp [h]
  have h2 : ‖h.z - e.cut fun _ ↦ 0‖ = ‖e.vec‖ * |eu (fun _ ↦ 0) e h.z 1| := by
    rw [eu_dist M (m := fun _ ↦ 0) e, eu_cut, sub_zero,
        EuclideanSpace.norm_eq (eu (fun _ ↦ 0) e h.z), Fin.sum_univ_two, p0]
    simp [Real.sqrt_sq_eq_abs]
  have h3 : |eu (fun _ ↦ 0) e h.z 1| = ν * eu (fun _ ↦ 0) e h.z 1 := by
    rw [← abs_of_nonneg hsg, abs_mul, hν, one_mul]
  obtain ⟨η, hη⟩ : ∃ η, η = ν * eu (fun _ ↦ 0) e h.z 1 := ⟨_, rfl⟩
  rw [h3, ← hη] at h2
  rw [← hη] at hsg hlt
  refine center_side M hi hb (θ := 0) (θ' := K * η) (by rw [mul_zero]; exact (mG_le M h).1.le) ?_
      (z := e.cut fun _ ↦ 0) (by simp) ?_
  · calc _ = 2 * K ^ 2 * η := by ring
      _ < 2 * K ^ 2 * θ := by gcongr
      _ ≤ _ := hθ
  · rw [norm_sub_rev, h2]
    calc _ ≤ K * h.len * η := by gcongr
      _ = _ := by ring

/-- **A thin neighborhood of an edge is contained in the two triangles.** -/
theorem thin_tri {e : Dart N x Y} (hne : (e.op M).q ≠ e.q) {θ : ℝ} (h0 : 0 ≤ θ)
    (h1 : θ ≤ 1 / 2) (hθ : 2 * K ^ 2 * θ ≤ mG κ K) {z : ℝ²} (hz : Thin θ e.s₁ e.s₂ z) :
    z ∈ tri (Y.S e.q) ∨ z ∈ tri (Y.S (e.op M).q) := by
  obtain ⟨s1, s2⟩ := eu_sites M (m := fun _ ↦ 0) e
  obtain ⟨v0, -, -⟩ := e.dir_spec M
  -- one of the two sides
  have key : ∀ (h : Dart N x Y) (ν : ℝ), Side M e h ν → (ν = 1 ∨ ν = -1) →
      0 ≤ ν * eu (fun _ ↦ 0) e z 1 → z ∈ tri (Y.S h.q) := fun h ν hS hν hy ↦ by
    obtain ⟨f1, f2, -, -⟩ := Side.facts M hS
    obtain ⟨p0, p1⟩ := apex M hne hS hθ
    obtain ⟨b, ⟨a, u, ha, hu, hau, rfl⟩, b1, b2⟩ := hz
    obtain ⟨X, hX⟩ : ∃ X, X = eu (fun _ ↦ 0) e z 0 := ⟨_, rfl⟩
    obtain ⟨T, hT⟩ : ∃ T, T = eu (fun _ ↦ 0) e z 1 := ⟨_, rfl⟩
    obtain ⟨η, hη⟩ : ∃ η, η = eu (fun _ ↦ 0) e h.z 1 := ⟨_, rfl⟩
    rw [← hT] at hy
    rw [← hη] at p1
    have k : ∀ s, ‖z - (a • e.s₁ + u • e.s₂)‖ ≤ θ * ‖z - s‖ → ‖eu (fun _ ↦ 0) e z - eu (fun _ ↦ 0)
        e (a • e.s₁ + u • e.s₂)‖ ^ 2 ≤ θ ^ 2 * ‖eu (fun _ ↦ 0) e z - eu (fun _ ↦ 0) e s‖ ^ 2 :=
      fun s hs ↦ by
      rw [eu_dist M (m := fun _ ↦ 0) e z, eu_dist M (m := fun _ ↦ 0) e z s, mul_left_comm] at hs
      rw [← mul_pow]
      exact pow_le_pow_left₀ (norm_nonneg _) (le_of_mul_le_mul_left hs v0) 2
    have k1 := k _ b1
    have k2 := k _ b2
    rw [eu_comb _ _ _ _ _ _ hau, s1, s2] at k1 k2
    simp only [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, Real.norm_eq_abs, sq_abs,
      PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_fin_one, ← hX, ← hT] at k1 k2
    obtain rfl : a = 1 - u := by linarith
    obtain ⟨x1, c1⟩ : 0 ≤ X + 1 / 2 ∧ |T| ≤ 2 * θ * (X + 1 / 2) :=
      thin_coord hu h0 h1 (by ring_nf at k1 ⊢; linarith)
    obtain ⟨x2, c2⟩ : 0 ≤ 1 / 2 - X ∧ |T| ≤ 2 * θ * (1 / 2 - X) :=
      thin_coord ha h0 h1 (by ring_nf at k2 ⊢; linarith)
    have eT : |T| = ν * T := by rw [← abs_of_nonneg hy, abs_mul]; rcases hν with rfl | rfl <;> simp
    -- the weight of the circumcenter
    obtain ⟨t, t0, ht, t1, t2⟩ : ∃ t, 0 ≤ t ∧ T = t * η ∧ t ≤ 1 + 2 * X ∧ t ≤ 1 - 2 * X := by
      rcases eq_or_lt_of_le (h0.trans p1) with hz0 | hpos
      · have : θ = 0 := by linarith
        rw [this] at c1 c2
        have hT0 : T = 0 := abs_eq_zero.1 (le_antisymm (by linarith) (abs_nonneg _))
        exact ⟨0, le_rfl, by rw [hT0, zero_mul], by linarith, by linarith⟩
      · have hν0 : ν * ν = 1 := by rcases hν with rfl | rfl <;> norm_num
        have hη0 : η ≠ 0 := fun h ↦ by simp [h] at hpos
        have e1 : ν * T / (ν * η) = T / η := mul_div_mul_left _ _ (fun h ↦ by simp [h] at hν0)
        refine ⟨T / η, ?_, by field_simp, ?_, ?_⟩ <;> rw [← e1]
        · positivity
        · rw [div_le_iff₀ hpos, ← eT]
          refine c1.trans ?_
          nlinarith [mul_le_mul_of_nonneg_right p1 x1]
        · rw [div_le_iff₀ hpos, ← eT]
          refine c2.trans ?_
          nlinarith [mul_le_mul_of_nonneg_right p1 x2]
    have hc : Convex ℝ (tri (Y.S h.q)) := convex_convexHull ℝ _
    have hmem := hc.sum_mem (t := Finset.univ) (w :=
        ![(1 - t) / 2 - X, (1 - t) / 2 + X, t]) (z := ![e.s₁, e.s₂, h.z]) (fun i _ ↦ by
        revert i
        exact Fin.forall_fin_succ.2 ⟨by simp; linarith, Fin.forall_fin_two.2
          ⟨by simp; linarith, by simpa using t0⟩⟩) (by simp [Fin.sum_univ_three]) (fun i _ ↦ by
        revert i
        exact Fin.forall_fin_succ.2
          ⟨fun _ ↦ f1, Fin.forall_fin_two.2 ⟨fun _ ↦ f2, fun _ ↦ h.tr.v.mem⟩⟩)
    convert hmem using 1
    have hsum : ∀ w : ℝ²,
        w = ((1 - t) / 2 - X) • e.s₁ + ((1 - t) / 2 + X) • e.s₂ + t • h.z → z = w := fun w hw ↦ by
      refine eu_inj M (fun _ ↦ 0) e ?_
      rw [hw, eu_comb₃ _ _ _ _ _ _ _ _ (by ring), s1, s2]
      ext i
      revert i
      refine Fin.forall_fin_two.2 ⟨?_, ?_⟩
      · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, Matrix.cons_val_zero, ← hX, p0]
        ring
      · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, Matrix.cons_val_one,
          Matrix.cons_val_fin_one, ← hT, ← hη, ht]
        ring
    exact hsum _ (by simp [Fin.sum_univ_three])
  rcases le_total 0 (eu (fun _ ↦ 0) e z 1) with h | h
  · exact .inl (key e 1 (.inl ⟨rfl, rfl⟩) (.inl rfl) (by rwa [one_mul]))
  · exact .inr (key (e.op M) (-1) (.inr ⟨rfl, rfl⟩) (.inr rfl) (by linarith))

end Dyadic.Dart

end Confinement
