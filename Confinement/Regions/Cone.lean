/-
Copyright (c) 2026 Sergio Conti, Francesco Maggi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sergio Conti, Francesco Maggi
-/
import Confinement.Mesh.Count
import Confinement.Mesh.Opposite

/-!
# The position of a point relative to the dual graph

[CM], Section 7.2, "The dual graph". Every point of an affine triangle, different from the site `s`,
lies on a ray from `s` to a point of a dual edge of `s` (`exists_cone`). This replaces the
discussion of the components of the complement of the dual graph. Since the functions `gap s u` are
affine, it gives quantitative statements. For a point `x` with closest site `s` there are three
cases (`three_cases`): all other sites are further away, by a definite amount; or this holds for all
other sites except one, and the two sites have a common dual edge; or `x` is close to a
circumcenter. If `x` is almost closer to `s` than to all neighbors of `s`, then the same holds for
all sites (`gap_of_neighbors`).
-/

open Set Metric
open scoped RealInnerProductSpace

namespace Confinement

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)

lemma gap_self (s u : ℝ²) : gap s u s = dist s u ^ 2 := by
  rw [gap, dist_self]
  ring

lemma gap_ray (s u y : ℝ²) (τ : ℝ) :
    gap s u (s + τ • (y - s)) = (1 - τ) * dist s u ^ 2 + τ * gap s u y := by
  have h1 := gap_add s u s (y - s)
  rw [add_sub_cancel, gap_self] at h1
  rw [gap_add, real_inner_smul_left, gap_self, h1]
  ring

lemma gap_combo (s u y z : ℝ²) (τ : ℝ) :
    gap s u (y + τ • (z - y)) = (1 - τ) * gap s u y + τ * gap s u z := by
  have h1 := gap_add s u y (z - y)
  rw [add_sub_cancel] at h1
  rw [gap_add, real_inner_smul_left, h1]
  ring

lemma continuous_gap (s u : ℝ²) : Continuous (gap s u) := by
  unfold gap
  fun_prop

variable {N : ℕ} {P : Fin 3 → ℝ²} {t : Fin 3 → ℕ → ℝ} {c D : ℝ}

/-- **Cones over the dual edges.** Every point of the triangle is on the ray from the site `s` to a
point of a dual edge. -/
theorem exists_cone (h : Sited c N P t) {s x : ℝ²} (hs : s ∈ sites N P t) (hx : x ∈ tri P)
    (hne : x ≠ s) : ∃ u y, ∃ τ : ℝ, u ≠ s ∧ y ∈ Dual N P t s u ∧ 0 < τ ∧ x = s + τ • (y - s) := by
  have hd : 0 < dist x s := dist_pos.2 hne
  have hsm := sites_subset h hs
  have hP : ∀ {z}, z ∈ tri P → ∀ l, 0 ≤ lam P l z := (mem_tri_iff h.orient).1
  -- the part of the ray in the cell of `s`
  let S : Set ℝ :=
    {τ | 0 ≤ τ ∧ s + τ • (x - s) ∈ tri P ∧ ∀ u ∈ sites N P t, 0 ≤ gap s u (s + τ • (x - s))}
  have hγ : Continuous fun τ : ℝ ↦ s + τ • (x - s) := by fun_prop
  have hK : IsCompact (tri P) := (finite_range P).isCompact_convexHull ℝ
  have hcl : IsClosed S := by
    change IsClosed (Ici (0 : ℝ) ∩ ((fun τ : ℝ ↦ s + τ • (x - s)) ⁻¹' tri P ∩
      {τ : ℝ | ∀ u ∈ sites N P t, 0 ≤ gap s u (s + τ • (x - s))}))
    refine isClosed_Ici.inter ((hK.isClosed.preimage hγ).inter ?_)
    have : {τ : ℝ | ∀ u ∈ sites N P t, 0 ≤ gap s u (s + τ • (x - s))} =
        ⋂ u ∈ sites N P t, {τ | 0 ≤ gap s u (s + τ • (x - s))} := by
      ext τ
      simp
    rw [this]
    exact isClosed_biInter fun u _ ↦ isClosed_le continuous_const ((continuous_gap s u).comp hγ)
  obtain ⟨D, hD⟩ := hK.isBounded.exists_norm_le
  have hbd : ∀ τ ∈ S, τ ≤ (D + ‖s‖) / dist x s := fun τ hτ ↦ by
    rw [le_div_iff₀ hd]
    have h1 := hD _ hτ.2.1
    have h2 : ‖τ • (x - s)‖ = τ * dist x s := by
      rw [norm_smul, Real.norm_of_nonneg hτ.1, dist_eq_norm]
    have h3 : ‖τ • (x - s)‖ ≤ ‖s + τ • (x - s)‖ + ‖s‖ := by
      have := norm_sub_le (s + τ • (x - s)) s
      rwa [add_sub_cancel_left] at this
    linarith
  have h0 : (0 : ℝ) ∈ S := by
    refine ⟨le_rfl, by rwa [zero_smul, add_zero], fun u _ ↦ ?_⟩
    rw [zero_smul, add_zero, gap_self]
    positivity
  have hSc : IsCompact S := by
    refine Metric.isCompact_of_isClosed_isBounded hcl ((isBounded_Icc (0 : ℝ)
      ((D + ‖s‖) / dist x s)).subset fun τ hτ ↦ ⟨hτ.1, hbd τ hτ⟩)
  obtain ⟨m, hm, hmax⟩ := hSc.exists_isMaxOn ⟨0, h0⟩ continuousOn_id
  have hmax : ∀ τ ∈ S, τ ≤ m := fun τ hτ ↦ hmax hτ
  obtain ⟨y, hy⟩ : ∃ y, y = s + m • (x - s) := ⟨_, rfl⟩
  obtain ⟨hm0, hm1, hm2⟩ := hm
  rw [← hy] at hm1 hm2
  have hcy : Closest (sites N P t) y s := (closest_iff hs).2 hm2
  -- there is another closest site
  by_cases hu : ∃ u ∈ sites N P t, u ≠ s ∧ gap s u y = 0
  · obtain ⟨u, hu, hus, hg⟩ := hu
    have hm' : m ≠ 0 := fun h1 ↦ by
      rw [hy, h1, zero_smul, add_zero, gap_self] at hg
      exact hus (dist_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 hg)).symm
    have h1 : dist y u = dist y s :=
      (pow_left_inj₀ dist_nonneg dist_nonneg two_ne_zero).1 (sub_eq_zero.1 hg)
    refine ⟨u, y, m⁻¹, hus, ⟨hm1, hcy, hu, fun v hv ↦ h1 ▸ hcy.2 v hv⟩,
      inv_pos.2 (lt_of_le_of_ne hm0 hm'.symm), ?_⟩
    rw [hy, add_sub_cancel_left, smul_smul, inv_mul_cancel₀ hm', one_smul, add_sub_cancel]
  exfalso
  push Not at hu
  -- otherwise one can go further
  have hfin : Finite {u : ℝ² // u ∈ sites N P t ∧ u ≠ s} :=
    (sites_finite.subset fun u (hu : u ∈ {u | u ∈ sites N P t ∧ u ≠ s}) ↦ hu.1).to_subtype
  have hlam : ∀ l, lam P l y = 0 → lam P l s = 0 ∧ lam P l x = 0 := fun l hl ↦ by
    obtain ⟨i, hi, -, H⟩ := closest_side h hm1 hl
    have h1 : lam P l s = 0 := by
      rcases H s hcy with e | e <;> rw [e] <;> exact sp_mem_side h l _
    have h2 := lam_line P l s x m
    rw [← hy, hl, h1, sub_zero, zero_add] at h2
    refine ⟨h1, (mul_eq_zero.1 h2.symm).resolve_left fun h3 ↦ ?_⟩
    -- `m ≠ 0`, since small positive numbers are admissible
    have hfin' : Finite {u : ℝ² // u ∈ sites N P t ∧ u ≠ s} := hfin
    have hgt : ∀ u : {u : ℝ² // u ∈ sites N P t ∧ u ≠ s}, 0 < gap s u.1 s := fun u ↦ by
      rw [gap_self]
      exact pow_pos (dist_pos.2 u.2.2.symm) 2
    obtain ⟨e, he, H⟩ :=
      exists_both (fun u : {u : ℝ² // u ∈ sites N P t ∧ u ≠ s} ↦ gap s u.1 x - gap s u.1 s) hgt
    have hmem : min e 1 ∈ S := by
      have he1 : 0 < min e 1 := lt_min he one_pos
      refine ⟨he1.le, (convex_convexHull ℝ _).add_smul_sub_mem hsm hx ⟨he1.le, min_le_right _ _⟩,
        fun u hu ↦ ?_⟩
      by_cases hus : u = s
      · rw [hus, gap, sub_self]
      have h4 := (H ⟨u, hu, hus⟩).1
      have h5 := hgt ⟨u, hu, hus⟩
      dsimp only at h4 h5
      rw [gap_combo]
      rcases le_total 0 (gap s u x - gap s u s) with h6 | h6
      · nlinarith
      · nlinarith [min_le_left e 1]
    have := hmax _ hmem
    rw [h3] at this
    exact (lt_min he one_pos).not_ge this
  -- the functions which have to remain nonnegative
  let ι := {u : ℝ² // u ∈ sites N P t ∧ u ≠ s} ⊕ {l : Fin 3 // lam P l y ≠ 0}
  let a : ι → ℝ := Sum.elim (fun u ↦ gap s u.1 y) fun l ↦ lam P l.1 y
  let b : ι → ℝ := Sum.elim (fun u ↦ gap s u.1 (y + (x - s)) - gap s u.1 y)
      fun l ↦ lam P l.1 (y + (x - s)) - lam P l.1 y
  have ha : ∀ k, 0 < a k := by
    rintro (⟨u, hu1, hu2⟩ | ⟨l, hl⟩)
    · exact lt_of_le_of_ne (hm2 u hu1) (hu u hu1 hu2).symm
    · exact lt_of_le_of_ne (hP hm1 l) hl.symm
  obtain ⟨e, he, H⟩ := exists_both b ha
  have hpt : s + (m + e) • (x - s) = y + e • (x - s) := by
    rw [hy]
    module
  have h5 : m + e ∈ S := by
    refine ⟨by linarith, ?_, fun u hu ↦ ?_⟩
    · rw [hpt]
      refine (mem_tri_iff h.orient).2 fun l ↦ ?_
      have h6 := lam_line P l y (y + (x - s)) e
      rw [add_sub_cancel_left] at h6
      rw [h6]
      by_cases hl : lam P l y = 0
      · obtain ⟨g1, g2⟩ := hlam l hl
        have h7 := lam_line P l s x (m + 1)
        rw [g1, g2, sub_zero, mul_zero, add_zero] at h7
        have h8 : y + (x - s) = s + (m + 1) • (x - s) := by
          rw [hy]
          module
        rw [hl, h8, h7]
        simp
      · exact (H (.inr ⟨l, hl⟩)).1
    · by_cases hus : u = s
      · rw [hus, gap, sub_self]
      have h6 := gap_combo s u y (y + (x - s)) e
      rw [add_sub_cancel_left] at h6
      rw [hpt, h6]
      have h7 := (H (.inl ⟨u, hu, hus⟩)).1
      change 0 ≤ gap s u y + e * (gap s u (y + (x - s)) - gap s u y) at h7
      linarith
  linarith [hmax _ h5]

/-! ### Quantitative statements -/

lemma Vtx.gap_or (h : Sited c N P t) {s s' z v : ℝ²} (hE : IsEnd N P t s s' z)
    (hv : v ∈ sites N P t) (h1 : v ≠ s) (h2 : v ≠ s') : Vtx N P t z s s' v ∨ c ≤ gap s v z := by
  rcases hE with ⟨u, hu⟩ | ⟨rfl, l, i, hi, hs⟩
  · by_cases huv : v = u
    · exact .inl (huv ▸ hu)
    · exact .inr (hu.gap_ge h hv h1 h2 huv)
  · right
    have a1 : c ≤ ⟪v - s, v - s'⟫ := by
      rcases hs with ⟨a, b⟩ | ⟨a, b⟩
      · rw [a, b]
        exact h.inner_ge hi hv (a ▸ h1) (b ▸ h2)
      · rw [a, b, real_inner_comm]
        exact h.inner_ge hi hv (b ▸ h2) (a ▸ h1)
    have a2 : gap s v (midpoint ℝ s s') = ⟪v - s, v - s'⟫ := by
      simp only [gap, dist_sq_two, GFrame.inner_two, midpoint_eq_smul_add, PiLp.smul_apply,
        PiLp.add_apply, PiLp.sub_apply, smul_eq_mul, invOf_eq_inv]
      ring
    rwa [a2]

/-- A point of a dual edge is close to a circumcenter, or all other sites are further away. -/
lemma dual_cases (h : Sited c N P t) (hD : ∀ x ∈ tri P, ∀ y ∈ tri P, dist x y ≤ D)
    {s u y : ℝ²} (hsu : s ≠ u) (hy : y ∈ Dual N P t s u) {r : ℝ}
    (hr0 : 0 < r) (hr : r ≤ D) : (∃ v z, Vtx N P t z s u v ∧ dist y z < r) ∨
    ∀ v ∈ sites N P t, v ≠ s → v ≠ u → c * r / D ≤ gap s v y := by
  have hD0 := hr0.trans_le hr
  have hcp := h.pos
  by_cases hV : ∃ v z, Vtx N P t z s u v ∧ dist y z < r
  · exact .inl hV
  push Not at hV
  right
  intro v hv h1 h2
  obtain ⟨z₁, z₂, hz, hseg, E₁, E₂⟩ := dual_segment h hsu ⟨y, hy⟩
  have m₁ : z₁ ∈ Dual N P t s u := hseg ▸ left_mem_segment ℝ _ _
  have m₂ : z₂ ∈ Dual N P t s u := hseg ▸ right_mem_segment ℝ _ _
  rw [hseg, segment_eq_image'] at hy
  obtain ⟨θ, ⟨t0, t1⟩, rfl⟩ := hy
  dsimp only at hV ⊢
  rw [gap_combo]
  have hL := hD _ m₁.1 _ m₂.1
  have hL0 := dist_pos.2 hz
  have d1 : dist (z₁ + θ • (z₂ - z₁)) z₁ = θ * dist z₁ z₂ := by
    rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg t0, dist_comm,
      dist_eq_norm]
  have d2 : dist (z₁ + θ • (z₂ - z₁)) z₂ = (1 - θ) * dist z₁ z₂ := by
    rw [dist_eq_norm, show z₁ + θ • (z₂ - z₁) - z₂ = (1 - θ) • (z₁ - z₂) by module, norm_smul,
      Real.norm_of_nonneg (by linarith), dist_eq_norm]
  have g₁ := (closest_iff m₁.2.1.1).1 m₁.2.1 v hv
  have g₂ := (closest_iff m₂.2.1.1).1 m₂.2.1 v hv
  rw [div_le_iff₀ hD0]
  -- at the two ends
  have both : ¬ (Vtx N P t z₁ s u v ∧ Vtx N P t z₂ s u v) := fun ⟨v1, v2⟩ ↦ by
    have a1 := sub_of_gap hsu (Dual.gap_eq m₁) (Dual.gap_eq m₂)
    have a2 := gap_add s v z₁ (z₂ - z₁)
    rw [add_sub_cancel, v1.gap_eq.2, v2.gap_eq.2, a1, real_inner_smul_left] at a2
    have a3 := v1.cr_ne
    rw [cr_eq] at a3
    have a4 : ⟪z₂ - z₁, GFrame.J (u - s)⟫ / ⟪GFrame.J (u - s), GFrame.J (u - s)⟫ ≠ 0 := fun e ↦ by
      rw [e, zero_smul] at a1
      exact hz (sub_eq_zero.1 a1).symm
    exact mul_ne_zero a4 a3 (by linarith)
  have hcr : c * r ≤ c * D := by gcongr
  rcases Vtx.gap_or h E₁ hv h1 h2 with v1 | v1 <;> rcases Vtx.gap_or h E₂ hv h1 h2 with v2 | v2
  · exact absurd ⟨v1, v2⟩ both
  · have h3 := hV _ _ v1
    rw [d1] at h3
    calc c * r ≤ c * (θ * dist z₁ z₂) := by gcongr
      _ ≤ c * (θ * D) := by gcongr
      _ = (θ * c) * D := by ring
      _ ≤ ((1 - θ) * gap s v z₁ + θ * gap s v z₂) * D := by
        gcongr
        nlinarith [mul_nonneg (sub_nonneg.2 t1) g₁]
  · have h3 := hV _ _ v2
    rw [d2] at h3
    have t1' := sub_nonneg.2 t1
    calc c * r ≤ c * ((1 - θ) * dist z₁ z₂) := by gcongr
      _ ≤ c * ((1 - θ) * D) := by gcongr
      _ = ((1 - θ) * c) * D := by ring
      _ ≤ ((1 - θ) * gap s v z₁ + θ * gap s v z₂) * D := by
        gcongr
        nlinarith [mul_nonneg t0 g₂]
  · refine hcr.trans ?_
    gcongr
    nlinarith

/-- The distance between two sites. -/
lemma Sited.dist_ge (h : Sited c N P t) (hD : ∀ x ∈ tri P, ∀ y ∈ tri P, dist x y ≤ D)
    (hD0 : 0 < D) {s u : ℝ²} (hs : s ∈ sites N P t)
    (hu : u ∈ sites N P t) (hne : s ≠ u) : (c / D) ^ 2 ≤ dist s u ^ 2 := by
  have h1 := sites_sep h hD hs hu hne
  have h2 : c / D ≤ dist s u := by
    rw [div_le_iff₀ hD0]
    linarith
  have := h.pos
  gcongr

/-- **Three cases.** The point `x` is close to one site, or to a dual edge but not to its ends, or
to a circumcenter. -/
theorem three_cases (h : Sited c N P t) (hD : ∀ x ∈ tri P, ∀ y ∈ tri P, dist x y ≤ D) {x : ℝ²}
    (hx : x ∈ tri P) {r θ : ℝ} (hr0 : 0 < r) (hr : r ≤ D) (hθ0 : 0 < θ) (hθ1 : θ ≤ 1) :
    ∃ s, Closest (sites N P t) x s ∧ ((∀ v ∈ sites N P t, v ≠ s → θ * (c / D) ^ 2 ≤ gap s v x) ∨
    (∃ u ≠ s, (Dual N P t s u).Nonempty ∧ ∀ v ∈ sites N P t, v ≠ s → v ≠ u → min ((c / D) ^ 2)
    (c * r / D) ≤ gap s v x) ∨ ∃ u v z, Vtx N P t z s u v ∧ dist x z < r + θ * D) := by
  have hD0 := hr0.trans_le hr
  have hcp := h.pos
  have hne : (sites N P t).Nonempty := ⟨_, mem_range_self (0, 0)⟩
  obtain ⟨s, hs, hsm⟩ := sites_finite.exists_minimalFor (fun u ↦ dist x u) _ hne
  have hcl : Closest (sites N P t) x s := ⟨hs, fun u hu ↦ (le_total _ _).elim id fun h1 ↦ hsm hu h1⟩
  refine ⟨s, hcl, ?_⟩
  by_cases hxs : x = s
  · refine .inl fun v hv hvs ↦ ?_
    rw [hxs, gap_self]
    refine le_trans ?_ (h.dist_ge hD hD0 hs hv hvs.symm)
    exact mul_le_of_le_one_left (by positivity) hθ1
  obtain ⟨u, y, τ, hus, hy, hτ, hxy⟩ := exists_cone h hs hx hxs
  have hu := hy.2.2.1
  have hτ1 : τ ≤ 1 := by
    have h1 := (closest_iff hs).1 hcl u hu
    rw [hxy, gap_ray, Dual.gap_eq hy, mul_zero, add_zero] at h1
    have h2 : 0 < dist s u ^ 2 := pow_pos (dist_pos.2 hus.symm) 2
    linarith [nonneg_of_mul_nonneg_left h1 h2]
  have hgy := (closest_iff hs).1 hy.2.1
  rcases le_total θ (1 - τ) with h3 | h3
  · refine .inl fun v hv hvs ↦ ?_
    rw [hxy, gap_ray]
    have h4 := h.dist_ge hD hD0 hs hv hvs.symm
    have h5 : θ * (c / D) ^ 2 ≤ (1 - τ) * dist s v ^ 2 :=
      mul_le_mul h3 h4 (by positivity) (by linarith)
    linarith [mul_nonneg hτ.le (hgy v hv)]
  · right
    rcases dual_cases h hD hus.symm hy hr0 hr with ⟨v, z, hv, hz⟩ | h4
    · refine .inr ⟨u, v, z, hv, ?_⟩
      have h5 : dist x y ≤ θ * D := by
        rw [hxy, dist_eq_norm, show s + τ • (y - s) - y = (1 - τ) • (s - y) by module, norm_smul,
          Real.norm_of_nonneg (by linarith), ← dist_eq_norm]
        exact mul_le_mul h3 (hD _ (sites_subset h hs) _ hy.1) dist_nonneg hθ0.le
      linarith [dist_triangle x y z]
    · refine .inl ⟨u, hus, ⟨y, hy⟩, fun v hv hvs hvu ↦ ?_⟩
      rw [hxy, gap_ray]
      have h5 := (min_le_left ((c / D) ^ 2) (c * r / D)).trans (h.dist_ge hD hD0 hs hv hvs.symm)
      have h6 := (min_le_right ((c / D) ^ 2) (c * r / D)).trans (h4 v hv hvs hvu)
      nlinarith [mul_le_mul_of_nonneg_left h5 (sub_nonneg.2 hτ1),
        mul_le_mul_of_nonneg_left h6 hτ.le]

/-- If `x` is almost closer to `s` than to the neighbors of `s`, this holds for all sites. -/
theorem gap_of_neighbors (h : Sited c N P t) (hD : ∀ x ∈ tri P, ∀ y ∈ tri P, dist x y ≤ D)
    (hD0 : 0 < D) {s x : ℝ²} (hs : s ∈ sites N P t)
    (hx : x ∈ tri P) {η : ℝ} (hη : 0 ≤ η) (H : ∀ u ≠ s, (Dual N P t s u).Nonempty → -η ≤ gap s u x)
    {v : ℝ²} (hv : v ∈ sites N P t) : -(η * (D ^ 4 / c ^ 2)) ≤ gap s v x := by
  have hcp := h.pos
  have hpos : 0 ≤ η * (D ^ 4 / c ^ 2) := by positivity
  by_cases hxs : x = s
  · rw [hxs, gap_self]
    exact (neg_nonpos.2 hpos).trans (sq_nonneg _)
  obtain ⟨u, y, τ, hus, hy, hτ, hxy⟩ := exists_cone h hs hx hxs
  have h1 := H u hus ⟨y, hy⟩
  rw [hxy, gap_ray, Dual.gap_eq hy, mul_zero, add_zero] at h1
  have h2 := h.dist_ge hD hD0 hs hy.2.2.1 hus.symm
  have h3 := mul_nonneg hτ.le ((closest_iff hs).1 hy.2.1 v hv)
  rw [hxy, gap_ray]
  rcases le_total τ 1 with h4 | h4
  · linarith [mul_nonneg (sub_nonneg.2 h4) (sq_nonneg (dist s v))]
  · have h5 : (τ - 1) * (c / D) ^ 2 ≤ η :=
      (mul_le_mul_of_nonneg_left h2 (sub_nonneg.2 h4)).trans (by linarith)
    have h6 : τ - 1 ≤ η * (D ^ 2 / c ^ 2) := by
      rw [← mul_div_assoc, le_div_iff₀ (by positivity)]
      calc (τ - 1) * c ^ 2 = (τ - 1) * (c / D) ^ 2 * D ^ 2 := by field_simp
        _ ≤ _ := by gcongr
    have h7 : dist s v ^ 2 ≤ D ^ 2 := by
      have := hD _ (sites_subset h hs) _ (sites_subset h hv)
      gcongr
    have h8 : (τ - 1) * dist s v ^ 2 ≤ η * (D ^ 2 / c ^ 2) * D ^ 2 :=
      mul_le_mul h6 h7 (by positivity) (by positivity)
    have h9 : η * (D ^ 2 / c ^ 2) * D ^ 2 = η * (D ^ 4 / c ^ 2) := by ring
    linarith

end Confinement
