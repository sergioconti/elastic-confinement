/-
Copyright (c) 2026 Sergio Conti, Francesco Maggi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sergio Conti, Francesco Maggi
-/
import Confinement.Regions.SitePoints

/-!
# The estimate (3.4) for the new pair

[CM], Proposition 3.1, (3.4). The new pair is extended to the sites by the values of (4.3), and by
the given pair outside of `Ω` (`Build.Iso.extend`). In `Ω` the difference from the given pair has
the local Lipschitz constants `C β` and `C β (M + β)`. Since each triangle contains a site, the
difference is at most `C β² / A` and `C β² (M + β) / A` (`diff_le`). This gives the estimate also at
the points outside of `Ω`, since `β` is at most `A` times the distance to them. Therefore the
difference is Lipschitz on `ℝ²` (`diff_lip`). No regularity of `∂Ω` is used.
-/

open Set Metric Filter Topology
open scoped RealInnerProductSpace NNReal

namespace Confinement

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)

open GFrame (J inner_two)

namespace Dyadic.Dart

variable {δ Cδ a₀ κ K B : ℝ} {F : ℝ² → ℝ} {V : ℝ² → ℝ²} {R : Region} {N : ℕ} {x : Key × ℕ → ℝ}
  {Y : Coord R.β R.A a₀} {G : ℝ² → ℝ} {Z : ℝ² → ℝ²} {g : Fc R.β R.A a₀ → ℝ²}
  {A : Fc R.β R.A a₀ → ℝ² →L[ℝ] ℝ²} {r : ℝ} {m s : Dart N x Y → ℝ} {F₂ : ℝ² → ℝ}
  {V₂ : ℝ² → ℝ²} {C Mf : ℝ}

section

variable (hG : Good δ Cδ a₀ F V R) (M : MeshOK κ K N x Y)
  (S : ScalarOK B a₀ F R Y G g) (Ve : VectorOK B a₀ F V R Y G Z) (ha : 4 * K * a₀ ≤ 1)
  (hM : ∀ x ∈ R.Ω, ‖dvec F x‖ ≤ Mf) (hr0 : 0 ≤ r) (hr1 : r ≤ 1)

include hG M S Ve ha hM hr0 hr1

/-- **The difference at a site.** -/
lemma site_diff_le {q : Fc R.β R.A a₀} {u z : ℝ²} (hu : u ∈ tri (Y.S q))
    (hz : z ∈ tri (Y.S q)) : |sVG F G r u - F u| ≤ 4 * B *
    (R.β z ^ 2 / R.A) ∧ ‖sVV F G V Z r u - V u‖ ≤ 4 * B * (R.β z ^ 2 / R.A * (Mf + R.β z)) := by
  have hA := hG.adm.A_pos
  have ha0 := hG.a_pos
  have hB := S.one_le
  have hK := M.one_le
  obtain ⟨n1, -, -⟩ := tri_near hG M ha hz hu
  obtain ⟨n2, -, -⟩ := tri_near hG M ha hu hz
  obtain ⟨s1, s2⟩ := size_S hG Y hz
  have hl : 0 < edgeH (eA q.1) (eB q.1) := edgeH_e_pos q.1
  obtain ⟨b0, b1, -⟩ := edge_size hG.adm ha0 hG.a_le' (atEdge q.1)
  have hu' : u ∈ R.Ω := by
    by_contra h0
    exact n2.ne' (hG.adm.β_zero _ h0)
  have g1 := S.near q u hu
  have g2 := Ve q u hu
  have p1 := hM _ b1
  have p2 := hM _ hu'
  have hMf : 0 ≤ Mf := (norm_nonneg _).trans p2
  obtain ⟨l, hl'⟩ : ∃ l, l = edgeH (eA q.1) (eB q.1) := ⟨_, rfl⟩
  obtain ⟨D, hD⟩ : ∃ D, D = R.β (eA q.1) := ⟨_, rfl⟩
  obtain ⟨b, hb⟩ : ∃ b, b = R.β z := ⟨_, rfl⟩
  rw [← hl', ← hD] at g1 g2
  rw [← hl'] at s2 hl
  rw [← hD] at s1 b0
  rw [← hb] at s1 s2 n1 ⊢
  have l1 : l ≤ b / R.A := by
    rw [le_div_iff₀ hA]
    refine s2.trans ?_
    have : a₀ ≤ 1 := by nlinarith
    exact mul_le_of_le_one_left n1.le this
  have q1 : l * D ≤ 2 * (b ^ 2 / R.A) := by
    calc _ ≤ b / R.A * (2 * b) := by gcongr
      _ = _ := by ring
  have q2 : l * D ^ 2 ≤ 4 * (b ^ 2 / R.A * b) := by
    calc _ ≤ b / R.A * (2 * b) ^ 2 := by gcongr
      _ = _ := by ring
  have g3 : |G u - F u| ≤ 2 * B * (b ^ 2 / R.A) := g1.trans (by
    calc _ ≤ B * (2 * (b ^ 2 / R.A)) := by gcongr
      _ = _ := by ring)
  have c0 : 0 ≤ b ^ 2 / R.A := by positivity
  constructor
  · rw [sVG, show r * G u + (1 - r) * F u - F u = r * (G u - F u) by ring, abs_mul,
      abs_of_nonneg hr0]
    have := mul_le_mul hr1 g3 (abs_nonneg _) zero_le_one
    nlinarith [mul_nonneg (by linarith : 0 ≤ B) c0]
  · have e : sVV F G V Z r u - V u = r ^ 2 • (Z u - V u - (2 * (G u - F u)) • dvec F (eA q.1)) +
        (2 * (G u - F u)) • (r ^ 2 • dvec F (eA q.1) + (r * (1 - r)) • dvec F u) := by
      rw [sVV]
      module
    rw [e]
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul, norm_smul, Real.norm_of_nonneg (sq_nonneg r), Real.norm_eq_abs, abs_mul, abs_two]
    have h1 : ‖r ^ 2 • dvec F (eA q.1) + (r * (1 - r)) • dvec F u‖ ≤ Mf := by
      refine (norm_add_le _ _).trans ?_
      have r1 : 0 ≤ r * (1 - r) := mul_nonneg hr0 (by linarith)
      rw [norm_smul, norm_smul, Real.norm_of_nonneg (sq_nonneg r), Real.norm_of_nonneg r1]
      have k1 := mul_le_mul_of_nonneg_left p1 (sq_nonneg r)
      have k2 := mul_le_mul_of_nonneg_left p2 r1
      nlinarith
    have h2 : r ^ 2 * ‖Z u - V u - (2 * (G u - F u)) • dvec F (eA q.1)‖ ≤
        1 * (B * (4 * (b ^ 2 / R.A * b))) :=
      mul_le_mul (pow_le_one₀ hr0 hr1) (g2.trans (by gcongr)) (norm_nonneg _) zero_le_one
    have h3 : 2 * |G u - F u| * ‖r ^ 2 • dvec F (eA q.1) + (r * (1 - r)) • dvec F u‖ ≤
        2 * (2 * B * (b ^ 2 / R.A)) * Mf := by gcongr
    linarith

variable (hC : 0 ≤ C) (hsite : ∀ q : Fc R.β R.A a₀, ∀ z ∈ sites N (Y.S q) (qt N x q),
  F₂ z = sVG F G r z ∧ V₂ z = sVV F G V Z r z) (hlp : ∀ z ∈ R.Ω, DiffLp F V R C Mf F₂ V₂ z)

include hC hsite hlp

/-- **The difference is small at the boundary.** -/
theorem diff_le {z : ℝ²} (hz : z ∈ R.Ω) : |F₂ z - F z| ≤ (2 * C + 4 * B) *
    (R.β z ^ 2 / R.A) ∧ ‖V₂ z - V z‖ ≤ (2 * C + 4 * B) * (R.β z ^ 2 / R.A * (Mf + R.β z)) := by
  have hA := hG.adm.A_pos
  have hβ := hG.adm.β_pos z hz
  have hMf : 0 ≤ Mf := (norm_nonneg _).trans (hM z hz)
  obtain ⟨q, hq⟩ : ∃ q, z ∈ tri (Y.S q) := by
    have : z ∈ ⋃ q, tri (Y.S q) := by rw [Y.iUnion_S M.hA M.ha M.ha' M.hβ]; exact hβ
    exact mem_iUnion.1 this
  obtain ⟨u, hu, -⟩ := near_cases M hq
  have hu := hu.1
  have hu' := sites_subset (M.sited q) hu
  obtain ⟨t1, t2⟩ := site_diff_le hG M S Ve ha hM hr0 hr1 hu' hq
  obtain ⟨e1, e2⟩ := hsite q u hu
  rw [← e1] at t1
  rw [← e2] at t2
  have hseg : ∀ y ∈ segment ℝ u z, y ∈ tri (Y.S q) :=
    fun y hy ↦ (convex_convexHull ℝ _).segment_subset hu' hq hy
  have hb : ∀ y ∈ segment ℝ u z, y ∈ R.Ω ∧ 0 ≤ R.β y ∧ R.β y ≤ 2 * R.β z := fun y hy ↦ by
    obtain ⟨c1, -, -⟩ := tri_near hG M ha (hseg y hy) hq
    obtain ⟨-, -, c3⟩ := tri_near hG M ha hq (hseg y hy)
    refine ⟨?_, c1.le, c3⟩
    by_contra h0
    exact c1.ne' (hG.adm.β_zero _ h0)
  have hd : ‖z - u‖ ≤ 1 / 4 * (R.β z / R.A) := by
    obtain ⟨-, c2, -⟩ := tri_near hG M ha hq hu'
    rw [norm_sub_rev]
    refine c2.trans ?_
    gcongr
    linarith
  have l1 :=
    lp_segment (f := fun y ↦ F₂ y - F y) (K := C * (2 * R.β z)) (q := z) (q' := u) fun y hy ↦ by
    obtain ⟨c0, c1, c2⟩ := hb y hy
    exact (hlp y c0).1.mono (by gcongr)
  have l2 := lp_segment (f := fun y ↦ V₂ y - V y) (K :=
      C * (2 * R.β z) * (Mf + 2 * R.β z)) (q := z) (q' := u) fun y hy ↦ by
    obtain ⟨c0, c1, c2⟩ := hb y hy
    exact (hlp y c0).2.mono (by gcongr)
  rw [Real.norm_eq_abs] at l1
  have c0 : 0 ≤ R.β z ^ 2 / R.A := by positivity
  have m1 : C * (2 * R.β z) * ‖z - u‖ ≤ C * (R.β z ^ 2 / R.A) := by
    calc _ ≤ C * (2 * R.β z) * (1 / 4 * (R.β z / R.A)) := by gcongr
      _ = 1 / 2 * (C * (R.β z ^ 2 / R.A)) := by ring
      _ ≤ _ := by linarith [mul_nonneg hC c0]
  have m2 :
      C * (2 * R.β z) * (Mf + 2 * R.β z) * ‖z - u‖ ≤ 2 * C * (R.β z ^ 2 / R.A * (Mf + R.β z)) := by
    calc _ ≤ C * (2 * R.β z) * (2 * (Mf + R.β z)) * (1 / 4 * (R.β z / R.A)) := by gcongr; linarith
      _ = C * (R.β z ^ 2 / R.A * (Mf + R.β z)) := by ring
      _ ≤ _ := by linarith [mul_nonneg hC (mul_nonneg c0 (by linarith : 0 ≤ Mf + R.β z))]
  constructor
  · have := abs_add_le (F₂ z - F z - (F₂ u - F u)) (F₂ u - F u)
    rw [sub_add_cancel] at this
    linarith [mul_nonneg hC c0]
  · have := norm_add_le (V₂ z - V z - (V₂ u - V u)) (V₂ u - V u)
    rw [sub_add_cancel] at this
    linarith

/-- **[CM], Proposition 3.1, (3.4).** The difference of the pairs is Lipschitz on `ℝ²`. -/
theorem diff_lip (hoff : ∀ z ∉ R.Ω, F₂ z = F z ∧ V₂ z = V z) (hMf : 0 ≤ Mf) {B₀ : ℝ}
    (hB₀ : ∀ z, R.β z ≤ B₀) (z w : ℝ²) : |F₂ z - F z - (F₂ w - F w)| ≤ (2 * C + 4 * B) *
    B₀ * ‖z - w‖ ∧ ‖V₂ z - V z - (V₂ w - V w)‖ ≤ (2 * C + 4 * B) * B₀ * (Mf + B₀) * ‖z - w‖ := by
  have hA := hG.adm.A_pos
  have hB := S.one_le
  have nn : ∀ y, 0 ≤ R.β y := fun y ↦ by
    by_cases hy : y ∈ R.Ω
    · exact (hG.adm.β_pos y hy).le
    · rw [hG.adm.β_zero y hy]
  have b0 : 0 ≤ B₀ := (nn 0).trans (hB₀ 0)
  have c0 : 0 ≤ 2 * C + 4 * B := by linarith
  have key : ∀ y, Lp ((2 * C + 4 * B) * B₀) (fun y ↦ F₂ y - F y) y ∧
      Lp ((2 * C + 4 * B) * B₀ * (Mf + B₀)) (fun y ↦ V₂ y - V y) y := fun y ↦ by
    by_cases hy : y ∈ R.Ω
    · obtain ⟨h1, h2⟩ := hlp y hy
      have n1 := nn y
      have n2 := hB₀ y
      exact ⟨h1.mono (by gcongr; linarith), h2.mono (by gcongr; linarith)⟩
    · obtain ⟨e1, e2⟩ := hoff y hy
      have ev : ∀ y', |F₂ y' - F y'| ≤ (2 * C + 4 * B) * B₀ * ‖y' - y‖ ∧ ‖V₂ y' - V y'‖ ≤
          (2 * C + 4 * B) * B₀ * (Mf + B₀) * ‖y' - y‖ := fun y' ↦ by
        by_cases hy' : y' ∈ R.Ω
        · obtain ⟨d1, d2⟩ := diff_le hG M S Ve ha hM hr0 hr1 hC hsite hlp hy'
          have n1 := nn y'
          have n2 := hB₀ y'
          have h1 : R.β y' ≤ R.A * ‖y' - y‖ := by
            have := (le_abs_self _).trans (hG.adm.β_lip y' y)
            rwa [hG.adm.β_zero y hy, sub_zero] at this
          have h2 : R.β y' ^ 2 / R.A ≤ B₀ * ‖y' - y‖ := by
            rw [div_le_iff₀ hA]
            calc _ = R.β y' * R.β y' := by ring
              _ ≤ B₀ * (R.A * ‖y' - y‖) := mul_le_mul n2 h1 n1 b0
              _ = _ := by ring
          constructor
          · refine d1.trans ?_
            rw [mul_assoc]
            gcongr
          · refine d2.trans ?_
            calc _ ≤ (2 * C + 4 * B) * (B₀ * ‖y' - y‖ * (Mf + B₀)) := by gcongr
              _ = _ := by ring
        · obtain ⟨f1, f2⟩ := hoff y' hy'
          rw [f1, f2, sub_self, sub_self, abs_zero, norm_zero]
          constructor <;> positivity
      constructor
      · refine .of_forall fun y' ↦ ?_
        beta_reduce
        rw [e1, sub_self, sub_zero]
        exact (ev y').1
      · refine .of_forall fun y' ↦ ?_
        beta_reduce
        rw [e2, sub_self, sub_zero]
        exact (ev y').2
  exact ⟨lp_segment (f := fun y ↦ F₂ y - F y) fun y _ ↦ (key y).1,
      lp_segment (f := fun y ↦ V₂ y - V y) fun y _ ↦ (key y).2⟩

end

end Dyadic.Dart

end Confinement
