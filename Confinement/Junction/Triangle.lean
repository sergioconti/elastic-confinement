/-
Copyright (c) 2026 Sergio Conti, Francesco Maggi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sergio Conti, Francesco Maggi
-/
import Confinement.Junction.Close
import Confinement.Mesh.JunctionMain

/-!
# The three sites of a triangle

[CM], Lemma 6.4, first part. Let `O` be the center of the junction of a triangle. We express the
pairs of the three sites at the point `O`, in the gauge of one of them. The coefficients satisfy the
hypotheses of `JUnits.site`, with constants which only depend on the mesh.
-/

open Set Metric
open scoped RealInnerProductSpace

namespace Confinement

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)

open GFrame (J inner_two)

namespace Dyadic.Dart

variable {δ Cδ a₀ κ K B : ℝ} {F : ℝ² → ℝ} {V : ℝ² → ℝ²} {R : Region} {N : ℕ} {x : Key × ℕ → ℝ}
  {Y : Coord R.β R.A a₀} {G : ℝ² → ℝ} {g : Fc R.β R.A a₀ → ℝ²}

/-- The data at the first site of a dart, with the additional rotation. The second site is the first
site of `h.nxt`. -/
noncomputable def ja (K : ℝ) (F : ℝ² → ℝ) (V : ℝ² → ℝ²) (s : Dart N x Y → ℝ)
    (h : Dart N x Y) : SiteJet := (h.jet K F V).rot (R.β h.s₁ ^ 2 * s h)

/-- The affine function which agrees with `G` in the triangle of the dart. -/
noncomputable def val (F : ℝ² → ℝ) (g : Fc R.β R.A a₀ → ℝ²) (h : Dart N x Y) (O : ℝ²) : ℝ :=
  F (Y.S h.q 0) + ⟪g h.q, O - Y.S h.q 0⟫

lemma val_add (h : Dart N x Y) (O z : ℝ²) : h.val F g (O + z) = h.val F g O + ⟪g h.q, z⟫ := by
  rw [val, val, add_sub_right_comm, inner_add_right]
  ring

lemma val_sub (h : Dart N x Y) (O O' : ℝ²) : h.val F g O = h.val F g O' + ⟪g h.q, O - O'⟫ := by
  rw [← val_add, add_sub_cancel]

/-- The constants. -/
noncomputable def c₁ (κ K B C : ℝ) : ℝ := cE K B * (1 + cQ κ K) + 3 * C
noncomputable def c₂ (κ K B C : ℝ) : ℝ := 25 * c₁ κ K B C
noncomputable def c₃ (K B : ℝ) : ℝ := 20 * B * K

section

variable (hG : Good δ Cδ a₀ F V R) (M : MeshOK κ K N x Y) (S : ScalarOK B a₀ F R Y G g)

lemma cQ_pos (M : MeshOK κ K N x Y) : 0 < cQ κ K := by
  have := M.κ_pos
  have := M.one_le
  rw [cQ]
  positivity

include hG S in
lemma sum_pos (M : MeshOK κ K N x Y) : 0 < δ + a₀ ∧ 0 < cE K B := by
  have h1 := hG.a_pos
  have h2 := hG.δ_nonneg
  have h3 := (cE_ge M.one_le S.one_le).1
  have h4 := cT_ge M.one_le
  exact ⟨by linarith, by linarith⟩

include M S in
lemma val_mem (h : Dart N x Y) : h.val F g h.s₁ = G h.s₁ ∧ h.val F g h.s₂ = G h.s₂ :=
  ⟨(S.aff _ _ (mem_T₁ h M)).symm, (S.aff _ _ (mem_T₁ h.nxt M)).symm⟩

variable {r C : ℝ} {P : Dart N x Y → ℝ²} {m s : Dart N x Y → ℝ}
  (Ju : Junctions M F V G g r (C * (δ + a₀)) P m s)

include hG S Ju

/-- **The estimates for an edge**, for a length which is comparable to the one of the edge. -/
theorem close (hC : 0 < C) (hs : c₁ κ K B C * (δ + a₀) ≤ 1 / 4) (h : Dart N x Y) : 0 < R.β h.s₁ ∧
    |(R.β h.s₂ / R.β h.s₁) ^ 2 - 1| ≤ c₁ κ K B C * (δ + a₀) ∧ SiteJet.Close (c₁ κ K B C * (δ + a₀))
    (R.β h.s₁) ‖h.vec‖ (h.ja K F V s) (h.nxt.ja K F V s) ∧ SiteJet.Close (c₁ κ K B C * (δ + a₀))
    (R.β h.s₁) (K * h.len) (h.ja K F V s) (h.nxt.ja K F V s) := by
  obtain ⟨p1, p2⟩ := sum_pos hG S M
  have hQ := cQ_pos M
  have hK := M.one_le
  have hl := h.len_pos
  obtain ⟨v1, v2⟩ := h.len_vec M
  obtain ⟨ε, hε⟩ : ∃ ε, ε = δ + a₀ := ⟨_, rfl⟩
  obtain ⟨c, hc⟩ : ∃ c, c = cE K B := ⟨_, rfl⟩
  obtain ⟨Q, hQ'⟩ : ∃ Q, Q = cQ κ K := ⟨_, rfl⟩
  have e : c₁ κ K B C * (δ + a₀) = c * ε + Q * (c * ε) + 3 * (C * ε) := by
    rw [c₁, ← hε, ← hc, ← hQ']; ring
  rw [e] at hs ⊢
  rw [← hQ'] at v2 hQ
  rw [← hε] at p1
  rw [← hc] at p2
  have hce : 0 < c * ε := by positivity
  have hQce : 0 < Q * (c * ε) := by positivity
  have hCe : 0 < C * ε := by positivity
  obtain ⟨d1, d2, d3, d4, d5, d6, -, -⟩ := Dart.data hG M S (by rw [← hc, ← hε]; linarith) h
  rw [← hc, ← hε] at d2 d3 d4 d5 d6
  have hD2 : R.β h.s₂ ^ 2 ≤ 2 * R.β h.s₁ ^ 2 := by
    have h1 := (abs_le.1 d2).2
    rw [div_pow, sub_le_iff_le_add, div_le_iff₀ (by positivity)] at h1
    refine h1.trans ?_
    gcongr
    linarith
  have H₀ : SiteJet.Close (c * ε) (R.β h.s₁) (K * h.len) (h.jet K F V) (h.jet' K F V) :=
    ⟨d1, by positivity, hce.le, by linarith, h.edge_le M, d6, d5, d3, d4⟩
  have s1 := (Ju.small h).2.2
  have s2 := (Ju.small h.nxt).2.2
  rw [← hε] at s1 s2
  have r1 : |R.β h.s₁ ^ 2 * s h| ≤ C * ε * R.β h.s₁ ^ 2 := by
    rw [abs_mul, abs_of_nonneg (sq_nonneg _), mul_comm]
    gcongr
  have r2 : |R.β h.nxt.s₁ ^ 2 * s h.nxt| ≤ 2 * (C * ε) * R.β h.s₁ ^ 2 := by
    rw [abs_mul, abs_of_nonneg (sq_nonneg _)]
    calc _ ≤ 2 * R.β h.s₁ ^ 2 * (C * ε) := mul_le_mul hD2 s2 (abs_nonneg _) (by positivity)
      _ = _ := by ring
  refine ⟨d1, d2.trans (by linarith), ?_, ?_⟩
  · have H₁ :
        SiteJet.Close (c * ε + Q * (c * ε)) (R.β h.s₁) ‖h.vec‖ (h.jet K F V) (h.jet' K F V) := by
      refine H₀.mono ?_ (by linarith) (by linarith) v1 le_rfl
      calc c * ε * (K * h.len) ≤ c * ε * (Q * ‖h.vec‖) := by gcongr
        _ = Q * (c * ε) * ‖h.vec‖ := by ring
        _ ≤ _ := by gcongr; linarith
    exact H₁.rot r1 r2 (by linarith)
  · have H₁ :
        SiteJet.Close (c * ε + Q * (c * ε)) (R.β h.s₁) (K * h.len) (h.jet K F V) (h.jet' K F V) :=
      H₀.mono (by gcongr; linarith) (by linarith) (by linarith) (by positivity) (h.edge_le M)
    exact H₁.rot r1 r2 (by linarith)

include M in
omit Ju in
/-- **The given pair at a point close to the triangle**, seen from the first site. -/
theorem at_first (hC : 0 < C) (hs : c₁ κ K B C * (δ + a₀) ≤ 1 / 4)
    (h : Dart N x Y) {O : ℝ²} (hO : ‖O - h.s₁‖ ≤ 3 * (K * h.len)) :
    |h.val F g O - (h.ja K F V s).f - ⟪(h.ja K F V s).p, O - (h.ja K F V s).x⟫| ≤
    12 * B * R.β h.s₁ * (K * h.len) ∧ ‖g h.q - (h.ja K F V s).p‖ ≤ 3 * B * R.β h.s₁ := by
  obtain ⟨p1, p2⟩ := sum_pos hG S M
  have hQ := cQ_pos M
  have hK := M.one_le
  have hB := S.one_le
  have hl := h.len_pos
  have h0 : cE K B * (δ + a₀) ≤ 1 := by
    have h1 : 0 < cE K B * (δ + a₀) := by positivity
    have h2 : 0 < cQ κ K * (cE K B * (δ + a₀)) := by positivity
    have h3 : 0 < C * (δ + a₀) := by positivity
    rw [c₁] at hs
    nlinarith
  obtain ⟨d1, -, -, -, -, -, d7, d8⟩ := Dart.data hG M S h0 h
  refine ⟨?_, d8⟩
  change |h.val F g O - (h.jet K F V).f - ⟪(h.jet K F V).p, O - h.s₁⟫| ≤ _
  have e : h.val F g O - (h.jet K F V).f - ⟪(h.jet K F V).p, O - h.s₁⟫ =
      (G h.s₁ - (h.jet K F V).f) + ⟪g h.q - (h.jet K F V).p, O - h.s₁⟫ := by
    rw [h.val_sub O h.s₁, (h.val_mem M S).1, inner_sub_left]
    ring
  rw [e]
  refine (abs_add_le _ _).trans ?_
  have := (abs_real_inner_le_norm (g h.q - (h.jet K F V).p) (O - h.s₁)).trans
      (mul_le_mul d8 hO (norm_nonneg _) (by positivity))
  linarith

omit hG S in
/-- The center of the junction is close to the sites. -/
lemma center (hs : C * (δ + a₀) ≤ 1) (h : Dart N x Y) : ‖h.z + P h - h.s₁‖ ≤ 2 * (K * h.len) := by
  have hl := h.len_pos
  have h1 := (Ju.small h).1
  have h2 := h.radius_le M
  have e : h.z + P h - h.s₁ = (h.z - h.s₁) + P h := by abel
  rw [e]
  refine (norm_add_le _ _).trans ?_
  have h3 : C * (δ + a₀) * h.len ≤ K * h.len := by
    gcongr
    exact hs.trans M.one_le
  linarith

/-- **[CM], Lemma 6.4, first part.** The pairs of the three sites at the center of the junction, in
the gauge of the first site. -/
theorem site_bound (hC : 0 < C) (hr0 : 0 ≤ r) (hr1 : r ≤ 1) (hs : c₂ κ K B C * (δ + a₀) ≤ 1 / 4)
    (h h' : Dart N x Y) (hh : h' = h ∨ h' = h.nxt ∨ h' = h.nxt.nxt) {β : Aff} {η : ℝ} (hβ :
    β = SiteJet.rel r (h.ja K F V s) (h'.ja K F V s) (h.z + P h) (h.val F g (h.z + P h)) (g h.q))
    (hη : η = 8 * c₃ K B ^ 2 * (c₂ κ K B C * (δ + a₀))) : ‖β.p‖ ≤ (1 - r ^ 2) * (η * R.β h.s₁) ∧
    |β.c| ≤ (1 - r ^ 2) * (η * R.β h.s₁ * (K * h.len)) ∧ |β.ω| ≤ (1 - r ^ 2) * (η * R.β h.s₁ ^ 2) ∧
    ‖β.b - ((1 - r ^ 2) * R.β h.s₁ ^ 2) • (h'.s₁ - h.s₁)‖ ≤
    (1 - r ^ 2) * (η * R.β h.s₁ ^ 2 * (K * h.len)) := by
  obtain ⟨p1, p2⟩ := sum_pos hG S M
  have hQ := cQ_pos M
  have hK := M.one_le
  have hB := S.one_le
  have hl := h.len_pos
  have hc : 0 < c₁ κ K B C := by rw [c₁]; positivity
  obtain ⟨ε, hε⟩ : ∃ ε, ε = c₁ κ K B C * (δ + a₀) := ⟨_, rfl⟩
  have hε0 : 0 < ε := by rw [hε]; positivity
  have e2 : c₂ κ K B C * (δ + a₀) = 25 * ε := by rw [c₂, hε]; ring
  rw [e2] at hs hη
  have hs1 : c₁ κ K B C * (δ + a₀) ≤ 1 / 4 := by rw [← hε]; linarith
  have hCs : C * (δ + a₀) ≤ 1 := by
    have : C * (δ + a₀) ≤ c₁ κ K B C * (δ + a₀) := by
      gcongr
      rw [c₁]
      have : 0 < cE K B * (1 + cQ κ K) := by positivity
      linarith
    linarith
  have hBK : 1 ≤ B * K := one_le_mul_of_one_le_of_one_le hB hK
  have hBK' : B ≤ B * K := le_mul_of_one_le_right (by linarith) hK
  have c3 : c₃ K B = 20 * (B * K) := by rw [c₃]; ring
  have hη0 : 0 ≤ η := by rw [hη]; positivity
  obtain ⟨d1, d2, -, d3⟩ := close hG M S Ju hC hs1 h
  rw [← hε] at d2 d3
  have o1 := center M Ju hCs h
  obtain ⟨t1, t2⟩ := at_first hG M S hC hs1 h (O := h.z + P h) (o1.trans (by gcongr; norm_num))
  have hAt : ∀ b : SiteJet, ‖h.z + P h - b.x‖ ≤ 2 * (K * h.len) → SiteJet.At (c₃ K B) (R.β h.s₁)
      (K * h.len) (h.ja K F V s) b (h.z + P h) (h.val F g (h.z + P h)) (g h.q) := fun b hb ↦ by
    refine ⟨by rw [c3]; linarith, hb.trans ?_, t1.trans ?_, t2.trans ?_⟩
    · gcongr
      rw [c3]
      linarith
    · gcongr
      rw [c3]
      linarith
    · gcongr
      rw [c3]
      linarith
  have hτ : 0 ≤ 1 - r ^ 2 := by nlinarith
  rcases hh with rfl | rfl | rfl
  · rw [hβ, SiteJet.rel_self, sub_self, smul_zero]
    simp only [Aff.zero_p, Aff.zero_c, Aff.zero_ω, Aff.zero_b, sub_zero, norm_zero, abs_zero]
    refine ⟨?_, ?_, ?_, ?_⟩ <;> positivity
  · have q1 := center M Ju hCs h.nxt
    rw [Ju.tri] at q1
    rw [hβ]
    refine SiteJet.rel_form d3 (hAt _ q1) hr0 hr1 ?_
    rw [hη]
    gcongr
    linarith
  · have q1 := center M Ju hCs h.nxt.nxt
    rw [Ju.tri, Ju.tri] at q1
    obtain ⟨f1, f2, -, f3⟩ := close hG M S Ju hC hs1 h.nxt.nxt
    rw [← hε] at f2 f3
    -- the unit of the slopes at the first site
    obtain ⟨y, hy⟩ : ∃ y, y = (R.β h.s₁ / R.β h.nxt.nxt.s₁) ^ 2 := ⟨_, rfl⟩
    have f2' : |y - 1| ≤ ε := hy ▸ f2
    have y0 : 1 / 2 ≤ y := by linarith [(abs_le.1 f2').1]
    have hy' : (R.β h.nxt.nxt.s₁ / R.β h.s₁) ^ 2 = y⁻¹ := by rw [hy, ← inv_pow, inv_div]
    have g1 : |(R.β h.nxt.nxt.s₁ / R.β h.s₁) ^ 2 - 1| ≤ 2 * ε := by
      have y1 : 0 < y := by linarith
      rw [hy', show y⁻¹ - 1 = -((y - 1) * y⁻¹) by field_simp; ring, abs_neg, abs_mul,
        abs_of_pos (inv_pos.2 y1)]
      have : y⁻¹ ≤ 2 := by rw [inv_le_comm₀ y1 (by norm_num)]; linarith
      calc _ ≤ ε * 2 := by gcongr
        _ = _ := by ring
    have g2 : R.β h.nxt.nxt.s₁ ≤ 2 * R.β h.s₁ := by
      have h1 := (abs_le.1 g1).2
      have h2 : R.β h.nxt.nxt.s₁ / R.β h.s₁ ≤ 2 := by
        by_contra h3
        nlinarith
      rwa [div_le_iff₀ d1] at h2
    have H := (f3.symm (by linarith)).unit d1 g2 g1 (by linarith)
    rw [hβ]
    refine SiteJet.rel_form H (hAt _ q1) hr0 hr1 ?_
    rw [hη]
    gcongr
    linarith

end

end Dyadic.Dart

end Confinement
