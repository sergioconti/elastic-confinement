/-
Copyright (c) 2026 Sergio Conti, Francesco Maggi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sergio Conti, Francesco Maggi
-/
import Confinement.Mesh.PairJumps
import Confinement.Mesh.PairPeriodic

/-!
# The piecewise affine pair: summary

[CM], Section 4.2. `exists_affine_pair` collects the results on the piecewise affine pair `(G, Z)`.
-/

open Set Metric
open scoped RealInnerProductSpace

namespace Confinement

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)

namespace Dyadic

/-- **[CM], Section 4.2.** Let `(F, V)` be admissible with small `δ`, and let the parameter `a₀` of
the triangulation be small. Then there is an exact piecewise affine pair `(G, Z)` with the following
properties. An index `q` stands for an affine triangle `W.Y.S q`, `p` is the larger endpoint of its
edge, `β p` the unit of slope. -/
theorem exists_affine_pair : ∃ C η : ℝ, 0 < C ∧ 0 < η ∧
  ∀ (δ Cδ a₀ : ℝ) (F : ℝ² → ℝ) (V : ℝ² → ℝ²) (R : Region), Admissible δ Cδ F V R →
  0 ≤ δ → 0 < a₀ → δ + a₀ ≤ η → ∃ (W : Values F V R.β R.A a₀) (G : ℝ² → ℝ) (Z : ℝ² → ℝ²)
  (g : Fc R.β R.A a₀ → ℝ² →L[ℝ] ℝ) (B : Fc R.β R.A a₀ → ℝ² →L[ℝ] ℝ²), IsPair W G Z ∧
      -- the pair is affine on the affine triangles, with the given values at the vertices of the
      -- triangulation
      (∀ q, ∀ z ∈ tri (W.Y.S q), G z = F (W.Y.S q 0) + g q (z - W.Y.S q 0) ∧
        Z z = V (W.Y.S q 0) + B q (z - W.Y.S q 0)) ∧
      -- it is exact
      (∀ q d, ⟪B q d, d⟫ = g q d ^ 2) ∧
      -- the gradients, in the centered gauge
      (∀ q, ‖g q - innerSL ℝ (dvec F (eA q.1))‖ ≤ C * R.β (eA q.1)) ∧
      (∀ q, ∃ w : ℝ, ∀ d, ‖B q d - (2 * g q d - ⟪dvec F (eA q.1), d⟫) • dvec F (eA q.1) -
      w • GFrame.J d‖ ≤ C * R.β (eA q.1) ^ 2 * ‖d‖) ∧
      -- the distance to the given pair, in the centered gauge
      (∀ q, ∀ z ∈ tri (W.Y.S q), |G z - F z| ≤ C * (edgeH (eA q.1) (eB q.1) * R.β (eA q.1)) ∧
        ‖Z z - V z - (2 * (G z - F z)) • dvec F (eA q.1)‖ ≤
          C * (edgeH (eA q.1) (eB q.1) * R.β (eA q.1) ^ 2)) ∧
      -- the jumps
      (∀ q q', Crease q q' → R.β (eA q.1) ≤ ‖g q - g q'‖) ∧
      -- the distance to the given pair without a gauge, and the boundary values
      (∀ M, (∀ x ∈ R.Ω, ‖dvec F x‖ ≤ M) →
        (∀ z, |G z - F z| ≤ C * (a₀ * R.β z ^ 2 / R.A) ∧
          ‖Z z - V z‖ ≤ C * (a₀ * R.β z ^ 2 / R.A * (M + R.β z))) ∧
        (Continuous F → Continuous V → Continuous G ∧ Continuous Z)) ∧
      -- translations
      (∀ v b : ℝ², (∀ z, F (z + v) = F z) → (∀ z, V (z + v) = V z + b) →
      (∀ z, R.β (z + v) = R.β z) → (∀ t : Idx R.β R.A a₀, ∃ t', Shift v t t') →
      (∀ z, G (z + v) = G z ∧ Z (z + v) = Z z + b) ∧ ∀ t t' : Idx R.β R.A a₀,
      Shift v t t' → ∀ l s i, W.Y.S ((t', l), s) i = W.Y.S ((t, l), s) i + v) ∧
      -- the nodes are close to those of the reference pair
      ∀ p σ, |W.Y.wh p σ - uW (rh p) σ| ≤ C * (δ + a₀) := by
  obtain ⟨K₁, η₁, hK₁, hη₁, H₁⟩ := exists_values
  obtain ⟨K₂, η₂, hK₂, hη₂, H₂⟩ := exists_parts
  obtain ⟨η₃, hη₃, H₃⟩ := exists_jump K₂ hK₂
  have hsK := one_le_starK
  have hK₁0 : 0 < K₁ := zero_lt_one.trans_le hK₁
  -- the constants
  obtain ⟨m, hm⟩ : ∃ m, m = min 1 (min η₁ (min η₂ (η₃ / K₂))) := ⟨_, rfl⟩
  have hm0 : 0 < m := by
    rw [hm]
    positivity
  obtain ⟨S, hS⟩ : ∃ S, S = 1000 * starK ^ 2 * K₁ := ⟨_, rfl⟩
  have hS0 : 0 < S := by
    rw [hS]
    positivity
  obtain ⟨C₀, hC₀⟩ : ∃ C₀, C₀ = 2 + 2 * starK * (1 + K₂) := ⟨_, rfl⟩
  have hC₀0 : 0 < C₀ := by
    rw [hC₀]
    positivity
  refine ⟨K₂ + 4 * C₀ + S, min (min 1 η₃) (min (1 / (4 * starK)) (m / (2 * S))), by positivity,
    by positivity, fun δ Cδ a₀ F V R hadm hδ ha hη ↦ ?_⟩
  obtain ⟨⟨e1, e2⟩, e3, e4⟩ : (δ + a₀ ≤ 1 ∧ δ + a₀ ≤ η₃) ∧ δ + a₀ ≤ 1 / (4 * starK) ∧
      δ + a₀ ≤ m / (2 * S) := by
    simpa only [le_min_iff] using hη
  have hG : Good δ Cδ a₀ F V R := by
    refine ⟨hadm, hδ, by linarith, ha, ?_⟩
    have h1 : a₀ ≤ 1 / (4 * starK) := by linarith
    rwa [le_div_iff₀ (by positivity)] at h1
  have he0 : 0 ≤ err δ a₀ := by
    rw [err]
    positivity
  have he : K₁ * err δ a₀ ≤ m / 2 := by
    rw [le_div_iff₀ (by positivity)] at e4
    rw [err]
    rw [hS] at e4
    linarith
  have he1 : err δ a₀ ≤ K₁ * err δ a₀ := le_mul_of_one_le_left he0 hK₁
  have m1 : m ≤ 1 := hm ▸ min_le_left _ _
  have m2 : m ≤ η₁ := hm ▸ (min_le_right _ _).trans (min_le_left _ _)
  have m3 : m ≤ η₂ := hm ▸ (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have m4 : m ≤ η₃ / K₂ :=
    hm ▸ (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
  obtain ⟨W, hW⟩ := H₁ δ Cδ a₀ F V R hG (by linarith)
  have hq := H₂ δ Cδ a₀ F V R hG W (K₁ * err δ a₀) η₁ (by linarith) hW
  have hε : K₂ * (K₁ * err δ a₀) ≤ η₃ := by
    have h1 : K₁ * err δ a₀ ≤ η₃ / K₂ := by linarith
    rwa [le_div_iff₀ hK₂, mul_comm] at h1
  have hA := hadm.A_pos
  have hβ := hadm.β_lip
  obtain ⟨G, Z, hP⟩ := exists_pair hA ha hG.a_lt hβ W
  choose g₀ g B hq using hq
  have hD : ∀ p : Ed R.β R.A a₀, 0 < R.β (eA p) := fun p ↦ (edge_size hadm ha hG.a_le' (atEdge p)).1
  have hC1 : K₂ ≤ K₂ + 4 * C₀ + S := by linarith
  have hC2 : C₀ ≤ K₂ + 4 * C₀ + S := by linarith
  have hC3 : 2 * C₀ ≤ K₂ + 4 * C₀ + S := by linarith
  have hC4 : 4 * C₀ ≤ K₂ + 4 * C₀ + S := by linarith
  refine ⟨W, G, Z, fun q ↦ lin F V q (g q), fun q ↦ (eframe F V R.β (eA q.1) (eB q.1)).AOf
    (edgeL (eA q.1) (eB q.1)) (g q) (B q), hP, fun q z hz ↦ hP.affine hA ha hG.a_lt hβ (hq q) hz,
    fun q d ↦ GFrame.exact_of _ _ (hq q).exact d, fun q ↦ ?_, fun q ↦ ?_, fun q z hz ↦ ?_,
    fun q q' h ↦ H₃ δ Cδ a₀ F V R hG (by linarith) W _ hε q q' h _ _ _ _ _ _ (hq q) (hq q'),
    fun M hM ↦ ⟨fun z ↦ ?_, fun hF hV ↦ ?_⟩, fun v b hF hV hv hs ↦
      ⟨fun z ↦ hP.translate hF hV hv hA ha hG.a_lt hβ hW (by linarith) hs z,
        fun t t' h l s i ↦ h.S hF hV hv hA ha hG.a_lt hβ hW (by linarith) hs l s i⟩, fun p σ ↦ ?_⟩
  · refine (GFrame.norm_gOf (eframe F V R.β (eA q.1) (eB q.1)) (hD q.1).le _ _).trans ?_
    change R.β (eA q.1) * ‖g q‖ ≤ _
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_right ((hq q).norm_g.trans hC1) (hD q.1).le
  · refine ⟨(eframe F V R.β (eA q.1) (eB q.1)).w, fun d ↦ ?_⟩
    rw [GFrame.AOf_apply]
    change ‖R.β (eA q.1) ^ 2 • edgeL (eA q.1) (eB q.1) (B q ((edgeL (eA q.1) (eB q.1)).symm d)) +
      (2 * lin F V q (g q) d - ⟪dvec F (eA q.1), d⟫) • dvec F (eA q.1) + _ - _ - _‖ ≤ _
    rw [add_sub_right_comm, add_sub_cancel_right, add_sub_cancel_right, norm_smul,
      LinearIsometryEquiv.norm_map, Real.norm_of_nonneg (sq_nonneg _)]
    have h1 := (B q).le_of_opNorm_le ((hq q).norm_A.trans hC1) ((edgeL (eA q.1) (eB q.1)).symm d)
    rw [LinearIsometryEquiv.norm_map] at h1
    calc _ ≤ R.β (eA q.1) ^ 2 * ((K₂ + 4 * C₀ + S) * ‖d‖) := by gcongr
      _ = _ := by ring
  · obtain ⟨h1, h2⟩ := hP.bounds hG hK₂.le (by linarith) (hq q) hz
    have hl := edgeH_pos (atEdge q.1).facts.1
    have hD := hD q.1
    rw [← hC₀] at h1 h2
    exact ⟨h1.trans (by gcongr), h2.trans (by gcongr)⟩
  · obtain ⟨h1, h2⟩ := hP.dist_le hG hK₂.le (by linarith) (fun q ↦ ⟨_, _, _, hq q⟩) hM z
    rw [← hC₀] at h1 h2
    have h3 : 0 ≤ a₀ * R.β z ^ 2 / R.A := by positivity
    have h4 : 0 ≤ a₀ * R.β z ^ 2 / R.A * (M + R.β z) := by
      have := (norm_nonneg _).trans h2
      exact (mul_nonneg_iff_of_pos_left (by positivity)).1 this
    exact ⟨h1.trans (mul_le_mul_of_nonneg_right hC3 h3),
      h2.trans (mul_le_mul_of_nonneg_right hC4 h4)⟩
  · exact hP.continuous hG hK₂.le (by linarith) (fun q ↦ ⟨_, _, _, hq q⟩) hM hF hV
  · obtain ⟨_, _, h0⟩ := hW.node p
    refine (h0.near.w_near σ).trans ?_
    have h1 : K₁ * err δ a₀ = S * (δ + a₀) := by
      rw [err, hS]
      ring
    have h2 : 0 ≤ (K₂ + 4 * C₀) * (δ + a₀) := by positivity
    rw [h1, add_mul]
    linarith

end Dyadic

end Confinement
