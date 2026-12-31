/-
Copyright (c) 2026 Sergio Conti, Francesco Maggi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sergio Conti, Francesco Maggi
-/
import Confinement.Mesh.JunctionMain
import Confinement.Mesh.PairMain

/-!
# Summary of Section 4

[CM], Section 4. `mesh_of_pair` shows that the piecewise affine pair in `exists_affine_pair` and the
sites in `exists_second` satisfy the hypotheses of `exists_junctions`. `exists_positions` combines
the three results.
-/

open Set Metric
open scoped RealInnerProductSpace

namespace Confinement

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)

/-- The vector of a linear function. -/
noncomputable def gvec (g : ℝ² →L[ℝ] ℝ) : ℝ² := (InnerProductSpace.toDual ℝ ℝ²).symm g

lemma inner_gvec (g : ℝ² →L[ℝ] ℝ) (d : ℝ²) : ⟪gvec g, d⟫ = g d :=
  InnerProductSpace.toDual_symm_apply

lemma norm_gvec_sub (g : ℝ² →L[ℝ] ℝ) (p : ℝ²) : ‖gvec g - p‖ = ‖g - innerSL ℝ p‖ := by
  rw [← (InnerProductSpace.toDual ℝ ℝ²).norm_map, map_sub, gvec,
    LinearIsometryEquiv.apply_symm_apply]
  rfl

namespace Dyadic

/-- The length of the edges is comparable to `a₀ β / A`. -/
lemma exists_size : ∃ B : ℝ, 0 < B ∧ ∀ (β : ℝ² → ℝ) (A₀ a₀ : ℝ), 0 < A₀ → 0 < a₀ → a₀ < 1 / 2 →
    (∀ z w, |β z - β w| ≤ A₀ * ‖z - w‖) → ∀ (p : Ed β A₀ a₀), ∀ z ∈ tri (T β A₀ a₀ p.1),
      a₀ * β z ≤ B * edgeH (eA p) (eB p) * A₀ := by
  have hsub : {f : ℝ | f ∈ lens ∧ 0 < f} ⊆ lens := fun f hf ↦ hf.1
  have hf : Finite {f : ℝ // f ∈ lens ∧ 0 < f} := (lens_finite.subset hsub).to_subtype
  obtain ⟨m, hm, H⟩ :=
    exists_le_finite (f := fun f : {f : ℝ // f ∈ lens ∧ 0 < f} ↦ f.1) fun f ↦ f.2.2
  refine ⟨8 / m, by positivity, fun β A₀ a₀ hA ha ha' hβ p z hz ↦ ?_⟩
  obtain ⟨f, hf, e⟩ := edgeH_eq p
  have h1 := edgeH_e_pos p
  have hf0 : 0 < f := by
    rw [e] at h1
    exact (mul_pos_iff_of_pos_left (by positivity)).1 h1
  have h3 : m ≤ f := H ⟨f, hf, hf0⟩
  refine (size_T hA.le ha.le hβ p.1 hz).2.trans ?_
  rw [e]
  have h4 : 0 < (2 : ℝ) ^ p.1.1.1.1 := by positivity
  calc (4 + 8 * a₀) * 2 ^ p.1.1.1.1 * A₀ ≤ 8 * 2 ^ p.1.1.1.1 * A₀ := by gcongr; linarith
    _ = 8 / m * (2 ^ p.1.1.1.1 * m) * A₀ := by field_simp
    _ ≤ _ := by gcongr

/-- **The hypotheses of Section 4.5.** `C` is the constant in the bounds for the pair. -/
theorem mesh_of_pair : ∃ (κ K : ℝ) (N : ℕ) (x : Key × ℕ → ℝ), 0 < κ ∧ 1 ≤ K ∧ 1 ≤ N ∧
    ∀ C : ℝ, 0 < C → ∃ B η : ℝ, 1 ≤ B ∧ 0 < η ∧ ∀ (δ Cδ a₀ : ℝ) (F : ℝ² → ℝ) (V : ℝ² → ℝ²)
    (R : Region), Admissible δ Cδ F V R → 0 ≤ δ → 0 < a₀ → δ + a₀ ≤ η → Good δ Cδ a₀ F V R ∧
    ∀ (Y : Coord R.β R.A a₀) (G : ℝ² → ℝ) (g : Fc R.β R.A a₀ → ℝ² →L[ℝ] ℝ),
    (∀ q, ∀ z ∈ tri (Y.S q), G z = F (Y.S q 0) + g q (z - Y.S q 0)) →
    (∀ q, ‖g q - innerSL ℝ (dvec F (eA q.1))‖ ≤ C * R.β (eA q.1)) →
    (∀ q, ∀ z ∈ tri (Y.S q), |G z - F z| ≤ C * (edgeH (eA q.1) (eB q.1) * R.β (eA q.1))) → (∀ p σ,
    |Y.wh p σ - uW (rh p) σ| ≤ C * (δ + a₀)) → MeshOK κ K N x Y ∧ ScalarOK B a₀ F R Y G
    (fun q ↦ gvec (g q)) ∧ ∀ v b : ℝ², (∀ z, F (z + v) = F z) → (∀ z, V (z + v) = V z + b) → (∀ z,
    R.β (z + v) = R.β z) → (∀ z, G (z + v) = G z) → (∀ t : Idx R.β R.A a₀, ∃ t', Shift v t t') →
    (∀ t : Idx R.β R.A a₀, ∃ t', Shift (-v) t t') → (∀ t t' : Idx R.β R.A a₀, Shift v t t' →
    ∀ l s i, Y.S ((t', l), s) i = Y.S ((t, l), s) i + v) → ∃ τ, Trans F V Y G N x v b τ := by
  obtain ⟨N, x, κ, η₁, hN, hκ, hη₁, H₁⟩ := exists_second
  obtain ⟨K₁, hK₁, H₂⟩ := exists_diam
  obtain ⟨K₂, hK₂, H₃⟩ := exists_compare
  obtain ⟨B₁, hB₁, H₄⟩ := exists_size
  have hsK := one_le_starK
  refine ⟨κ, K₁ + K₂, N, x, hκ, by linarith, hN, fun C hC ↦ ⟨1 + C + B₁, min (1 / (4 * starK))
    (η₁ / (2 * C)), by linarith, by positivity, fun δ Cδ a₀ F V R hadm hδ ha hη ↦ ?_⟩⟩
  obtain ⟨e1, e2⟩ := le_min_iff.1 hη
  have hG : Good δ Cδ a₀ F V R := by
    have h1 : a₀ ≤ 1 / (4 * starK) := by linarith
    have h2 : 1 / (4 * starK) ≤ 1 := by
      rw [div_le_one (by positivity)]
      linarith
    refine ⟨hadm, hδ, by linarith, ha, ?_⟩
    rwa [le_div_iff₀ (by positivity)] at h1
  refine ⟨hG, fun Y G g h1 h2 h3 h4 ↦ ?_⟩
  have hA := hadm.A_pos
  have hβ := hadm.β_lip
  have ha' := hG.a_lt
  have h5 : C * (δ + a₀) < η₁ := by
    rw [le_div_iff₀ (by positivity)] at e2
    linarith
  obtain ⟨m1, m2, m3, m4⟩ := H₁ R.β R.A a₀ hA ha ha' hβ Y fun p σ ↦ (h4 p σ).trans_lt h5
  refine ⟨⟨hA, ha, ha', hβ, hκ, by linarith, m1, m2,
    m3, fun q z hz w hw ↦ ?_, fun p p' z hz hz' ↦ ?_⟩,
    ⟨by linarith, fun q z hz ↦ ?_, fun q z hz ↦ ?_, fun q ↦ ?_, fun q z hz ↦ ?_⟩, ?_⟩
  · refine (H₂ R.β R.A a₀ hA ha ha' hβ Y q z hz w hw).trans ?_
    exact mul_le_mul_of_nonneg_right (by linarith) (edgeH_e_pos _).le
  · refine (H₃ R.β R.A a₀ hA ha ha' hβ p p' z hz hz').trans ?_
    exact mul_le_mul_of_nonneg_right (by linarith) (edgeH_e_pos _).le
  · rw [inner_gvec]
    exact h1 q z hz
  · have hD := (edge_size hadm ha hG.a_le' (atEdge q.1)).1
    refine (h3 q z hz).trans ?_
    exact mul_le_mul_of_nonneg_right (by linarith) (mul_pos (edgeH_e_pos _) hD).le
  · have hD := (edge_size hadm ha hG.a_le' (atEdge q.1)).1
    rw [norm_gvec_sub]
    exact (h2 q).trans (mul_le_mul_of_nonneg_right (by linarith) hD.le)
  · obtain ⟨σ, -, hσ⟩ := Y.near_T hA ha ha' hβ hz
    refine (H₄ R.β R.A a₀ hA ha ha' hβ _ z hσ).trans ?_
    rw [(sd_ends hA ha ha' hβ σ q.1).1, (sd_ends hA ha ha' hβ σ q.1).2]
    have := (edgeH_e_pos q.1).le
    gcongr
    linarith
  · intro v b hF hV hv hGv hs hs' hS
    choose τ hτ using hs
    exact ⟨τ, hF, hV, hv, hGv, hτ, Y.orient_S hA ha ha' hβ, fun t l s i ↦ hS t _ (hτ t) l s i,
      fun t l s ↦ m4 v (fun t ↦ ⟨_, hτ t⟩) hs' t _ (hτ t) l s⟩

/-- A larger constant. -/
lemma ScalarOK.mono {B B' a₀ : ℝ} {F : ℝ² → ℝ} {R : Region} {Y : Coord R.β R.A a₀} {G : ℝ² → ℝ}
    {g : Fc R.β R.A a₀ → ℝ²} (S : ScalarOK B a₀ F R Y G g) (h : B ≤ B') (hA : 0 ≤ R.A)
    (hβ : ∀ q : Fc R.β R.A a₀, 0 ≤ R.β (eA q.1)) : ScalarOK B' a₀ F R Y G g where
  one_le := S.one_le.trans h
  aff := S.aff
  near q z hz :=
    (S.near q z hz).trans (mul_le_mul_of_nonneg_right h (mul_nonneg (edgeH_e_pos q.1).le (hβ q)))
  grad q := (S.grad q).trans (mul_le_mul_of_nonneg_right h (hβ q))
  size q z hz := (S.size q z hz).trans (by
    have := (edgeH_e_pos q.1).le
    gcongr)

/-- **[CM], Section 4.** Let `(F, V)` be admissible with small `δ`, and let `a₀` be small. There are
an exact piecewise affine pair `(G, Z)`, sites, and for each `r ∈ [0, 1]` positions of the junctions
with displacements bounded by `C (δ + a₀)`. If the data are periodic, the positions are periodic. -/
theorem exists_positions : ∃ (κ K B C η : ℝ) (N : ℕ) (x : Key × ℕ → ℝ),
    0 < κ ∧ 1 ≤ K ∧ 1 ≤ B ∧ 0 < C ∧ 0 < η ∧ 1 ≤ N ∧ ∀ (δ Cδ a₀ : ℝ) (F : ℝ² → ℝ)
    (V : ℝ² → ℝ²) (R : Region), Admissible δ Cδ F V R → 0 ≤ δ → 0 < a₀ → δ + a₀ ≤ η →
    ∃ (W : Values F V R.β R.A a₀) (G : ℝ² → ℝ) (Z : ℝ² → ℝ²) (g : Fc R.β R.A a₀ → ℝ²)
    (A : Fc R.β R.A a₀ → ℝ² →L[ℝ] ℝ²) (M : MeshOK κ K N x W.Y), IsPair W G Z ∧ ScalarOK B a₀
    F R W.Y G g ∧ (∀ q, ∀ z ∈ tri (W.Y.S q), ‖Z z - V z - (2 * (G z - F z)) • dvec F (eA q.1)‖ ≤
    B * (edgeH (eA q.1) (eB q.1) * R.β (eA q.1) ^ 2)) ∧ (∀ q, ∀ z ∈ tri (W.Y.S q),
    Z z = V (W.Y.S q 0) + A q (z - W.Y.S q 0)) ∧ (∀ q d, ⟪A q d, d⟫ = ⟪g q, d⟫ ^ 2) ∧
    (∀ q q', Crease q q' → R.β (eA q.1) ≤ ‖g q - g q'‖) ∧ ∀ r : ℝ, 0 ≤ r → r ≤ 1 →
    ∃ P m s, Junctions M F V G g r (C * (δ + a₀)) P m s ∧ ∀ v b : ℝ², (∀ z, F (z + v) = F z) → (∀ z,
    V (z + v) = V z + b) → (∀ z, R.β (z + v) = R.β z) → (∀ t : Idx R.β R.A a₀, ∃ t', Shift v t t') →
    (∀ t : Idx R.β R.A a₀, ∃ t', Shift (-v) t t') → ∃ τ τ', Trans F V W.Y G N x v b τ ∧
    Trans F V W.Y G N x (-v) (-b) τ' ∧ (∀ z, Z (z + v) = Z z + b) ∧ ∀ h h' : Dart N x W.Y,
    h'.s₁ = h.s₁ + v → h'.s₂ = h.s₂ + v → P h' = P h ∧ m h' = m h ∧ s h' = s h := by
  obtain ⟨κ, K, N, x, hκ, hK, hN, H₁⟩ := mesh_of_pair
  obtain ⟨C₁, η₁, hC₁, hη₁, H₂⟩ := exists_affine_pair
  obtain ⟨B₁, η₂, hB₁, hη₂, H₁⟩ := H₁ C₁ hC₁
  obtain ⟨B, hBe⟩ : ∃ B, B = B₁ + C₁ := ⟨_, rfl⟩
  have hB : 1 ≤ B := by linarith
  obtain ⟨C, η₃, hC, hη₃, H₃⟩ := exists_junctions κ K B N hκ hK hB
  refine ⟨κ, K, B, C, min η₁ (min η₂ η₃), N, x, hκ, hK, hB, hC, by positivity, hN,
    fun δ Cδ a₀ F V R hadm hδ ha hη ↦ ?_⟩
  obtain ⟨e1, e2, e3⟩ : δ + a₀ ≤ η₁ ∧ δ + a₀ ≤ η₂ ∧ δ + a₀ ≤ η₃ := by
    simpa only [le_min_iff] using hη
  obtain ⟨W, G, Z, g, A, hP, p1, p2, p3, -, p5, p6, -, p8, p9⟩ := H₂ δ Cδ a₀ F V R hadm hδ ha e1
  obtain ⟨hG, H₁⟩ := H₁ δ Cδ a₀ F V R hadm hδ ha e2
  obtain ⟨M, S₁, H₁⟩ := H₁ W.Y G g (fun q z hz ↦ (p1 q z hz).1) p3 (fun q z hz ↦ (p5 q z hz).1) p9
  have S := S₁.mono (by linarith : B₁ ≤ B) M.hA.le fun q ↦ by
    have := (edge_size hadm ha hG.a_le' (atEdge q.1)).1
    exact this.le
  refine ⟨W, G, Z, fun q ↦ gvec (g q), A, M, hP, S, fun q z hz ↦ (p5 q z hz).2.trans
    (mul_le_mul_of_nonneg_right (by linarith) (mul_nonneg (edgeH_e_pos q.1).le (sq_nonneg _))),
    fun q z hz ↦ (p1 q z hz).2, fun q d ↦ ?_, fun q q' hq ↦ ?_, fun r hr0 hr1 ↦ ?_⟩
  · rw [inner_gvec]
    exact p2 q d
  · have e : gvec (g q) - gvec (g q') = (InnerProductSpace.toDual ℝ ℝ²).symm (g q - g q') :=
      (map_sub _ _ _).symm
    rw [e, LinearIsometryEquiv.norm_map]
    exact p6 q q' hq
  · obtain ⟨P, m, s, hJ⟩ := H₃ δ Cδ a₀ F V R x W.Y G _ hG M S e3 r hr0 hr1
    refine ⟨P, m, s, hJ, fun v b hF hV hv hs hs' ↦ ?_⟩
    have hF' : ∀ z, F (z + -v) = F z := fun z ↦ by rw [← hF, neg_add_cancel_right]
    have hV' : ∀ z, V (z + -v) = V z + -b := fun z ↦ by
      have := hV (z + -v)
      rw [neg_add_cancel_right] at this
      rw [this, add_neg_cancel_right]
    have hv' : ∀ z, R.β (z + -v) = R.β z := fun z ↦ by rw [← hv, neg_add_cancel_right]
    obtain ⟨g1, s1⟩ := p8 v b hF hV hv hs
    obtain ⟨g2, s2⟩ := p8 (-v) (-b) hF' hV' hv' hs'
    obtain ⟨τ, hτ⟩ := H₁ v b hF hV hv (fun z ↦ (g1 z).1) hs hs' s1
    obtain ⟨τ', hτ'⟩ := H₁ (-v) (-b) hF' hV' hv' (fun z ↦ (g2 z).1) hs' (by rwa [neg_neg]) s2
    exact ⟨τ, τ', hτ, hτ', fun z ↦ (g1 z).2, hJ.trans v b τ τ' hτ hτ'⟩

end Dyadic

end Confinement
