/-
Copyright (c) 2026 Sergio Conti, Francesco Maggi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sergio Conti, Francesco Maggi
-/
import Confinement.Filling.Polygon

/-!
# The filling lemma: the pairs at the vertices

[CM], proof of Lemma 5.1. For each vertex a pair is defined which is used in the middle of the
sector, and it is related to the exact pairs of the two sides.
-/

open Set Metric Filter Topology
open scoped NNReal

namespace Confinement

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)

/-- In the middle of the sector the distances to the two sides are comparable to the distance to the
vertex. -/
lemma mid_alg {γ θ : ℝ} (h0 : 0 ≤ γ) (hπ : γ ≤ Real.pi) (hθ : 0 < θ) (hθ1 : θ ≤ 1 / 2) {q : ℝ²}
    (h1 : 0 < q 1) (h2 : 0 < refR γ q 1) (h3 : 2 * θ * q 0 < q 1)
    (h4 : 2 * θ * refR γ q 0 < refR γ q 1) : θ * ‖q‖ ≤ q 1 ∧ θ * ‖q‖ ≤ refR γ q 1 := by
  have hs : 0 ≤ Real.sin γ := Real.sin_nonneg_of_nonneg_of_le_pi h0 hπ
  have hc := Real.neg_one_le_cos γ
  have pos : ∀ w : ℝ², 0 < w 1 → 2 * θ * w 0 < w 1 → 0 ≤ w 0 → θ * ‖w‖ ≤ w 1 := fun w k1 k2 k3 ↦ by
    have := vec_norm_le w
    rw [abs_of_nonneg k3, abs_of_pos k1] at this
    have h5 : θ * ‖w‖ ≤ θ * (w 0 + w 1) := by gcongr
    nlinarith
  have neg : ∀ w : ℝ², 0 < w 1 → w 0 < 0 → refR γ w 1 ≤ w 1 := fun w k1 k2 ↦ by
    rw [refR_one]
    nlinarith [mul_nonneg hs (neg_nonneg.2 k2.le)]
  have hn : ‖refR γ q‖ = ‖q‖ := (refR γ).norm_map q
  rcases le_or_gt 0 (q 0) with k | k <;> rcases le_or_gt 0 (refR γ q 0) with k' | k'
  · exact ⟨pos q h1 h3 k, hn ▸ pos _ h2 h4 k'⟩
  · have := neg _ h2 k'
    rw [refR_refR] at this
    have h5 := pos q h1 h3 k
    exact ⟨h5, h5.trans this⟩
  · have := neg _ h1 k
    have h5 := pos _ h2 h4 k'
    rw [hn] at h5
    exact ⟨h5.trans this, h5⟩
  · exfalso
    have k1 := neg _ h1 k
    have k2 := neg _ h2 k'
    rw [refR_refR] at k2
    have k3 : refR γ q 1 = q 1 := le_antisymm k1 k2
    rw [refR_one] at k3
    rw [refR_zero] at k'
    have k4 : 0 ≤ q 1 * (1 + Real.cos γ) := mul_nonneg h1.le (by linarith)
    have k5 : 0 ≤ Real.sin γ * -q 0 := mul_nonneg hs (by linarith)
    have k6 : q 1 * (1 + Real.cos γ) = 0 := by linarith
    have k7 : Real.cos γ = -1 := by
      rcases mul_eq_zero.1 k6 with h | h <;> linarith
    have k8 : 0 ≤ Real.sin γ * q 1 := mul_nonneg hs h1.le
    rw [k7] at k'
    linarith

lemma growth_vec {C₀ M r G : ℝ} {b P W : ℝ²} (h1 : ‖b‖ ≤ M * r) (h2 : ‖P‖ ≤ 2 * M)
    (h3 : |G| ≤ C₀ * r) (h4 : ‖W‖ ≤ C₀ * r) :
    ‖b + (2 * G) • P + W‖ ≤ (M + 4 * C₀ * M + C₀) * r := by
  have h5 : ‖(2 * G) • P‖ ≤ 2 * (C₀ * r) * (2 * M) := by
    rw [norm_smul, Real.norm_eq_abs, abs_mul, abs_two]
    have : 0 ≤ C₀ * r := (abs_nonneg _).trans h3
    gcongr
  exact norm_add₃_le.trans ((add_le_add (add_le_add h1 h5) h4).trans (le_of_eq (by ring)))

namespace PolyData

variable {ι ν : Type} {D : PolyData ι ν} {M Λ μ r₁ m₀ θ σ₁ : ℝ}

/-- The pair along a piece. -/
noncomputable def oG (D : PolyData ι ν) (i : ι) (z : ℝ²) : ℝ :=
  ordG (D.g i) (D.κ i) ((D.F i).loc z)

noncomputable def oV (D : PolyData ι ν) (i : ι) : ℝ² → ℝ² :=
  (D.F i).pull (ordV (D.g i) (D.V i) (D.κ i) (D.m i))

/-- The expression of an exact pair in the frame of an end. -/
structure EndPair (D : PolyData ι ν) (M : ℝ) (e : ι × Bool) (g : ℝ² → ℝ) (V : ℝ² → ℝ²) : Prop where
  side : Side M (D.ℓ e.1) g V (D.κe e) (D.me e)
  gw : ∀ z, g ((D.fr e).loc z) = D.gw e.1 z
  Vw : (D.fr e).pull V = D.Vw e.1
  oG : ∀ z, ordG g (D.κe e) ((D.fr e).loc z) = D.oG e.1 z
  oV : ∀ z, (D.fr e).loc z ∈ sideN M (D.ℓ e.1) →
    (D.fr e).pull (ordV g V (D.κe e) (D.me e)) z = D.oV e.1 z

theorem exists_endPair (H : D.Admissible M Λ μ r₁ m₀) (hM : 1 ≤ M) (e : ι × Bool) :
    ∃ g V, D.EndPair M e g V := by
  obtain ⟨i, b⟩ := e
  cases b
  · exact ⟨D.g i, D.V i, H.exact i, fun _ ↦ rfl, rfl, fun _ ↦ rfl, fun _ _ ↦ rfl⟩
  · have hl : ∀ z, (D.fr (i, true)).loc z = (rv (D.ℓ i)).loc ((D.F i).loc z) :=
      Frame.rev_loc _ _
    refine ⟨fun q ↦ D.g i ((rv (D.ℓ i)).loc q), (rv (D.ℓ i)).pull (D.V i), (H.exact i).rev hM,
      fun z ↦ ?_, Frame.rev_pull _ _ _, fun z ↦ ?_, fun z hz ↦ ?_⟩
    · rw [hl, rv_rv]
      rfl
    · change ordG (fun q ↦ D.g i ((rv (D.ℓ i)).loc q)) (fun x ↦ D.κ i (D.ℓ i - x)) _ = _
      rw [ordG_rev, hl, rv_rv]
      rfl
    · have h1 := ordV_rev (g := D.g i) (V := D.V i) (κ := D.κ i) (m := D.m i) (ℓ := D.ℓ i)
        (q := (D.fr (i, true)).loc z)
        (((H.exact i).smooth_g _ (rv_mem hz)).differentiableAt (by simp))
      have h2 := congrFun (Frame.rev_pull (D.F i) (D.ℓ i)
        (ordV (D.g i) (D.V i) (D.κ i) (D.m i))) z
      change ((D.F i).rev (D.ℓ i)).R.symm (ordV (fun q ↦ D.g i ((rv (D.ℓ i)).loc q)) _
        (fun x ↦ D.κ i (D.ℓ i - x)) (fun x ↦ -D.m i (D.ℓ i - x)) _) = _
      rw [h1]
      exact h2

section

variable (H : D.Admissible M Λ μ r₁ m₀) (hM : 1 ≤ M) (hσ₁ : 0 < σ₁) (hσM : σ₁ * (8 * M ^ 2) ≤ 1)
  (hθ : 0 < θ) (hθ1 : θ ≤ 1 / 2)

include H hM

lemma γ_mem (v : ν) : 0 ≤ D.γ v ∧ D.γ v ≤ Real.pi := by
  have h0 : 0 < 1 / M := by positivity
  rcases H.type v with ⟨h1, h2, -⟩ | ⟨h1, -⟩
  · exact ⟨by linarith, by linarith⟩
  · rw [h1]
    exact ⟨Real.pi_pos.le, le_rfl⟩

omit hM in
lemma snd_loc (v : ν) (z : ℝ²) (j : Fin 2) :
    (D.fr (D.snd v)).loc z j = refR (D.γ v) ((D.fr (D.fst v)).loc z) j := by rw [H.angle]

include hθ hθ1 in
lemma mid_xy {v : ν} {z : ℝ²} (hz : z ∈ D.Ω) (hv : z ∈ D.mid θ σ₁ v) :
    θ * ‖z - (D.fr (D.fst v)).p‖ ≤ (D.fr (D.fst v)).loc z 1 ∧
    θ * ‖z - (D.fr (D.fst v)).p‖ ≤ (D.fr (D.snd v)).loc z 1 := by
  obtain ⟨-, h1, h2⟩ := hv
  have y1 := y_pos H (D.fst v) hz
  have y2 := y_pos H (D.snd v) hz
  rw [snd_loc H, snd_loc H] at h2
  rw [snd_loc H] at y2 ⊢
  have := mid_alg (γ_mem H hM v).1 (γ_mem H hM v).2 hθ hθ1 y1 y2 h1 h2
  rwa [Frame.norm_loc] at this

include hσM hθ hθ1 in
/-- In the middle of the sector the distance to the boundary is comparable to the distance to the
vertex. -/
lemma mid_dist {v : ν} {z : ℝ²} (hz : z ∈ D.Ω) (hv : z ∈ D.mid θ σ₁ v) :
    ∀ q ∈ frontier D.Ω, θ * ‖z - (D.fr (D.fst v)).p‖ ≤ ‖z - q‖ := by
  intro q hq
  have h8 : 8 * σ₁ ≤ 1 / M ^ 2 := by
    rw [le_div_iff₀ (by positivity)]
    linarith
  set p := (D.fr (D.fst v)).p
  have far : 1 / M ^ 2 ≤ ‖p - q‖ → θ * ‖z - p‖ ≤ ‖z - q‖ := fun h ↦ by
    have h1 : ‖p - q‖ ≤ ‖z - q‖ + ‖z - p‖ := by
      rw [show p - q = (z - q) - (z - p) by abel]
      exact norm_sub_le _ _
    have h2 := hv.1
    have h3 := norm_nonneg (z - p)
    change ‖z - p‖ < σ₁ at h2
    nlinarith
  rw [H.bdry] at hq
  rcases hq with hq | hq
  · obtain ⟨j, hj⟩ := mem_iUnion.1 hq
    rcases le_or_gt (1 / M ^ 2) ‖p - q‖ with h | h
    · exact far h
    · obtain ⟨b, hb⟩ := near_vertex H hM v hj h
      have h3 := (dist_loc (D := D) (j, b) z q).2.1
      rw [(mem_side (e := (j, b)).1 hj).1, sub_zero] at h3
      refine le_trans ?_ ((le_abs_self _).trans h3)
      obtain ⟨h4, h5⟩ := mid_xy H hM hθ hθ1 hz hv
      rcases hb with hb | hb <;> rw [hb] <;> assumption
  · exact far (free_vertex H hM v hq)

include hσM hθ hθ1 in
lemma mid_h {v : ν} {z : ℝ²} (hz : z ∈ D.Ω) (hv : z ∈ D.mid θ σ₁ v) :
    θ * ‖z - (D.fr (D.fst v)).p‖ ≤ D.h z ∧ D.h z ≤ ‖z - (D.fr (D.fst v)).p‖ := by
  constructor
  · refine (le_infDist (ex_nonempty H hM)).2 fun q hq ↦ ?_
    rw [dist_eq_norm]
    refine mid_dist H hM hσM hθ hθ1 hz hv q ?_
    rw [H.bdry]
    exact .inl hq
  · rw [← dist_eq_norm]
    exact infDist_le_dist_of_mem (mem_iUnion.2 ⟨_, p_mem H hM (D.fst v)⟩)

end

/-- The relation of the pair at a vertex with one of the two ends. -/
def VNear (D : PolyData ι ν) (M μ C₀ c₀ : ℝ) (e : ι × Bool) (EG : ℝ² → ℝ) (EV : ℝ² → ℝ²) : Prop :=
  ∀ g V, D.EndPair M e g V → ∃ (a : ℝ) (G : ℝ² → ℝ) (W : ℝ² → ℝ²), |D.κe e 0 - 2 * a| ≤ μ ∧
    (∀ q : ℝ², 0 < q 1 → q 1 ≤ 1 / M / 4 * q 0 → ‖q‖ ≤ 1 → NearRay C₀ c₀ a G W q) ∧
    ∀ z, EG z = gaG (g 0) (fderiv ℝ g 0) G ((D.fr e).loc z) ∧
      EV z = (D.fr e).pull (gaV (fderiv ℝ g 0) (V 0) (fderiv ℝ V 0) G W) z

/-- **The pairs at the vertices.** -/
theorem exists_vertex_pair (hM : 1 ≤ M) : ∃ C₀ c₀ : ℝ, 1 ≤ C₀ ∧ 0 < c₀ ∧
    ∀ θ, 0 < θ → θ ≤ 1 / 2 → ∃ c C K : ℝ, 0 < c ∧ 0 < C ∧ 0 < K ∧ ∀ (ι ν : Type) (D : PolyData ι ν)
    (Λ μ r₁ m₀ σ₁ : ℝ), D.Admissible M Λ μ r₁ m₀ → μ ≤ 1 / (2 * M) → 0 < σ₁ → σ₁ * (8 * M ^ 2) ≤ 1 →
    ∀ v, ∃ (EG : ℝ² → ℝ) (EV : ℝ² → ℝ²), D.VNear M μ C₀ c₀ (D.fst v) EG EV ∧ D.VNear M μ
    C₀ c₀ (D.snd v) EG EV ∧ (∀ z ∈ D.Ω, z ∈ D.mid θ σ₁ v → Germ c C K K (D.h z) EG EV z) ∧
    ∀ z ∈ D.Ω, ‖z - (D.fr (D.fst v)).p‖ ≤ 1 → |EG z - D.Gb (D.fr (D.fst v)).p| ≤ K * ‖z -
    (D.fr (D.fst v)).p‖ ∧ ‖EV z - D.Vb (D.fr (D.fst v)).p‖ ≤ K * ‖z - (D.fr (D.fst v)).p‖ := by
  have hM0 : 0 < M := by linarith
  obtain ⟨C₀, c₀, hC₀, hc₀, Hm⟩ := exists_vmodel hM (γ₀ := 1 / M) (by positivity)
    ((div_le_one hM0).2 hM)
  refine ⟨C₀, c₀, hC₀, hc₀, fun θ hθ hθ1 ↦ ?_⟩
  set M' := M + C₀ with hM'
  have hM'0 : 0 < M' := by positivity
  set K := (M' + (4 * M' * (C₀ + 1) + 1) + C₀) + (M + 4 * C₀ * M + C₀) with hK
  have hKa : M' + (4 * M' * (C₀ + 1) + 1) + C₀ ≤ K := by
    have : 0 ≤ M + 4 * C₀ * M + C₀ := by positivity
    linarith
  have hKb : M + 4 * C₀ * M + C₀ ≤ K := by
    have : 0 ≤ M' + (4 * M' * (C₀ + 1) + 1) + C₀ := by positivity
    linarith
  refine ⟨c₀ * θ ^ 2, C₀ / θ ^ 2, K, by positivity, by positivity, by positivity,
    fun ι ν D Λ μ r₁ m₀ σ₁ H hμ hσ₁ hσM v ↦ ?_⟩
  set i := (D.fst v).1 with hi
  set F := D.fr (D.fst v) with hF
  obtain ⟨g₁, V₁, P₁⟩ := exists_endPair H hM (D.fst v)
  -- the curvature
  have h0N : ∀ e, (0 : ℝ²) ∈ sideN M (D.ℓ e) := fun e ↦ by
    have h1 : 0 < 1 / M := by positivity
    have h2 := H.length e
    exact ⟨⟨by simpa using h1, by simpa using (by linarith : 0 < D.ℓ e + 1 / M)⟩, by simpa using h1⟩
  have hς : |D.ς v| = 1 ∧ D.ς v * D.ς v = 1 := by
    rcases H.type v with ⟨-, -, h⟩ | ⟨-, h⟩ <;> rw [h] <;> norm_num
  set a := D.κe (D.fst v) 0 / 2 with ha
  have ka := (P₁.side.bd_κ 0 (by simpa using (h0N i).1)).1
  have kb := P₁.side.κ_ge 0 (by simpa using (h0N i).1)
  have ha0 : |a| = |D.κe (D.fst v) 0| / 2 := by rw [ha, abs_div, abs_two]
  obtain ⟨G, W, X⟩ := Hm (D.γ v) (D.ς v) a (H.type v) (by
    rw [ha0, div_le_div_iff₀ (by positivity) (by norm_num)]
    linarith) (by rw [ha0]; linarith)
  -- the pair
  set T := fderiv ℝ (D.gw i) F.p with hT
  set B := fderiv ℝ (D.Vw i) F.p with hB
  set EG : ℝ² → ℝ := fun z ↦ D.Gb F.p + T (z - F.p) + G (F.loc z) with hEG
  set EV : ℝ² → ℝ² := fun z ↦ D.Vb F.p + B (z - F.p) + (2 * G (F.loc z)) • gradv T + F.pull W z
    with hEV
  have hμ0 : 0 ≤ μ := (abs_nonneg _).trans (H.curv v)
  -- the gauge, for both ends
  have gau : ∀ (e : ι × Bool) (g : ℝ² → ℝ) (V : ℝ² → ℝ²), D.EndPair M e g V → (D.fr e).p = F.p →
      fderiv ℝ (D.gw e.1) F.p = T → fderiv ℝ (D.Vw e.1) F.p = B →
      ∀ (G' : ℝ² → ℝ) (W' : ℝ² → ℝ²), (∀ z, G' ((D.fr e).loc z) = G (F.loc z)) →
        (∀ z, (D.fr e).pull W' z = F.pull W z) →
      ∀ z, EG z = gaG (g 0) (fderiv ℝ g 0) G' ((D.fr e).loc z) ∧
        EV z = (D.fr e).pull (gaV (fderiv ℝ g 0) (V 0) (fderiv ℝ V 0) G' W') z :=
    fun e g V P hp hgT hVB G' W' hG' hW' z ↦ by
      obtain ⟨h1, h2⟩ := gauge_loc (F := D.fr e) (g := g) (V := V)
        ((P.side.smooth_g 0 (h0N _)).differentiableAt (by simp))
        ((P.side.smooth_V 0 (h0N _)).differentiableAt (by simp)) G' W' z
      have h3 : (fun q ↦ g ((D.fr e).loc q)) = D.gw e.1 := funext P.gw
      have h4 := H.bd_exact e.1 (D.fr e).p (p_mem H hM e)
      rw [h3, P.gw, hp, hgT, hG', ← hp, ← h4.1, hp] at h1
      rw [h3, P.Vw, hp, hgT, hVB, hG', hW', ← hp, ← h4.2, hp] at h2
      exact ⟨h1.symm, h2.symm⟩
  have g1 := gau (D.fst v) g₁ V₁ P₁ rfl rfl rfl G W (fun _ ↦ rfl) (fun _ ↦ rfl)
  refine ⟨EG, EV, fun g V P ↦ ⟨a, G, W, ?_, X.near₁, gau _ g V P rfl rfl rfl G W (fun _ ↦ rfl)
    (fun _ ↦ rfl)⟩, fun g V P ↦ ⟨D.ς v * a, _, _, ?_, X.near₂, gau _ g V P (snd_p H v)
      (H.grad v).1.symm (H.grad v).2.symm _ _ (fun z ↦ ?_) fun z ↦ ?_⟩, fun z hz hv ↦ ?_,
      fun z hz hz1 ↦ ?_⟩
  · rw [ha, mul_div_cancel₀ _ two_ne_zero, sub_self, abs_zero]
    exact hμ0
  · have h1 : D.κe (D.snd v) 0 - 2 * (D.ς v * a) =
        -(D.ς v * (D.κe (D.fst v) 0 - D.ς v * D.κe (D.snd v) 0)) := by
      rw [ha]
      linear_combination -(D.κe (D.snd v) 0) * hς.2
    rw [h1, abs_neg, abs_mul, hς.1, one_mul]
    exact H.curv v
  · simp only [H.angle, refR_refR, hF]
  · -- the rotation of the second frame
    have h1 : ∀ d, (D.fr (D.snd v)).R d = refR (D.γ v) (F.R d) := fun d ↦ by
      have := H.angle v (d + F.p)
      rw [Frame.loc, Frame.loc, snd_p H, add_sub_cancel_right] at this
      exact this
    simp only [Frame.pull, H.angle, refR_refR]
    rw [LinearIsometryEquiv.symm_apply_eq, h1, F.R.apply_symm_apply]
  · -- the middle of the sector
    obtain ⟨h1, h2⟩ := mid_xy H hM hθ hθ1 hz hv
    obtain ⟨h3, h4⟩ := mid_h H hM hσM hθ hθ1 hz hv
    have h5 := hv.1
    have hσ1 : σ₁ ≤ 1 := by nlinarith
    have hy := y_pos H (D.fst v) hz
    change ‖z - F.p‖ < σ₁ at h5
    change θ * ‖z - F.p‖ ≤ F.loc z 1 at h1
    change θ * ‖z - F.p‖ ≤ D.h z at h3
    change D.h z ≤ ‖z - F.p‖ at h4
    change 0 < F.loc z 1 at hy
    rw [snd_loc H] at h2
    change θ * ‖z - F.p‖ ≤ refR (D.γ v) (F.loc z) 1 at h2
    rw [← Frame.norm_loc] at h1 h2 h3 h4 h5
    have hne : F.loc z ≠ 0 := fun h ↦ by rw [h] at hy; simp at hy
    have hn : 0 < ‖F.loc z‖ := norm_pos_iff.2 hne
    have k1 := X.mid θ hθ (F.loc z) hne h1 h2 (by linarith)
    have hGz : |G (F.loc z)| ≤ M' := by
      refine (X.gG _ hy).trans ?_
      have : ‖F.loc z‖ ^ 2 ≤ 1 := pow_le_one₀ hn.le (by linarith)
      nlinarith
    have k2 :=
      k1.gauge (M := M') (g₁ 0) (p := fderiv ℝ g₁ 0) (V₁ 0) (B := fderiv ℝ V₁ 0) (fun d ↦ by
      have := P₁.side.exact 0 (h0N _) d
      rw [qs_eq_inner ((P₁.side.smooth_V 0 (h0N _)).differentiableAt (by simp))] at this
      linarith) ((P₁.side.grad_g 0 (h0N _)).trans (by linarith))
      ((P₁.side.grad_V 0 (h0N _)).trans (by linarith)) hGz
    refine (k2.loc.congr (.of_forall fun z ↦ (g1 z).1) (.of_forall fun z ↦ (g1 z).2)).mono hKa
      ?_ ?_ ?_
    · refine le_trans ?_ hKa
      have : 0 ≤ M' + (4 * M' * (C₀ + 1) + 1) := by positivity
      linarith
    · have hh : 0 ≤ D.h z := infDist_nonneg
      gcongr
    · rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
      calc _ = C₀ * (θ * ‖F.loc z‖) ^ 2 := by ring
        _ ≤ _ := by gcongr
  · -- the growth
    have hy := y_pos H (D.fst v) hz
    change 0 < F.loc z 1 at hy
    change ‖z - F.p‖ ≤ 1 at hz1
    change |EG z - D.Gb F.p| ≤ K * ‖z - F.p‖ ∧ ‖EV z - D.Vb F.p‖ ≤ K * ‖z - F.p‖
    have hTn : ‖T‖ ≤ M := by
      have h1 := P₁.side.grad_g 0 (h0N _)
      have h3 : (fun q ↦ g₁ (F.loc q)) = D.gw i := funext P₁.gw
      have h4 : DifferentiableAt ℝ g₁ (F.loc F.p) := by
        rw [Frame.loc_p]
        exact (P₁.side.smooth_g 0 (h0N _)).differentiableAt (by simp)
      rw [hT, ← h3, fderiv_loc h4, Frame.loc_p]
      exact (norm_comp_R _).trans h1
    have hBn : ∀ d, ‖B d‖ ≤ M * ‖d‖ := fun d ↦ by
      have h1 := P₁.side.grad_V 0 (h0N _)
      have h4 : DifferentiableAt ℝ V₁ (F.loc F.p) := by
        rw [Frame.loc_p]
        exact (P₁.side.smooth_V 0 (h0N _)).differentiableAt (by simp)
      have h5 := (fderiv_pull h4).fderiv
      have h6 : B = fderiv ℝ (F.pull V₁) F.p := by rw [hB, ← P₁.Vw]
      rw [h6, h5, Frame.loc_p]
      change ‖F.R.symm (fderiv ℝ V₁ 0 (F.R d))‖ ≤ _
      rw [LinearIsometryEquiv.norm_map, ← F.R.norm_map d]
      exact ContinuousLinearMap.le_of_opNorm_le _ h1 _
    have hP : ‖gradv T‖ ≤ 2 * M := by
      have : ∀ k, |gradv T k| ≤ M := fun k ↦ by
        have := T.le_of_opNorm_le hTn (e k)
        simpa [gradv, e] using this
      exact (vec_norm_le _).trans (by linarith [this 0, this 1])
    set r := ‖z - F.p‖ with hr
    have hr0 : 0 ≤ r := norm_nonneg _
    have b1 := X.gG _ hy
    have b2 := X.gW _ hy (by rwa [Frame.norm_loc])
    rw [Frame.norm_loc, ← hr] at b1 b2
    have b3 := T.le_of_opNorm_le hTn (z - F.p)
    have b4 := hBn (z - F.p)
    rw [← hr] at b3 b4
    have r2 : r ^ 2 ≤ r := by nlinarith
    have r3 : r ^ 3 ≤ r := by nlinarith
    have b1' : |G (F.loc z)| ≤ C₀ * r := b1.trans (by gcongr)
    have hKr : (M + 4 * C₀ * M + C₀) * r ≤ K * r := by gcongr
    constructor
    · rw [show EG z - D.Gb F.p = T (z - F.p) + G (F.loc z) by simp only [hEG]; ring]
      refine (abs_add_le _ _).trans ((add_le_add b3 b1').trans (hKr.trans' ?_))
      have : 0 ≤ 4 * C₀ * M * r := by positivity
      linarith
    · rw [show EV z - D.Vb F.p = B (z - F.p) + (2 * G (F.loc z)) • gradv T + F.pull W z by
        simp only [hEV]; abel]
      exact (growth_vec b4 hP b1' (by
        rw [Frame.pull, LinearIsometryEquiv.norm_map]
        exact b2.trans (by gcongr))).trans hKr

end PolyData

end Confinement
