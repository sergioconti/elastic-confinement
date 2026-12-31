/-
Copyright (c) 2026 Sergio Conti, Francesco Maggi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sergio Conti, Francesco Maggi
-/
import Confinement.Filling.Cones

/-!
# The filling lemma: all pairs close to the boundary

[CM], proof of Lemma 5.1. This file collects the estimates for the pairs close to the pieces and in
the middle of the sectors at the vertices, with their boundary values.
-/

open Set Metric Filter Topology
open scoped NNReal

namespace Confinement

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)

lemma conv_near {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {a b t : E} {s X : ℝ}
    (h0 : 0 ≤ s) (h1 : s ≤ 1) (ha : ‖a - t‖ ≤ X) (hb : s ≠ 0 → ‖b - t‖ ≤ X) :
    ‖a + s • (b - a) - t‖ ≤ X := by
  rcases eq_or_ne s 0 with h | h
  · rwa [h, zero_smul, add_zero]
  · rw [show a + s • (b - a) - t = (1 - s) • (a - t) + s • (b - t) by module]
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg h0,
      abs_of_nonneg (by linarith)]
    have h2 := mul_le_mul_of_nonneg_left ha (by linarith : 0 ≤ 1 - s)
    have h3 := mul_le_mul_of_nonneg_left (hb h) h0
    linarith

lemma conv_near' {a b t s X : ℝ} (h0 : 0 ≤ s) (h1 : s ≤ 1) (ha : |a - t| ≤ X)
    (hb : s ≠ 0 → |b - t| ≤ X) : |a + s * (b - a) - t| ≤ X :=
  conv_near (E := ℝ) h0 h1 ha hb

namespace PolyData

variable {ι ν : Type} {D : PolyData ι ν} {M Λ μ r₁ m₀ θ σ₁ : ℝ}

/-- The boundary values of the pair along a piece. -/
lemma cone_trace (H : D.Admissible M Λ μ r₁ m₀) (hM : 1 ≤ M) (hσM : σ₁ * (8 * M ^ 2) ≤ 1)
    (hθ : 0 < θ) (hθM : θ * (24 * M) ≤ 1) {e : ι × Bool} {z : ℝ²} (hz : z ∈ D.Ω)
    (hc : z ∈ D.cone θ σ₁ e) {q : ℝ²} (hq : q ∈ frontier D.Ω) :
    |D.oG e.1 z - D.Gb q| ≤ 11 * M ^ 4 * ‖z - q‖ ∧
      ‖D.oV e.1 z - D.Vb q‖ ≤ 11 * M ^ 4 * ‖z - q‖ := by
  obtain ⟨g, V, P⟩ := exists_endPair H hM e
  obtain ⟨hsN, -⟩ := cone_sideN H hM hσM hz hc
  have hy := y_pos H e hz
  obtain ⟨f1, f2, -, -⟩ := cone_far H hM hσM hθ hθM hz hc
  have hd := cone_dist H hM hσM hθ hθM hz hc q hq
  obtain ⟨t1, t2⟩ := P.side.ord_trace hM hsN hy
  have hf : (D.fr e).loc (D.foot e z) = !₂[(D.fr e).loc z 0, 0] := Frame.loc_pt _ _
  obtain ⟨b1, b2⟩ := H.bd_exact _ _ f1
  obtain ⟨l1, l2⟩ := H.bd_lip _ (side_frontier H f1) q hq
  have hfq : ‖D.foot e z - q‖ ≤ 2 * ‖z - q‖ := by
    rw [show D.foot e z - q = (z - q) - (z - D.foot e z) by abel]
    refine (norm_sub_le _ _).trans ?_
    rw [f2]
    linarith
  have hM4 : M ≤ M ^ 4 := le_self_pow₀ hM (by norm_num)
  have hdn := norm_nonneg (z - q)
  have k1 : M * ‖D.foot e z - q‖ ≤ 2 * M ^ 4 * ‖z - q‖ := by
    calc _ ≤ M ^ 4 * (2 * ‖z - q‖) := by gcongr
      _ = _ := by ring
  have k2 : 9 * M ^ 4 * (D.fr e).loc z 1 ≤ 9 * M ^ 4 * ‖z - q‖ := by gcongr
  rw [← hf, P.gw, ← b1, P.oG] at t1
  constructor
  · rw [show D.oG e.1 z - D.Gb q = (D.oG e.1 z - D.Gb (D.foot e z)) +
      (D.Gb (D.foot e z) - D.Gb q) by ring]
    exact (abs_add_le _ _).trans (by linarith)
  · have t3 : ‖D.oV e.1 z - D.Vb (D.foot e z)‖ ≤ 9 * M ^ 4 * (D.fr e).loc z 1 := by
      rw [b2, ← P.Vw, ← P.oV z hsN, Frame.pull, Frame.pull, ← map_sub,
        LinearIsometryEquiv.norm_map, hf]
      exact t2
    rw [show D.oV e.1 z - D.Vb q = (D.oV e.1 z - D.Vb (D.foot e z)) +
      (D.Vb (D.foot e z) - D.Vb q) by abel]
    exact (norm_add_le _ _).trans (by linarith)

/-- The pair along a piece continues the exact pair. -/
lemma cone_first (H : D.Admissible M Λ μ r₁ m₀) (hM : 1 ≤ M) (hσM : σ₁ * (8 * M ^ 2) ≤ 1)
    {e : ι × Bool} {z : ℝ²} (hz : z ∈ D.Ω) (hc : z ∈ D.cone θ σ₁ e) :
    |D.oG e.1 z - D.gw e.1 z| ≤ 8 * M ^ 4 * (D.fr e).loc z 1 ^ 2 ∧
      ‖D.oV e.1 z - D.Vw e.1 z‖ ≤ 8 * M ^ 4 * (D.fr e).loc z 1 ^ 2 := by
  obtain ⟨g, V, P⟩ := exists_endPair H hM e
  obtain ⟨hsN, -⟩ := cone_sideN H hM hσM hz hc
  obtain ⟨t1, -, t2⟩ := P.side.ord_first hM hsN (y_pos H e hz)
  rw [P.gw, P.oG] at t1
  have hM4 : M ≤ M ^ 4 := le_self_pow₀ hM (by norm_num)
  constructor
  · refine t1.trans ?_
    gcongr
    have : 0 ≤ M ^ 4 := by positivity
    linarith
  · rw [← P.Vw, ← P.oV z hsN, Frame.pull, Frame.pull, ← map_sub, LinearIsometryEquiv.norm_map]
    exact t2

/-- The given pair continues the exact pair. -/
lemma free_first (H : D.Admissible M Λ μ r₁ m₀) (hM : 1 ≤ M) (hσM : σ₁ * (8 * M ^ 2) ≤ 1)
    {e : ι × Bool} {z : ℝ²} (hz : z ∈ D.Ω) (hc : z ∈ D.cone θ σ₁ e) (hΦ : z ∈ D.nearΦ (1 / M)) :
    |D.GF z - D.gw e.1 z| ≤ 8 * M ^ 4 * (D.fr e).loc z 1 ^ 2 ∧
      ‖D.VF z - D.Vw e.1 z‖ ≤ 8 * M ^ 4 * (D.fr e).loc z 1 ^ 2 := by
  obtain ⟨g, V, P⟩ := exists_endPair H hM e
  obtain ⟨hsN, hy1⟩ := cone_sideN H hM hσM hz hc
  have hy := y_pos H e hz
  have N := near_side H P hz hΦ hsN hc.1.le (by linarith [len_pos H hM e.1, hc.2.1]) hy1
  set F := D.fr e with hF
  set y := F.loc z 1 with hyd
  have hyM : y ≤ 1 := hy1.le.trans ((div_le_one (by linarith)).2 hM)
  have hzz : F.inv.loc (F.loc z) = z := by rw [Frame.inv_loc, Frame.pt_loc]
  have hM4 : M ≤ M ^ 4 := le_self_pow₀ hM (by norm_num)
  have hM2 : M ^ 2 ≤ M ^ 4 := pow_le_pow_right₀ hM (by norm_num)
  have n1 := N.val
  simp only [hzz] at n1
  rw [P.gw] at n1
  have k1 : M * y ^ 2 ≤ M ^ 4 * y ^ 2 := by gcongr
  have k2 : M ^ 2 * y ^ 2 ≤ M ^ 4 * y ^ 2 := by gcongr
  have k0 : 0 ≤ M ^ 4 * y ^ 2 := by positivity
  refine ⟨by linarith, ?_⟩
  have e1 : F.R (D.VF z - D.Vw e.1 z) = F.inv.pull D.VF (F.loc z) - V (F.loc z) := by
    rw [map_sub, ← P.Vw, Frame.pull, Frame.pull, hzz]
    congr 1
    exact F.R.apply_symm_apply _
  have hk : ∀ k, |F.R (D.VF z - D.Vw e.1 z) k| ≤ 4 * M ^ 4 * y ^ 2 := fun k ↦ by
    have h1 := N.vec k
    simp only [hzz] at h1
    rw [P.gw] at h1
    have h2 : |fderiv ℝ g (F.loc z) (Confinement.e k)| ≤ M := by
      simpa [Confinement.e] using (fderiv ℝ g (F.loc z)).le_of_opNorm_le (P.side.grad_g _ hsN)
        (Confinement.e k)
    have h3 : |2 * (D.GF z - D.gw e.1 z) * fderiv ℝ g (F.loc z) (Confinement.e k)| ≤
        2 * (M * y ^ 2) * M := by
      rw [abs_mul, abs_mul, abs_two]
      gcongr
    have h4 : M * y ^ 3 ≤ M * y ^ 2 := by
      gcongr ?_ * ?_
      exact pow_le_pow_of_le_one hy.le hyM (by norm_num)
    rw [e1, PiLp.sub_apply]
    change |_ - _ - _| ≤ M * y ^ 3 at h1
    rw [abs_le] at h1 h3 ⊢
    constructor <;> linarith
  rw [← F.R.norm_map]
  exact (vec_norm_le _).trans ((add_le_add (hk 0) (hk 1)).trans (le_of_eq (by ring)))

/-- The properties of the pair close to one half of a piece. -/
structure PiecePair (D : PolyData ι ν) (M θ c C K : ℝ) (EG : ν → ℝ² → ℝ) (EV : ν → ℝ² → ℝ²)
    (e : ι × Bool) (AG : ℝ² → ℝ) (AV : ℝ² → ℝ²) (z : ℝ²) : Prop where
  germ : Germ c C K K (D.h z) AG AV z
  trace : ∀ q ∈ frontier D.Ω, ‖z - q‖ < 1 / M →
    |AG z - D.Gb q| ≤ K * ‖z - q‖ ∧ ‖AV z - D.Vb q‖ ≤ K * ‖z - q‖
  far : D.ℓ e.1 / 3 ≤ (D.fr e).loc z 0 → AG z = D.oG e.1 z ∧ AV z = D.oV e.1 z
  vertex : ∀ v, e = D.fst v ∨ e = D.snd v → 2 * θ * (D.fr e).loc z 0 < (D.fr e).loc z 1 →
    AG z = EG v z ∧ AV z = EV v z
  free : (D.fr e).p ∈ D.Φ → (D.fr e).loc z 0 ≤ 1 / (16 * M) → AG z = D.GF z ∧ AV z = D.VF z
  first : (D.fr e).loc z 1 < θ * (D.fr e).loc z 0 →
    |AG z - D.gw e.1 z| ≤ K * (D.fr e).loc z 1 ^ 2 ∧
      ‖AV z - D.Vw e.1 z‖ ≤ K * (D.fr e).loc z 1 ^ 2

lemma end_p (H : D.Admissible M Λ μ r₁ m₀) {e : ι × Bool} {v : ν}
    (hv : e = D.fst v ∨ e = D.snd v) : (D.fr e).p = (D.fr (D.fst v)).p := by
  rcases hv with hv | hv
  · rw [hv]
  · rw [hv, snd_p H]

set_option maxHeartbeats 1000000 in
-- one long proof, with the cases for all neighbors of a piece
/-- **The pairs close to the boundary.** -/
theorem exists_pieces (hM : 1 ≤ M) : ∃ θ μ₀ σ₁ c C K : ℝ, 0 < θ ∧ θ * (24 * M) ≤ 1 ∧ 0 < μ₀ ∧
    0 < σ₁ ∧ σ₁ * (32 * M ^ 2) ≤ 1 ∧ 0 < c ∧ 0 < C ∧ M ≤ K ∧
    ∀ (ι ν : Type) (D : PolyData ι ν) (Λ μ r₁ m₀ : ℝ), D.Admissible M Λ μ r₁ m₀ → μ ≤ μ₀ →
      ∃ (EG : ν → ℝ² → ℝ) (EV : ν → ℝ² → ℝ²) (AG : ι × Bool → ℝ² → ℝ) (AV : ι × Bool → ℝ² → ℝ²),
        (∀ v, ∀ z ∈ D.Ω, z ∈ D.mid θ σ₁ v → Germ c C K K (D.h z) (EG v) (EV v) z ∧
          ∀ q ∈ frontier D.Ω, |EG v z - D.Gb q| ≤ K * ‖z - q‖ ∧ ‖EV v z - D.Vb q‖ ≤ K * ‖z - q‖) ∧
        ∀ e, ∀ z ∈ D.Ω, z ∈ D.cone θ σ₁ e → D.PiecePair M θ c C K EG EV e (AG e) (AV e) z := by
  have hM0 : 0 < M := by linarith
  obtain ⟨C₀, c₀, hC₀, hc₀, Hp⟩ := exists_vertex_pair hM
  obtain ⟨χ, hχ01, hχ0, hχ1, θ₁, hθ₁, Hc⟩ := exists_cone_vertex hM hC₀ hc₀
  obtain ⟨ξ, hξ01, hξ1, hξ0, σ₃, cf, Cf, Kf, hσ₃, hcf, hCf, hKf, Hf⟩ := exists_cone_free hM
  set θ := min θ₁ (1 / (24 * M)) with hθd
  have hθ : 0 < θ := by positivity
  have hθM : θ * (24 * M) ≤ 1 := by
    rw [← le_div_iff₀ (by positivity)]
    exact min_le_right _ _
  have hθ24 : θ ≤ 1 / 24 := by nlinarith
  obtain ⟨μ₁, σ₂, cv, Cv, Kv, hμ₁, hσ₂, hcv, hCv, hKv, Hc⟩ := Hc θ hθ (min_le_left _ _) hθM
  obtain ⟨cm, Cm, Km, hcm, hCm, hKm, Hp⟩ := Hp θ hθ (by linarith)
  set σ₁ := min (min σ₂ σ₃) (min (θ / (4 * M)) (1 / (32 * M ^ 2))) with hσd
  have hσ₁ : 0 < σ₁ := by positivity
  have s1 : σ₁ ≤ σ₂ := (min_le_left _ _).trans (min_le_left _ _)
  have s2 : σ₁ ≤ σ₃ := (min_le_left _ _).trans (min_le_right _ _)
  have s3 : σ₁ ≤ θ / (4 * M) := (min_le_right _ _).trans (min_le_left _ _)
  have s4 : σ₁ * (32 * M ^ 2) ≤ 1 := by
    rw [← le_div_iff₀ (by positivity)]
    exact (min_le_right _ _).trans (min_le_right _ _)
  have hσM : σ₁ * (8 * M ^ 2) ≤ 1 := by
    have : 0 ≤ σ₁ * M ^ 2 := by positivity
    linarith
  set KE := (Km + M) * (2 / θ) + M with hKE
  have hKE0 : 0 < KE := by positivity
  set K := Kv + Km + Kf + KE + 11 * M ^ 4 with hK
  have hM4 : 0 < M ^ 4 := by positivity
  have hM14 : M ≤ M ^ 4 := le_self_pow₀ hM (by norm_num)
  have kv : Kv ≤ K := by linarith
  have km : Km ≤ K := by linarith
  have kf : Kf ≤ K := by linarith
  have ke : KE ≤ K := by linarith
  have k11 : 11 * M ^ 4 ≤ K := by linarith
  have k8 : 8 * M ^ 4 ≤ K := by linarith
  have kM : M ≤ K := by linarith
  set c := min cv (min cm cf) with hc
  set C := max Cv (max Cm Cf) with hC
  have c1 : c ≤ cv := min_le_left _ _
  have c2 : c ≤ cm := (min_le_right _ _).trans (min_le_left _ _)
  have c3 : c ≤ cf := (min_le_right _ _).trans (min_le_right _ _)
  have C1 : Cv ≤ C := le_max_left _ _
  have C2 : Cm ≤ C := (le_max_left _ _).trans (le_max_right _ _)
  have C3 : Cf ≤ C := (le_max_right _ _).trans (le_max_right _ _)
  refine ⟨θ, min μ₁ (1 / (2 * M)), σ₁, c, C, K, hθ, hθM, by positivity, hσ₁, s4, by positivity,
    by positivity, kM, fun ι ν D Λ μ r₁ m₀ H hμ ↦ ?_⟩
  choose EG EV E1 E2 E3 E4 using
    Hp ι ν D Λ μ r₁ m₀ σ₁ H (hμ.trans (min_le_right _ _)) hσ₁ hσM
  -- the boundary values of the pair at a vertex
  have Etr :
      ∀ v, ∀ z ∈ D.Ω, ‖z - (D.fr (D.fst v)).p‖ ≤ 1 → ∀ q ∈ frontier D.Ω, ‖z - (D.fr (D.fst v)).p‖ ≤
      2 / θ * ‖z - q‖ → |EG v z - D.Gb q| ≤ K * ‖z - q‖ ∧ ‖EV v z - D.Vb q‖ ≤ K * ‖z - q‖ :=
    fun v z hz h1 q hq h2 ↦ by
    obtain ⟨g1, g2⟩ := E4 v z hz h1
    obtain ⟨l1, l2⟩ := H.bd_lip _ (side_frontier H (p_mem H hM (D.fst v))) q hq
    set p := (D.fr (D.fst v)).p
    have h3 : ‖p - q‖ ≤ ‖z - p‖ + ‖z - q‖ := by
      rw [show p - q = (z - q) - (z - p) by abel]
      exact (norm_sub_le _ _).trans (by linarith)
    have h4 : Km * ‖z - p‖ + M * ‖p - q‖ ≤ K * ‖z - q‖ := by
      calc _ ≤ Km * ‖z - p‖ + M * (‖z - p‖ + ‖z - q‖) := by gcongr
        _ = (Km + M) * ‖z - p‖ + M * ‖z - q‖ := by ring
        _ ≤ (Km + M) * (2 / θ * ‖z - q‖) + M * ‖z - q‖ := by gcongr
        _ = KE * ‖z - q‖ := by rw [hKE]; ring
        _ ≤ _ := by gcongr
    constructor
    · rw [show EG v z - D.Gb q = (EG v z - D.Gb p) + (D.Gb p - D.Gb q) by ring]
      exact (abs_add_le _ _).trans (by linarith)
    · rw [show EV v z - D.Vb q = (EV v z - D.Vb p) + (D.Vb p - D.Vb q) by abel]
      exact (norm_add_le _ _).trans (by linarith)
  have hσ1 : σ₁ ≤ 1 := by nlinarith
  have key : ∀ e, ∃ AG AV, ∀ z ∈ D.Ω, z ∈ D.cone θ σ₁ e → D.PiecePair M θ c C K EG EV e AG AV z :=
    fun e ↦ by
      by_cases hp : (D.fr e).p ∈ D.Φ
      · -- a free end
        refine ⟨bl (fun z ↦ ξ ((D.fr e).loc z 0)) (D.oG e.1) D.GF,
          blV (fun z ↦ ξ ((D.fr e).loc z 0)) (D.oV e.1) D.VF, fun z hz hzc ↦ ?_⟩
        have gm := Hf ι ν D Λ μ r₁ m₀ θ σ₁ H hθ hθM s2 hσM e hp z hz hzc
        have hy := y_pos H e hz
        have hx0 := hzc.1
        have hh := cone_h H hM hσM hθ hθM hz hzc
        obtain ⟨x0, x1⟩ := hξ01 ((D.fr e).loc z 0)
        have hnear : ξ ((D.fr e).loc z 0) ≠ 0 → z ∈ D.nearΦ (1 / M) := fun hne ↦ by
          have h1 : (D.fr e).loc z 0 < 1 / (8 * M) := by
            by_contra h
            exact hne (hξ0 _ (not_lt.1 h))
          refine ⟨_, hp, ?_⟩
          have h2 := (dist_loc (D := D) e z (D.fr e).p).2.2
          rw [(loc_p (D := D) e).1, (loc_p (D := D) e).2, sub_zero, sub_zero, abs_of_pos hx0,
            abs_of_pos hy] at h2
          have h3 : 1 / (8 * M) = 1 / M / 8 := by rw [div_div, mul_comm]
          have h4 : 0 < 1 / M := by positivity
          have h5 : θ / (4 * M) ≤ 1 / M / 4 := by
            rw [div_div, mul_comm M 4]
            gcongr
            linarith
          linarith [hzc.2.2.2]
        refine ⟨?_, fun q hq hq1 ↦ ?_, fun hx ↦ ?_, fun v hv _ ↦ ?_, fun _ hx ↦ ?_, fun _ ↦ ?_⟩
        · rw [hh]
          exact gm.mono kf kf (by gcongr) (by gcongr)
        · obtain ⟨t1, t2⟩ := cone_trace H hM hσM hθ hθM hz hzc hq
          have t3 : 11 * M ^ 4 * ‖z - q‖ ≤ K * ‖z - q‖ := by gcongr
          have t4 : M * ‖z - q‖ ≤ K * ‖z - q‖ := by gcongr
          exact ⟨conv_near' x0 x1 (t1.trans t3)
            fun hne ↦ (H.free_bdry z hz (hnear hne) q hq hq1).1.trans t4,
            conv_near x0 x1 (t2.trans t3)
              fun hne ↦ (H.free_bdry z hz (hnear hne) q hq hq1).2.trans t4⟩
        · have h1 : ξ ((D.fr e).loc z 0) = 0 := hξ0 _ (by
            have h2 := H.length e.1
            have h3 : 1 / (8 * M) = 1 / M / 8 := by rw [div_div, mul_comm]
            have h4 : 0 < 1 / M := by positivity
            linarith)
          exact ⟨by simp only [bl, h1, zero_mul, add_zero],
            by simp only [blV, h1, zero_smul, add_zero]⟩
        · rw [end_p H hv] at hp
          exact absurd hp (H.vertex_free v)
        · have h1 := hξ1 _ hx
          exact ⟨by simp only [bl, h1, one_mul, add_sub_cancel],
            by simp only [blV, h1, one_smul, add_sub_cancel]⟩
        · obtain ⟨t1, t2⟩ := cone_first H hM hσM hz hzc
          have t3 : 8 * M ^ 4 * (D.fr e).loc z 1 ^ 2 ≤ K * (D.fr e).loc z 1 ^ 2 := by gcongr
          exact ⟨conv_near' x0 x1 (t1.trans t3)
            fun hne ↦ (free_first H hM hσM hz hzc (hnear hne)).1.trans t3,
            conv_near x0 x1 (t2.trans t3)
              fun hne ↦ (free_first H hM hσM hz hzc (hnear hne)).2.trans t3⟩
      · -- a vertex
        obtain ⟨v, hv⟩ := (H.ends e).resolve_left hp
        have hE : D.VNear M μ C₀ c₀ e (EG v) (EV v) := by
          rcases hv with hv | hv <;> rw [hv]
          exacts [E1 v, E2 v]
        have hme : |D.me e 0| ≤ μ := by
          rcases hv with hv | hv <;> rw [hv]
          exacts [(H.kernel v).1, (H.kernel v).2]
        refine ⟨bl (fun z ↦ χ (tf θ ((D.fr e).loc z))) (D.oG e.1) (EG v),
          blV (fun z ↦ χ (tf θ ((D.fr e).loc z))) (D.oV e.1) (EV v), fun z hz hzc ↦ ?_⟩
        have gm := Hc ι ν D Λ μ r₁ m₀ σ₁ H (hμ.trans (min_le_left _ _)) s1 hσM e (EG v) (EV v) hE
            hme z hz hzc
        have hy := y_pos H e hz
        have hx0 := hzc.1
        have hh := cone_h H hM hσM hθ hθM hz hzc
        obtain ⟨x0, x1⟩ := hχ01 (tf θ ((D.fr e).loc z))
        have hθx : 0 < θ * (D.fr e).loc z 0 := by positivity
        have hzero : (D.fr e).loc z 1 < θ * (D.fr e).loc z 0 → χ (tf θ ((D.fr e).loc z)) = 0 :=
          fun h ↦ hχ0 _ ((div_lt_one hθx).2 h).le
        have hEt : χ (tf θ ((D.fr e).loc z)) ≠ 0 → ∀ q ∈ frontier D.Ω,
            |EG v z - D.Gb q| ≤ K * ‖z - q‖ ∧ ‖EV v z - D.Vb q‖ ≤ K * ‖z - q‖ :=
          fun hne q hq ↦ by
            have h1 : θ * (D.fr e).loc z 0 ≤ (D.fr e).loc z 1 := by
              by_contra h
              exact hne (hzero (not_le.1 h))
            have h2 := (dist_loc (D := D) e z (D.fr e).p).2.2
            rw [(loc_p (D := D) e).1, (loc_p (D := D) e).2, sub_zero, sub_zero, abs_of_pos hx0,
              abs_of_pos hy, end_p H hv] at h2
            have h3 : (D.fr e).loc z 0 ≤ (D.fr e).loc z 1 / θ := by
              rw [le_div_iff₀ hθ]
              linarith
            have h4 : ‖z - (D.fr (D.fst v)).p‖ ≤ 2 / θ * (D.fr e).loc z 1 := by
              have h5 : (D.fr e).loc z 1 ≤ (D.fr e).loc z 1 / θ := by
                rw [le_div_iff₀ hθ]
                nlinarith
              calc _ ≤ (D.fr e).loc z 1 / θ + (D.fr e).loc z 1 / θ := by linarith
                _ = _ := by ring
            refine Etr v z hz (h4.trans ?_) q hq (h4.trans ?_)
            · calc _ ≤ 2 / θ * (θ / (4 * M)) := by gcongr; exact (hzc.2.2.2.le.trans s3)
                _ = 1 / (2 * M) := by field_simp; norm_num
                _ ≤ 1 := by
                    rw [div_le_one (by positivity)]
                    linarith
            · gcongr
              exact cone_dist H hM hσM hθ hθM hz hzc q hq
        refine ⟨?_, fun q hq hq1 ↦ ?_, fun hx ↦ ?_, fun v' hv' hyx ↦ ?_, fun h _ ↦ absurd h hp,
          fun hyx ↦ ?_⟩
        · rw [hh]
          exact gm.mono kv kv (by gcongr) (by gcongr)
        · obtain ⟨t1, t2⟩ := cone_trace H hM hσM hθ hθM hz hzc hq
          have t3 : 11 * M ^ 4 * ‖z - q‖ ≤ K * ‖z - q‖ := by gcongr
          exact ⟨conv_near' x0 x1 (t1.trans t3) fun hne ↦ (hEt hne q hq).1,
            conv_near x0 x1 (t2.trans t3) fun hne ↦ (hEt hne q hq).2⟩
        · have h1 := hzero (by
            have h2 := H.length e.1
            have h3 : θ / (4 * M) = θ * (1 / M / 4) := by field_simp
            have h4 : 0 < 1 / M := by positivity
            have h5 : θ * (1 / M / 4) < θ * (D.fr e).loc z 0 := by
              gcongr
              linarith
            linarith [hzc.2.2.2])
          exact ⟨by simp only [bl, h1, zero_mul, add_zero],
            by simp only [blV, h1, zero_smul, add_zero]⟩
        · have h0 : v = v' := H.vertex_inj v v' (by rw [← end_p H hv, end_p H hv'])
          rw [← h0]
          have h1 : χ (tf θ ((D.fr e).loc z)) = 1 := hχ1 _ (by
            rw [tf, le_div_iff₀ hθx]
            linarith)
          exact ⟨by simp only [bl, h1, one_mul, add_sub_cancel],
            by simp only [blV, h1, one_smul, add_sub_cancel]⟩
        · have h1 := hzero hyx
          obtain ⟨t1, t2⟩ := cone_first H hM hσM hz hzc
          have t3 : 8 * M ^ 4 * (D.fr e).loc z 1 ^ 2 ≤ K * (D.fr e).loc z 1 ^ 2 := by gcongr
          simp only [bl, blV, h1, zero_mul, zero_smul, add_zero]
          exact ⟨t1.trans t3, t2.trans t3⟩
  choose AG AV hA using key
  refine ⟨EG, EV, AG, AV, fun v z hz hzm ↦ ⟨(E3 v z hz hzm).mono km km ?_ ?_, fun q hq ↦
    Etr v z hz (hzm.1.le.trans hσ1) q hq ?_⟩, hA⟩
  · have : 0 ≤ D.h z := infDist_nonneg
    gcongr
  · have : 0 ≤ D.h z := infDist_nonneg
    gcongr
  · have h1 := mid_dist H hM hσM hθ (by linarith) hz hzm q hq
    rw [div_mul_eq_mul_div, le_div_iff₀ hθ]
    have := norm_nonneg (z - q)
    linarith

end PolyData

end Confinement
