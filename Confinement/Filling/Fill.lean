/-
Copyright (c) 2026 Sergio Conti, Francesco Maggi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sergio Conti, Francesco Maggi
-/
import Confinement.Filling.Pieces
import Confinement.Filling.Cover

/-!
# The filling lemma

[CM], Lemma 5.1. The pairs close to the pieces, at the vertices, and the pair given close to the
free part agree where two of them are defined. They define a pair in a neighborhood of the boundary,
and `exists_fill` continues it to the interior.
-/

open Set Metric Filter Topology
open scoped NNReal

namespace Confinement

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)

namespace PolyData

lemma bd_le {ι ν : Type} {D : PolyData ι ν} {M Λ μ r₁ m₀ : ℝ} (H : D.Admissible M Λ μ r₁ m₀)
    {z q : ℝ²} (hq : q ∈ frontier D.Ω) : bd D.Ω z ≤ ‖z - q‖ := by
  rw [← dist_eq_norm]
  refine infDist_le_dist_of_mem ?_
  rw [H.isOpen.frontier_eq] at hq
  exact hq.2

open Classical in
/-- **The pair in a neighborhood of the boundary.** -/
theorem exists_boundary_pair {M : ℝ} (hM : 1 ≤ M) : ∃ μ₀ σ σc c C K : ℝ, 0 < μ₀ ∧ 0 < σ ∧ 0 < σc ∧
    0 < c ∧ 0 < C ∧ M ≤ K ∧
    ∀ (ι ν : Type) (D : PolyData ι ν) (Λ μ r₁ m₀ : ℝ), D.Admissible M Λ μ r₁ m₀ → μ ≤ μ₀ →
      ∃ (G : ℝ² → ℝ) (V : ℝ² → ℝ²),
        (∀ z ∈ D.Ω, bd D.Ω z < 2 * σ → Germ c C K K (D.h z) G V z ∧
          ∀ q ∈ frontier D.Ω, ‖z - q‖ < 1 / M →
            |G z - D.Gb q| ≤ K * ‖z - q‖ ∧ ‖V z - D.Vb q‖ ≤ K * ‖z - q‖) ∧
        (∀ z ∈ D.Ω, z ∈ D.nearΦ σc → G z = D.GF z ∧ V z = D.VF z) ∧
        ∀ i, ∀ z ∈ D.Ω, (D.F i).loc z 1 < σc * (D.F i).loc z 0 →
          (D.F i).loc z 1 < σc * (D.ℓ i - (D.F i).loc z 0) → (D.F i).loc z 1 < σc →
          |G z - D.gw i z| ≤ K * (D.F i).loc z 1 ^ 2 ∧
            ‖V z - D.Vw i z‖ ≤ K * (D.F i).loc z 1 ^ 2 := by
  have hM0 : 0 < M := by linarith
  obtain ⟨θ, μ₀, σ₁, c, C, K, hθ, hθM, hμ₀, hσ₁, hσM', hc, hC, hK, HP⟩ := exists_pieces hM
  have hσM : σ₁ * (8 * M ^ 2) ≤ 1 := by
    have : 0 ≤ σ₁ * M ^ 2 := by positivity
    linarith
  have hθ24 : θ ≤ 1 / 24 := by nlinarith
  have hMi : 0 < 1 / M := by positivity
  set σc := min (1 / (32 * M ^ 2)) (min θ σ₁) with hσc
  have hσc0 : 0 < σc := by positivity
  have t1 : σc ≤ 1 / (32 * M ^ 2) := min_le_left _ _
  have t2 : σc ≤ θ := (min_le_right _ _).trans (min_le_left _ _)
  have t3 : σc ≤ σ₁ := (min_le_right _ _).trans (min_le_right _ _)
  have t4 : σ₁ ≤ 1 / (32 * M ^ 2) := by rwa [le_div_iff₀ (by positivity)]
  have hsum : M * (σc + σ₁) ≤ 1 / (16 * M) := by
    calc _ ≤ M * (1 / (32 * M ^ 2) + 1 / (32 * M ^ 2)) := by gcongr
      _ = _ := by field_simp; norm_num
  have h16 : 1 / (16 * M) < 1 / (4 * M) := one_div_lt_one_div_of_lt (by positivity) (by linarith)
  have hM2 : 1 / M ^ 2 ≤ 1 / M := one_div_le_one_div_of_le hM0 (by nlinarith)
  have h32 : 1 / (32 * M ^ 2) = 1 / M ^ 2 / 32 := by rw [div_div, mul_comm]
  have hMi2 : 0 < 1 / M ^ 2 := by positivity
  refine ⟨μ₀, θ * min σ₁ σc / 2, σc, min c (1 / M), max C M, K, hμ₀, by positivity, hσc0,
    by positivity, by positivity, hK, fun ι ν D Λ μ r₁ m₀ H hμ ↦ ?_⟩
  obtain ⟨EG, EV, AG, AV, HE, HA⟩ := HP ι ν D Λ μ r₁ m₀ H hμ
  -- the definition
  set P : ℝ² → ℝ × ℝ² := fun z ↦ if h : ∃ e, z ∈ D.cone θ σ₁ e then (AG h.choose z, AV h.choose z)
    else if h : ∃ v, z ∈ D.mid θ σ₁ v then (EG h.choose z, EV h.choose z) else (D.GF z, D.VF z)
    with hP
  have far : ∀ e e', e ≠ e' → ∀ z ∈ D.Ω, z ∈ D.cone θ σ₁ e → z ∈ D.cone θ σ₁ e' →
      AG e z = D.oG e.1 z ∧ AV e z = D.oV e.1 z := fun e e' hne z hz h1 h2 ↦ by
    refine (HA e z hz h1).far ?_
    have h3 := cone_cone H hM hσM hθ hθM hz h1 h2
    have h4 : e.2 ≠ e'.2 := fun h ↦ hne (Prod.ext h3 h)
    have h5 := fr_other (D := D) e.1 h4 z
    have h6 := h2.2.1
    have h7 : (e.1, e'.2) = e' := by rw [h3]
    rw [h7] at h5
    change (D.fr e).loc z 0 = _ at h5
    rw [← h3] at h6
    linarith
  have hcone : ∀ e, ∀ z ∈ D.Ω, z ∈ D.cone θ σ₁ e → P z = (AG e z, AV e z) := fun e z hz h1 ↦ by
    have h : ∃ e, z ∈ D.cone θ σ₁ e := ⟨e, h1⟩
    simp only [hP, dite_eq_left h]
    by_cases hne : h.choose = e
    · rw [hne]
    · obtain ⟨a1, a2⟩ := far _ _ hne z hz h.choose_spec h1
      obtain ⟨b1, b2⟩ := far _ _ (Ne.symm hne) z hz h1 h.choose_spec
      rw [a1, a2, b1, b2, cone_cone H hM hσM hθ hθM hz h.choose_spec h1]
  have hmid : ∀ v, ∀ z ∈ D.Ω, z ∈ D.mid θ σ₁ v → P z = (EG v z, EV v z) := fun v z hz h1 ↦ by
    by_cases h : ∃ e, z ∈ D.cone θ σ₁ e
    · obtain ⟨e, he⟩ := h
      rw [hcone e z hz he]
      have h2 := cone_vertex H hM hσ₁ hσM hθ hθM hz he h1.1
      obtain ⟨a1, a2⟩ := (HA e z hz he).vertex v h2 (by
        rcases h2 with h2 | h2 <;> rw [h2]
        exacts [h1.2.1, h1.2.2])
      rw [a1, a2]
    · have h' : ∃ v, z ∈ D.mid θ σ₁ v := ⟨v, h1⟩
      simp only [hP, dite_eq_right h, dite_eq_left h']
      have h2 : h'.choose = v := by
        refine vertex_vertex H hM ?_
        have h3 := h'.choose_spec.1
        have h4 := h1.1
        rw [show (D.fr (D.fst h'.choose)).p - (D.fr (D.fst v)).p = (z - (D.fr (D.fst v)).p) -
          (z - (D.fr (D.fst h'.choose)).p) by abel]
        exact (norm_sub_le _ _).trans_lt (by linarith)
      rw [h2]
  have hfree : ∀ z ∈ D.Ω, z ∈ D.nearΦ σc → P z = (D.GF z, D.VF z) := fun z hz h1 ↦ by
    by_cases h : ∃ e, z ∈ D.cone θ σ₁ e
    · obtain ⟨e, he⟩ := h
      rw [hcone e z hz he]
      obtain ⟨h2, h3⟩ := cone_free H hM hσM hθ hθM hz he h1 (hsum.trans_lt h16)
      obtain ⟨a1, a2⟩ := (HA e z hz he).free h2 (h3.trans hsum)
      rw [a1, a2]
    · by_cases h' : ∃ v, z ∈ D.mid θ σ₁ v
      · exfalso
        obtain ⟨v, hv⟩ := h'
        obtain ⟨q, hq, hqz⟩ := h1
        have h2 := free_vertex H hM v hq
        have h3 := hv.1
        rw [show (D.fr (D.fst v)).p - q = (z - q) - (z - (D.fr (D.fst v)).p) by abel] at h2
        have h4 := h2.trans (norm_sub_le _ _)
        linarith
      · simp only [hP, dite_eq_right h, dite_eq_right h']
  have hΦ : ∀ z, z ∈ D.nearΦ σc → z ∈ D.nearΦ (1 / M) := fun z ⟨q, hq, hz⟩ ↦
    ⟨q, hq, by linarith⟩
  have hcne : (D.Ωᶜ).Nonempty := by
    obtain ⟨i⟩ := H.nonempty
    have := side_frontier H (p_mem H hM (i, false))
    rw [H.isOpen.frontier_eq] at this
    exact ⟨_, this.2⟩
  -- transport of the estimates
  have trans : ∀ (U : Set ℝ²) (G' : ℝ² → ℝ) (V' : ℝ² → ℝ²), IsOpen U →
      (∀ z ∈ D.Ω, z ∈ U → P z = (G' z, V' z)) → ∀ z ∈ D.Ω, z ∈ U →
      ∀ c' C', c' ≥ min c (1 / M) → C' ≤ max C M → Germ c' C' K K (D.h z) G' V' z →
        Germ (min c (1 / M)) (max C M) K K (D.h z) (fun z ↦ (P z).1) (fun z ↦ (P z).2) z :=
    fun U G' V' hU hG z hz hzU c' C' hc' hC' hg ↦ by
      have hev : ∀ᶠ w in 𝓝 z, P w = (G' w, V' w) := by
        filter_upwards [H.isOpen.mem_nhds hz, hU.mem_nhds hzU] with w h1 h2 using hG w h1 h2
      refine (hg.congr (hev.mono fun w hw ↦ by rw [hw]) (hev.mono fun w hw ↦ by rw [hw])).mono
        le_rfl le_rfl ?_ ?_
      · exact mul_le_mul_of_nonneg_right hc' (sq_nonneg _)
      · exact mul_le_mul_of_nonneg_right hC' (sq_nonneg _)
  refine ⟨fun z ↦ (P z).1, fun z ↦ (P z).2, fun z hz hzσ ↦ ?_, fun z hz h1 ↦ ?_,
    fun i z hz h1 h2 h3 ↦ ?_⟩
  · rcases cover H hM hcne hθ (by linarith) hσM le_rfl hz hzσ with ⟨e, he⟩ | ⟨v, hv⟩ | hf
    · have A := HA e z hz he
      refine ⟨trans _ _ _ (isOpen_cone e) (hcone e) z hz he c C (min_le_left _ _) (le_max_left _ _)
        A.germ, fun q hq hq1 ↦ ?_⟩
      simp only [hcone e z hz he]
      exact A.trace q hq hq1
    · obtain ⟨E1, E2⟩ := HE v z hz hv
      refine ⟨trans _ _ _ (isOpen_mid v) (hmid v) z hz hv c C (min_le_left _ _) (le_max_left _ _)
        E1, fun q hq _ ↦ ?_⟩
      simp only [hmid v z hz hv]
      exact E2 q hq
    · refine ⟨trans _ _ _ (isOpen_nearΦ σc) hfree z hz hf (1 / M) M (min_le_right _ _)
        (le_max_right _ _) ((H.free z hz (hΦ z hf)).mono hK hK le_rfl le_rfl), fun q hq hq1 ↦ ?_⟩
      simp only [hfree z hz hf]
      obtain ⟨a1, a2⟩ := H.free_bdry z hz (hΦ z hf) q hq hq1
      exact ⟨a1.trans (by gcongr), a2.trans (by gcongr)⟩
  · simp only [hfree z hz h1]
    exact ⟨trivial, trivial⟩
  · have hy := H.inside i z hz
    have x1 : 0 < (D.F i).loc z 0 := pos_of_mul_pos_right (hy.trans h1) hσc0.le
    have x2 : 0 < D.ℓ i - (D.F i).loc z 0 := pos_of_mul_pos_right (hy.trans h2) hσc0.le
    obtain ⟨b, hb0, hb1, hb2⟩ : ∃ b, 0 < (D.fr (i, b)).loc z 0 ∧
        (D.fr (i, b)).loc z 0 ≤ D.ℓ i / 2 ∧
        (D.F i).loc z 1 < σc * (D.fr (i, b)).loc z 0 := by
      rcases le_total ((D.F i).loc z 0) (D.ℓ i / 2) with h | h
      · exact ⟨false, x1, h, h1⟩
      · refine ⟨true, ?_, ?_, ?_⟩ <;> rw [(fr_loc (D := D) (i, true) z).2] <;>
          simp only [Bool.cond_true]
        exacts [x2, by linarith, h2]
    rw [← (fr_loc (D := D) (i, b) z).1] at hb2 h3 hy ⊢
    have h5 : σc * (D.fr (i, b)).loc z 0 ≤ θ * (D.fr (i, b)).loc z 0 := by gcongr
    have hc' : z ∈ D.cone θ σ₁ (i, b) := by
      refine ⟨hb0, ?_, ?_, by linarith⟩
      · change _ < 2 / 3 * D.ℓ i
        linarith
      · have : 0 < θ * (D.fr (i, b)).loc z 0 := by positivity
        linarith
    simp only [hcone _ z hz hc']
    exact (HA _ z hz hc').first (hb2.trans_le h5)

/-- **[CM], Lemma 5.1 (Filling).** The assumptions (H1)-(H4) are those of `PolyData.Admissible`. The
numbers `μ₀` and `r₁` depend only on `M`, and all other constants only on `M`, `m₀` and the bound
`Λ` for the diameter. The pair takes the boundary values, it is the given one close to the free
part, it continues the exact pairs to first order, and its defect is comparable to `h² Id`, with `h`
the distance to the exact sides. The bound for the second derivatives of `G` is stated in the form
of a Lipschitz estimate. -/
theorem filling {M : ℝ} (hM : 1 ≤ M) : ∃ μ₀ r₁ : ℝ, 0 < μ₀ ∧ 0 < r₁ ∧
    ∀ Λ m₀, 0 < Λ → 0 < m₀ → ∃ (s c C A : ℝ) (L : ℝ≥0), 0 < s ∧ 0 < c ∧
    ∀ (ι ν : Type) (D : PolyData ι ν) (μ : ℝ), μ ≤ μ₀ → D.Admissible M Λ μ r₁ m₀ →
      ∃ (G : ℝ² → ℝ) (V : ℝ² → ℝ²), LipschitzWith L G ∧ LipschitzWith L V ∧
        (∀ p ∈ frontier D.Ω, G p = D.Gb p ∧ V p = D.Vb p) ∧
        (∀ z ∈ D.Ω, z ∈ D.nearΦ s → G z = D.GF z ∧ V z = D.VF z) ∧
        (∀ i, ∀ z ∈ D.Ω, (D.F i).loc z 1 < s * (D.F i).loc z 0 →
          (D.F i).loc z 1 < s * (D.ℓ i - (D.F i).loc z 0) → (D.F i).loc z 1 < s →
          |G z - D.gw i z| ≤ A * (D.F i).loc z 1 ^ 2 ∧
            ‖V z - D.Vw i z‖ ≤ A * (D.F i).loc z 1 ^ 2) ∧
        (∀ z ∈ D.Ω, DifferentiableAt ℝ G z) ∧
        (∀ q ∈ D.Ω, ∀ q' ∈ D.Ω, ‖fderiv ℝ G q - fderiv ℝ G q'‖ ≤ A * ‖q - q'‖) ∧
        ∀ᵐ z, z ∈ D.Ω → ∀ d : ℝ², c * D.h z ^ 2 * ‖d‖ ^ 2 ≤ qs G (comps V) z d ∧
          qs G (comps V) z d ≤ C * D.h z ^ 2 * ‖d‖ ^ 2 := by
  have hM0 : 0 < M := by linarith
  obtain ⟨μ₀, σ, σc, c, C, K, hμ₀, hσ, hσc, hc, hC, hK, HB⟩ := exists_boundary_pair hM
  have hK0 : 0 < K := by linarith
  refine ⟨μ₀, σ / 8, hμ₀, by positivity, fun Λ m₀ hΛ hm₀ ↦ ?_⟩
  obtain ⟨s, L, A, c', C', hs, -, hc', HF⟩ :=
    exists_fill hc hΛ hm₀ hσ hK0.le hC.le hK0
  refine ⟨min s σc, c', C', max A K, L, by positivity, hc', fun ι ν D μ hμ H ↦ ?_⟩
  obtain ⟨G, V, B1, B2, B3⟩ := HB ι ν D Λ μ _ m₀ H hμ
  have hfr : ∀ p ∈ frontier D.Ω, p ∉ D.Ω := fun p hp ↦ by
    rw [H.isOpen.frontier_eq] at hp
    exact hp.2
  have hpt : ∃ p ∈ D.ex, p ∈ frontier D.Ω := by
    obtain ⟨i⟩ := H.nonempty
    exact ⟨_, mem_iUnion.2 ⟨i, p_mem H hM (i, false)⟩, side_frontier H (p_mem H hM (i, false))⟩
  -- the traces
  have htr : ∀ p ∈ frontier D.Ω, Tendsto G (𝓝[D.Ω] p) (𝓝 (D.Gb p)) ∧
      Tendsto V (𝓝[D.Ω] p) (𝓝 (D.Vb p)) := fun p hp ↦ by
    have hn : Tendsto (fun z ↦ K * ‖z - p‖) (𝓝[D.Ω] p) (𝓝 0) := by
      have h1 : Continuous fun z : ℝ² ↦ K * ‖z - p‖ := by fun_prop
      have h2 := (h1.tendsto p).mono_left (nhdsWithin_le_nhds (s := D.Ω))
      simpa using h2
    have hev : ∀ᶠ z in 𝓝[D.Ω] p, |G z - D.Gb p| ≤ K * ‖z - p‖ ∧ ‖V z - D.Vb p‖ ≤ K * ‖z - p‖ := by
      have h1 : 0 < min (2 * σ) (1 / M) := by positivity
      filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (ball_mem_nhds p h1)] with z hz hzb
      rw [mem_ball, dist_eq_norm] at hzb
      exact (B1 z hz ((bd_le H hp).trans_lt (hzb.trans_le (min_le_left _ _)))).2 p hp
        (hzb.trans_le (min_le_right _ _))
    constructor
    · rw [tendsto_iff_norm_sub_tendsto_zero]
      exact squeeze_zero' (.of_forall fun _ ↦ norm_nonneg _) (hev.mono fun z hz ↦ hz.1) hn
    · rw [tendsto_iff_norm_sub_tendsto_zero]
      exact squeeze_zero' (.of_forall fun _ ↦ norm_nonneg _) (hev.mono fun z hz ↦ hz.2) hn
  obtain ⟨G', V', L1, L2, bv, hin, hd, hg, hS⟩ := HF G D.Gb V D.Vb D.h D.Ω H.isOpen H.conv H.diam
    (fun z hz ↦ ⟨(le_infDist (ex_nonempty H hM)).2 fun q hq ↦ by
        rw [dist_eq_norm]
        exact bd_le H (by rw [H.bdry]; exact .inl hq), by
        obtain ⟨p, hp, hpf⟩ := hpt
        refine (infDist_le_dist_of_mem hp).trans ?_
        rw [dist_eq_norm]
        exact H.diam z (subset_closure hz) p (frontier_subset_closure hpf)⟩)
    (fun z hz hzσ ↦ (B1 z hz hzσ).1) htr
    (fun p hp p' hp' ↦ by
      obtain ⟨a1, a2⟩ := H.bd_lip p hp p' hp'
      exact ⟨a1.trans (by gcongr), a2.trans (by gcongr)⟩) H.chord
  refine ⟨G', V', L1, L2, bv, fun z hz ⟨q, hq, hzq⟩ ↦ ?_, fun i z hz h1 h2 h3 ↦ ?_, hd,
    fun q hq q' hq' ↦ ?_, hS⟩
  · have hqf : q ∈ frontier D.Ω := by rw [H.bdry]; exact .inr hq
    obtain ⟨a1, a2⟩ := hin z hz ((bd_le H hqf).trans (hzq.le.trans (min_le_left _ _)))
    rw [a1, a2]
    exact B2 z hz ⟨q, hq, hzq.trans_le (min_le_right _ _)⟩
  · have hy := H.inside i z hz
    have hs0 : 0 < min s σc := by positivity
    have x1 : 0 < (D.F i).loc z 0 := pos_of_mul_pos_right (hy.trans h1) hs0.le
    have x2 : 0 < D.ℓ i - (D.F i).loc z 0 := pos_of_mul_pos_right (hy.trans h2) hs0.le
    have hbd : bd D.Ω z ≤ (D.F i).loc z 1 := by
      have hf : D.foot (i, false) z ∈ D.side i := by
        obtain ⟨f0, f1⟩ := foot_loc (D := D) (i, false) z
        exact (mem_side (e := (i, false))).2 ⟨f1, by rw [f0]; exact x1.le,
          by rw [f0]; exact (sub_pos.1 x2).le⟩
      refine (bd_le H (side_frontier H hf)).trans ?_
      have h5 := (dist_loc (D := D) (i, false) z (D.foot (i, false) z)).2.2
      obtain ⟨f0, f1⟩ := foot_loc (D := D) (i, false) z
      rw [f0, f1, sub_self, abs_zero, zero_add, sub_zero] at h5
      exact h5.trans (abs_of_pos hy).le
    obtain ⟨a1, a2⟩ := hin z hz (hbd.trans (h3.le.trans (min_le_left _ _)))
    have hsc : min s σc ≤ σc := min_le_right _ _
    obtain ⟨b1, b2⟩ := B3 i z hz (h1.trans_le (by gcongr)) (h2.trans_le (by gcongr))
      (h3.trans_le hsc)
    have hAK : K ≤ max A K := le_max_right _ _
    rw [a1, a2]
    exact ⟨b1.trans (by gcongr), b2.trans (by gcongr)⟩
  · exact (hg q q' (H.conv.segment_subset hq hq')).trans (by gcongr; exact le_max_left _ _)

end PolyData

end Confinement
