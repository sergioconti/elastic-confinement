/-
Copyright (c) 2026 Sergio Conti, Francesco Maggi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sergio Conti, Francesco Maggi
-/
import Confinement.Filling.Charts

/-!
# The filling lemma: the pair close to the pieces

[CM], proof of Lemma 5.1. Close to one half of a piece the pair along the piece is joined with the
pair of the vertex, or with the pair given close to the free part.
-/

open Set Metric Filter Topology
open scoped NNReal

namespace Confinement

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)

lemma blV_pull (F : Frame) (η : ℝ² → ℝ) (V W : ℝ² → ℝ²) (z : ℝ²) :
    blV (fun z ↦ η (F.loc z)) (F.pull V) (F.pull W) z = F.pull (blV η V W) z := by
  simp only [blV, Frame.pull, map_add, map_smul, map_sub]

section

variable {M ℓ : ℝ} {g : ℝ² → ℝ} {V : ℝ² → ℝ²} {κ m : ℝ → ℝ} {q : ℝ²}

lemma convex_sideN (M ℓ : ℝ) : Convex ℝ (sideN M ℓ) := by
  have h0 : IsLinearMap ℝ fun q : ℝ² ↦ q 0 := ⟨fun _ _ ↦ rfl, fun _ _ ↦ rfl⟩
  have h1 : IsLinearMap ℝ fun q : ℝ² ↦ q 1 := ⟨fun _ _ ↦ rfl, fun _ _ ↦ rfl⟩
  have e : sideN M ℓ = ({q | -(1 / M) < q 0} ∩ {q | q 0 < ℓ + 1 / M}) ∩
      ({q | -(1 / M) < q 1} ∩ {q | q 1 < 1 / M}) := by
    ext q
    simp only [sideN, mem_ofPred_eq, mem_inter_iff, abs_lt]
  rw [e]
  exact ((convex_halfSpace_gt h0 _).inter (convex_halfSpace_lt h0 _)).inter
    ((convex_halfSpace_gt h1 _).inter (convex_halfSpace_lt h1 _))

/-- The pair along a side continues the exact pair to first order. -/
lemma Side.ord_first (S : Side M ℓ g V κ m) (hM : 1 ≤ M) (hq : q ∈ sideN M ℓ) (h0 : 0 < q 1) :
    |ordG g κ q - g q| ≤ M * q 1 ^ 2 ∧ ‖fderiv ℝ (ordG g κ) q - fderiv ℝ g q‖ ≤ 3 * M * q 1 ∧
      ‖ordV g V κ m q - V q‖ ≤ 8 * M ^ 4 * q 1 ^ 2 := by
  obtain ⟨jL, vL⟩ := S.jet_L hM hq h0
  have hy1 : q 1 ≤ 1 := by
    have h1 := hq.2.le
    rw [abs_of_pos h0] at h1
    exact h1.trans ((div_le_one (by linarith)).2 hM)
  refine ⟨by rw [ordG, add_sub_cancel_left]; exact vL, ?_, ?_⟩
  · have e1 : fderiv ℝ (ordG g κ) q = fderiv ℝ g q + fderiv ℝ (ordL κ) q :=
      ((S.jet_g hM hq).diff.hasFDerivAt.add jL.diff.hasFDerivAt).fderiv
    rw [e1, add_sub_cancel_left]
    exact jL.d1
  · have hk : ∀ k, |(ordV g V κ m q - V q) k| ≤ 4 * M ^ 4 * q 1 ^ 2 := fun k ↦ by
      have e1 : (ordV g V κ m q - V q) k = 2 * ordL κ q * fderiv ℝ g q (e k) + ordW κ m k q := by
        rw [PiLp.sub_apply]
        simp only [ordV]
        ring
      have h1 := S.abs_W_le hM hq h0 k
      have h2 : |fderiv ℝ g q (e k)| ≤ M := by
        simpa [e] using (fderiv ℝ g q).le_of_opNorm_le (S.grad_g q hq) (e k)
      have h3 : |2 * ordL κ q * fderiv ℝ g q (e k)| ≤ 2 * (M * q 1 ^ 2) * M := by
        rw [abs_mul, abs_mul, abs_two]
        gcongr
      have h4 : 2 * M ^ 4 * q 1 ^ 3 ≤ 2 * M ^ 4 * q 1 ^ 2 := by
        gcongr ?_ * ?_
        exact pow_le_pow_of_le_one h0.le hy1 (by norm_num)
      have h5 : M ^ 2 * q 1 ^ 2 ≤ M ^ 4 * q 1 ^ 2 :=
        mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hM (by norm_num)) (sq_nonneg _)
      rw [e1]
      refine (abs_add_le _ _).trans ?_
      linarith
    exact (vec_norm_le _).trans ((add_le_add (hk 0) (hk 1)).trans (le_of_eq (by ring)))

/-- The boundary values of the pair along a side. -/
lemma Side.ord_trace (S : Side M ℓ g V κ m) (hM : 1 ≤ M) (hq : q ∈ sideN M ℓ) (h0 : 0 < q 1) :
    |ordG g κ q - g !₂[q 0, 0]| ≤ 9 * M ^ 4 * q 1 ∧
      ‖ordV g V κ m q - V !₂[q 0, 0]‖ ≤ 9 * M ^ 4 * q 1 := by
  obtain ⟨h1, -, h3⟩ := S.ord_first hM hq h0
  have hy1 : q 1 ≤ 1 := by
    have h1 := hq.2.le
    rw [abs_of_pos h0] at h1
    exact h1.trans ((div_le_one (by linarith)).2 hM)
  have ha := axis_mem hM hq
  have hn := norm_sub_axis q
  rw [abs_of_pos h0] at hn
  have l1 := (convex_sideN M ℓ).norm_image_sub_le_of_norm_fderiv_le (𝕜 := ℝ)
    (fun w hw ↦ (S.smooth_g w hw).differentiableAt (by simp)) S.grad_g ha hq
  have l2 := (convex_sideN M ℓ).norm_image_sub_le_of_norm_fderiv_le (𝕜 := ℝ)
    (fun w hw ↦ (S.smooth_V w hw).differentiableAt (by simp)) S.grad_V ha hq
  rw [hn] at l1 l2
  have hy2 : q 1 ^ 2 ≤ q 1 := by nlinarith
  have hM4 : M ≤ M ^ 4 := le_self_pow₀ hM (by norm_num)
  have k1 : M * q 1 ≤ M ^ 4 * q 1 := by gcongr
  have k2 : M * q 1 ^ 2 ≤ M ^ 4 * q 1 := by gcongr
  have k3 : M ^ 4 * q 1 ^ 2 ≤ M ^ 4 * q 1 := by gcongr
  have k4 : 0 ≤ M ^ 4 * q 1 := by positivity
  constructor
  · rw [show ordG g κ q - g !₂[q 0, 0] = (ordG g κ q - g q) + (g q - g !₂[q 0, 0]) by ring]
    exact (abs_add_le _ _).trans ((add_le_add h1 l1).trans (by linarith))
  · rw [show ordV g V κ m q - V !₂[q 0, 0] = (ordV g V κ m q - V q) + (V q - V !₂[q 0, 0]) by abel]
    exact (norm_add_le _ _).trans ((add_le_add h3 l2).trans (by linarith))

end

namespace PolyData

variable {ι ν : Type} {D : PolyData ι ν} {M Λ μ r₁ m₀ θ σ₁ : ℝ}

lemma cone_sideN (H : D.Admissible M Λ μ r₁ m₀) (hM : 1 ≤ M) (hσM : σ₁ * (8 * M ^ 2) ≤ 1)
    {e : ι × Bool} {z : ℝ²} (hz : z ∈ D.Ω) (hc : z ∈ D.cone θ σ₁ e) :
    (D.fr e).loc z ∈ sideN M (D.ℓ e.1) ∧ (D.fr e).loc z 1 < 1 / M := by
  obtain ⟨c1, c2, -, c4⟩ := hc
  have hy := y_pos H e hz
  have hℓ := len_pos H hM e.1
  have h0 : 0 < 1 / M := by positivity
  have h1 : σ₁ ≤ 1 / M := by
    rw [le_div_iff₀ (by positivity)]
    have : 0 < σ₁ := hy.trans c4
    nlinarith
  exact ⟨⟨⟨by linarith, by linarith⟩, by rw [abs_of_pos hy]; linarith⟩, by linarith⟩

/-- Transport of an estimate from the frame of an end. -/
lemma germ_world {e : ι × Bool} {g : ℝ² → ℝ} {V : ℝ² → ℝ²} (P : D.EndPair M e g V) {z : ℝ²}
    (hN : (D.fr e).loc z ∈ sideN M (D.ℓ e.1)) {c C K A s : ℝ} (η : ℝ² → ℝ) {G₁ EG : ℝ² → ℝ}
    {V₁ EV : ℝ² → ℝ²} (hG : ∀ z, EG z = G₁ ((D.fr e).loc z)) (hV : ∀ z, EV z = (D.fr e).pull V₁ z)
    (h : Germ c C K A s (bl η (ordG g (D.κe e)) G₁) (blV η (ordV g V (D.κe e) (D.me e)) V₁)
      ((D.fr e).loc z)) :
    Germ c C K A s (bl (fun z ↦ η ((D.fr e).loc z)) (D.oG e.1) EG)
      (blV (fun z ↦ η ((D.fr e).loc z)) (D.oV e.1) EV) z := by
  refine h.loc.congr (.of_forall fun w ↦ ?_) ?_
  · simp only [bl, hG, P.oG]
  · have hev : ∀ᶠ w in 𝓝 z, (D.fr e).loc w ∈ sideN M (D.ℓ e.1) :=
      (D.fr e).continuous_loc.continuousAt.eventually ((isOpen_sideN _ _).mem_nhds hN)
    filter_upwards [hev] with w hw
    rw [← blV_pull]
    simp only [blV, hV, P.oV w hw]

/-- The pair close to a piece which ends at a vertex. -/
theorem exists_cone_vertex (hM : 1 ≤ M) {C₀ c₀ : ℝ} (hC₀ : 1 ≤ C₀) (hc₀ : 0 < c₀) :
    ∃ χ : ℝ → ℝ, (∀ t, 0 ≤ χ t ∧ χ t ≤ 1) ∧ (∀ t ≤ 1, χ t = 0) ∧ (∀ t, 2 ≤ t → χ t = 1) ∧
    ∃ θ₁ : ℝ, 0 < θ₁ ∧ ∀ θ, 0 < θ → θ ≤ θ₁ → θ * (24 * M) ≤ 1 →
      ∃ μ₁ σ₂ c C K : ℝ, 0 < μ₁ ∧ 0 < σ₂ ∧ 0 < c ∧ 0 < C ∧ 0 < K ∧
      ∀ (ι ν : Type) (D : PolyData ι ν) (Λ μ r₁ m₀ σ₁ : ℝ), D.Admissible M Λ μ r₁ m₀ → μ ≤ μ₁ →
        σ₁ ≤ σ₂ → σ₁ * (8 * M ^ 2) ≤ 1 → ∀ (e : ι × Bool) (EG : ℝ² → ℝ) (EV : ℝ² → ℝ²),
        D.VNear M μ C₀ c₀ e EG EV → |D.me e 0| ≤ μ → ∀ z ∈ D.Ω, z ∈ D.cone θ σ₁ e →
        Germ c C K K ((D.fr e).loc z 1)
          (bl (fun z ↦ χ (tf θ ((D.fr e).loc z))) (D.oG e.1) EG)
          (blV (fun z ↦ χ (tf θ ((D.fr e).loc z))) (D.oV e.1) EV) z := by
  obtain ⟨χ, hχ01, hχ0, hχ1, θ₁, hθ₁, Hv⟩ := exists_vertex hM hC₀ hc₀
  obtain ⟨σo, Ko, hσo, hσo1, hKo, Ho⟩ := exists_ord_germ hM
  refine ⟨χ, hχ01, hχ0, hχ1, θ₁, hθ₁, fun θ hθ hθ1 hθM ↦ ?_⟩
  obtain ⟨μ₁, ρ, c, C, K, hμ₁, hρ, hc, hC, hK, Hv⟩ := Hv θ hθ hθ1
  have hM0 : 0 < M := by linarith
  have hρ1 : 0 < min ρ (1 / 2) := by positivity
  refine ⟨μ₁, min σo (θ * min ρ (1 / 2)), min c (1 / (2 * M ^ 2)), max C (2 * M ^ 2), max K Ko, hμ₁,
    by positivity, by positivity, by positivity, by positivity,
    fun ι ν D Λ μ r₁ m₀ σ₁ H hμ hσ₁ hσM e EG EV hE hm z hz hc' ↦ ?_⟩
  obtain ⟨g, V, P⟩ := exists_endPair H hM e
  obtain ⟨a, G, W, ha, hN, hEE⟩ := hE g V P
  obtain ⟨hsN, -⟩ := cone_sideN H hM hσM hz hc'
  have hy := y_pos H e hz
  obtain ⟨c1, c2, c3, c4⟩ := hc'
  have b1 : σ₁ ≤ σo := hσ₁.trans (min_le_left _ _)
  have b2 : σ₁ ≤ θ * min ρ (1 / 2) := hσ₁.trans (min_le_right _ _)
  refine germ_world P hsN (fun q ↦ χ (tf θ q)) (fun z ↦ (hEE z).1) (fun z ↦ (hEE z).2) ?_
  set q := (D.fr e).loc z
  rcases le_or_gt (q 0) (min ρ (1 / 2)) with hx | hx
  · have hθ24 : θ ≤ 1 / (24 * M) := by rwa [le_div_iff₀ (by positivity)]
    have h24 : 1 / (24 * M) = 1 / M / 24 := by rw [div_div, mul_comm]
    have h1 : q 1 ≤ 1 / M / 4 * q 0 := by
      refine c3.le.trans ?_
      gcongr
      have : 0 < 1 / M := by positivity
      linarith
    have hM1 : 1 / M ≤ 1 := (div_le_one hM0).2 hM
    have h2 : ‖q‖ ≤ 1 := by
      refine (vec_norm_le _).trans ?_
      rw [abs_of_pos c1, abs_of_pos hy]
      have := hx.trans (min_le_right _ _)
      nlinarith
    exact (Hv _ g V _ _ P.side (len_pos H hM _).le a (ha.trans hμ) (hm.trans hμ) G W q c1 hy c3.le
      (hx.trans (min_le_left _ _)) (hN q hy h1 h2)).mono (le_max_left _ _) (le_max_left _ _)
      (by gcongr; exact min_le_left _ _) (by gcongr; exact le_max_left _ _)
  · -- far from the vertex the pair is not changed
    have h1 : tf θ q < 1 := by
      rw [tf, div_lt_one (by positivity)]
      calc q 1 < σ₁ := c4
        _ ≤ θ * min ρ (1 / 2) := b2
        _ < θ * q 0 := by gcongr
    have h2 : ContinuousAt (tf θ) q := (jet_tf hθ c1 (by
      have : θ * 24 ≤ 1 := by nlinarith
      rw [abs_of_pos hy]
      nlinarith)).diff.continuousAt
    have hev : ∀ᶠ w in 𝓝 q, χ (tf θ w) = 0 := by
      filter_upwards [h2.eventually_lt continuousAt_const h1] with w hw using hχ0 _ hw.le
    refine ((Ho _ g V _ _ P.side q hsN hy (c4.le.trans b1)).1.congr (hev.mono fun w hw ↦ ?_)
      (hev.mono fun w hw ↦ ?_)).mono (le_max_right _ _) (le_max_right _ _)
      (by gcongr; exact min_le_right _ _) (by gcongr; exact le_max_right _ _)
    · simp [bl, hw]
    · simp [blV, hw]

lemma gradv_loc {F : Frame} {g : ℝ² → ℝ} {z : ℝ²} (hg : DifferentiableAt ℝ g (F.loc z)) :
    F.R (gradv (fderiv ℝ (fun q ↦ g (F.loc q)) z)) = gradv (fderiv ℝ g (F.loc z)) := by
  refine ext_inner_right ℝ fun d ↦ ?_
  have h1 : inner ℝ (F.R (gradv (fderiv ℝ (fun q ↦ g (F.loc q)) z))) d =
      inner ℝ (gradv (fderiv ℝ (fun q ↦ g (F.loc q)) z)) (F.R.symm d) := by
    have h2 := F.R.inner_map_map (gradv (fderiv ℝ (fun q ↦ g (F.loc q)) z)) (F.R.symm d)
    rwa [F.R.apply_symm_apply] at h2
  rw [h1, inner_gradv, inner_gradv, fderiv_loc hg]
  change fderiv ℝ g (F.loc z) (F.R (F.R.symm d)) = _
  rw [F.R.apply_symm_apply]

/-- The assumption on the given pair, in the frame of an end. -/
lemma near_side (H : D.Admissible M Λ μ r₁ m₀) {e : ι × Bool} {g : ℝ² → ℝ}
    {V : ℝ² → ℝ²} (P : D.EndPair M e g V) {z : ℝ²} (hz : z ∈ D.Ω) (hΦ : z ∈ D.nearΦ (1 / M))
    (hN : (D.fr e).loc z ∈ sideN M (D.ℓ e.1)) (h0 : 0 ≤ (D.fr e).loc z 0)
    (h1 : (D.fr e).loc z 0 ≤ D.ℓ e.1) (hy : (D.fr e).loc z 1 < 1 / M) :
    NearSide M g V (fun q ↦ D.GF ((D.fr e).inv.loc q)) ((D.fr e).inv.pull D.VF)
      ((D.fr e).loc z) := by
  set F := D.fr e with hF
  have hx : 0 ≤ (D.F e.1).loc z 0 ∧ (D.F e.1).loc z 0 ≤ D.ℓ e.1 := by
    have h2 := (fr_loc (D := D) e z).2
    cases hb : e.2 <;> simp only [hb, Bool.cond_false, Bool.cond_true] at h2
    · rw [← h2]
      exact ⟨h0, h1⟩
    · constructor <;> linarith
  obtain ⟨n1, n2, n3⟩ := H.free_side e.1 z hz hΦ hx.1 hx.2 (by rwa [← (fr_loc (D := D) e z).1])
  rw [← (fr_loc (D := D) e z).1] at n1 n2 n3
  have hzz : F.inv.loc (F.loc z) = z := by rw [Frame.inv_loc, Frame.pt_loc]
  have dg : DifferentiableAt ℝ g (F.loc z) := (P.side.smooth_g _ hN).differentiableAt (by simp)
  have hgw : D.gw e.1 = fun q ↦ g (F.loc q) := (funext P.gw).symm
  have dgw : DifferentiableAt ℝ (D.gw e.1) z := by
    rw [hgw]
    exact (dg.hasFDerivAt.comp z (F.hasFDerivAt_loc z)).differentiableAt
  have dGF := (H.free z hz hΦ).jet.diff
  have hg' : g = fun q ↦ D.gw e.1 (F.inv.loc q) := funext fun q ↦ by
    rw [← P.gw, ← hF, Frame.inv_loc, Frame.loc_pt]
  refine ⟨?_, ?_, fun k ↦ ?_⟩
  · simp only [hzz]
    rw [P.gw]
    exact n1
  · have e1 : fderiv ℝ g (F.loc z) = (fderiv ℝ (D.gw e.1) z).comp
        (F.inv.R.toContinuousLinearEquiv : ℝ² →L[ℝ] ℝ²) := by
      conv_lhs => rw [hg']
      rw [fderiv_loc (by rwa [hzz]), hzz]
    rw [e1, fderiv_loc (by rwa [hzz]), hzz, ← ContinuousLinearMap.sub_comp]
    exact (norm_comp_R _).trans n2
  · have e1 : F.inv.pull D.VF (F.loc z) = F.R (D.VF z) := by
      rw [Frame.pull, hzz]
      rfl
    have e2 : V (F.loc z) = F.R (D.Vw e.1 z) := by
      rw [← P.Vw, Frame.pull, F.R.apply_symm_apply]
    have e3 : fderiv ℝ g (F.loc z) (Confinement.e k) =
        F.R (gradv (fderiv ℝ (D.gw e.1) z)) k := by
      rw [hgw, gradv_loc dg]
      rfl
    have e4 : F.inv.pull D.VF (F.loc z) k - V (F.loc z) k -
        2 * (D.GF (F.inv.loc (F.loc z)) - g (F.loc z)) * fderiv ℝ g (F.loc z) (Confinement.e k) =
        F.R (D.VF z - D.Vw e.1 z - (2 * (D.GF z - D.gw e.1 z)) •
          gradv (fderiv ℝ (D.gw e.1) z)) k := by
      rw [e1, e2, e3, hzz, P.gw, map_sub, map_sub, map_smul]
      rfl
    rw [e4]
    refine (abs_coord_le _ k).trans ?_
    rw [LinearIsometryEquiv.norm_map]
    exact n3

/-- The pair close to a piece which ends at the free part. -/
theorem exists_cone_free (hM : 1 ≤ M) :
    ∃ ξ : ℝ → ℝ, (∀ t, 0 ≤ ξ t ∧ ξ t ≤ 1) ∧ (∀ t ≤ 1 / (16 * M), ξ t = 1) ∧
      (∀ t, 1 / (8 * M) ≤ t → ξ t = 0) ∧
    ∃ σ₂ c C K : ℝ, 0 < σ₂ ∧ 0 < c ∧ 0 < C ∧ 0 < K ∧
      ∀ (ι ν : Type) (D : PolyData ι ν) (Λ μ r₁ m₀ θ σ₁ : ℝ), D.Admissible M Λ μ r₁ m₀ → 0 < θ →
        θ * (24 * M) ≤ 1 → σ₁ ≤ σ₂ → σ₁ * (8 * M ^ 2) ≤ 1 → ∀ e : ι × Bool,
        (D.fr e).p ∈ D.Φ → ∀ z ∈ D.Ω, z ∈ D.cone θ σ₁ e →
        Germ c C K K ((D.fr e).loc z 1)
          (bl (fun z ↦ ξ ((D.fr e).loc z 0)) (D.oG e.1) D.GF)
          (blV (fun z ↦ ξ ((D.fr e).loc z 0)) (D.oV e.1) D.VF) z := by
  have hM0 : 0 < M := by linarith
  obtain ⟨ξ, hξ01, hξ1, hξ0, σ₂, c, C, K, hσ₂, -, hc, hC, hK, Hf⟩ :=
    exists_free hM (ρ := 1 / (8 * M)) (by positivity)
  have e16 : 1 / (8 * M) / 2 = 1 / (16 * M) := by rw [div_div]; ring_nf
  rw [e16] at hξ1
  refine ⟨ξ, hξ01, hξ1, hξ0, σ₂, c, C, K, hσ₂, hc, hC, hK,
    fun ι ν D Λ μ r₁ m₀ θ σ₁ H hθ hθM hσ₁ hσM e hp z hz hc' ↦ ?_⟩
  obtain ⟨g, V, P⟩ := exists_endPair H hM e
  obtain ⟨hsN, hy1⟩ := cone_sideN H hM hσM hz hc'
  have hy := y_pos H e hz
  have hh := cone_h H hM hσM hθ hθM hz hc'
  obtain ⟨c1, c2, c3, c4⟩ := hc'
  set F := D.fr e with hF
  have hzz : F.inv.loc (F.loc z) = z := by rw [Frame.inv_loc, Frame.pt_loc]
  refine germ_world P hsN (fun q ↦ ξ (q 0)) (G₁ := fun q ↦ D.GF (F.inv.loc q))
    (V₁ := F.inv.pull D.VF) (fun w ↦ ?_) (fun w ↦ ?_) (Hf _ g V _ _ P.side _ _ _ hsN c1 hy
      (c4.le.trans hσ₁) fun hx ↦ ?_)
  · rw [← hF, Frame.inv_loc, Frame.pt_loc]
  · rw [← hF, Frame.pull, Frame.pull, Frame.inv_loc, Frame.pt_loc]
    exact (F.R.symm_apply_apply _).symm
  · have hΦ : z ∈ D.nearΦ (1 / M) := by
      refine ⟨_, hp, ?_⟩
      have := (dist_loc (D := D) e z F.p).2.2
      rw [(loc_p (D := D) e).1, (loc_p (D := D) e).2, sub_zero, sub_zero, abs_of_pos c1,
        abs_of_pos hy] at this
      have h2 : σ₁ ≤ 1 / (8 * M) := by
        rw [le_div_iff₀ (by positivity)]
        have : 0 < σ₁ := hy.trans c4
        nlinarith
      have h3 : 1 / (8 * M) = 1 / M / 8 := by rw [div_div, mul_comm]
      have h4 : 0 < 1 / M := by positivity
      linarith
    refine ⟨?_, near_side H P hz hΦ hsN c1.le (by linarith [len_pos H hM e.1]) hy1⟩
    have h1 := H.free z hz hΦ
    rw [hh, ← hzz] at h1
    have h2 := h1.loc
    rwa [hzz] at h2

end PolyData

end Confinement
