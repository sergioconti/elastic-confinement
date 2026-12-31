/-
Copyright (c) 2026 Sergio Conti, Francesco Maggi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sergio Conti, Francesco Maggi
-/
import Confinement.Filling.Model

/-!
# The models at the vertices, in the form used below

[CM], proof of Lemma 5.1. One statement for the three models, with constants which depend only on
the bounds.
-/

open Set Metric Filter Topology
open scoped NNReal

namespace Confinement

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)

lemma Polar.mono {S S' c₀ c₀' ω γ ς : ℝ} {g m₁ m₂ : ℝ → ℝ} (P : Polar S c₀ ω γ ς g m₁ m₂)
    (hS : S ≤ S') (hc : c₀' ≤ c₀) : Polar S' c₀' ω γ ς g m₁ m₂ := by
  refine ⟨P.smooth, P.d₁, P.d₂, fun φ hφ ↦ ?_, fun φ hφ ↦ ?_, fun φ h1 h2 ↦ ?_, fun φ h1 h2 ↦ ?_,
    fun q h1 h2 d ↦ ?_, fun q h1 h2 h3 d ↦ ?_, fun q h1 h2 h3 d ↦ ?_⟩
  · obtain ⟨a1, a2, a3⟩ := P.bg φ hφ
    exact ⟨a1.trans hS, a2.trans hS, a3.trans hS⟩
  · obtain ⟨a1, a2, a3, a4⟩ := P.bm φ hφ
    exact ⟨a1.trans hS, a2.trans hS, a3.trans hS, a4.trans hS⟩
  · obtain ⟨a1, a2⟩ := P.near₁ φ h1 h2
    exact ⟨a1.trans (by gcongr), a2⟩
  · obtain ⟨a1, a2⟩ := P.near₂ φ h1 h2
    exact ⟨a1.trans (by gcongr), a2⟩
  · obtain ⟨a1, a2⟩ := P.df₁ q h1 h2 d
    exact ⟨a1.trans' (by gcongr), a2.trans (by gcongr)⟩
  · obtain ⟨a1, a2⟩ := P.df₂ q h1 h2 h3 d
    exact ⟨a1.trans' (by gcongr), a2.trans (by gcongr)⟩
  · obtain ⟨a1, a2⟩ := P.df₃ q h1 h2 h3 d
    exact ⟨a1.trans' (by gcongr), a2.trans (by gcongr)⟩

/-- The angles and the signs which occur: corners, and knots where the curvature
changes sign. -/
def VType (γ₀ γ ς : ℝ) : Prop :=
  (γ₀ ≤ γ ∧ γ ≤ Real.pi - γ₀ ∧ ς = 1) ∨ (γ = Real.pi ∧ ς = -1)

theorem exists_polar {γ₀ : ℝ} (hγ₀ : 0 < γ₀) (hγ₁ : γ₀ ≤ 1) : ∃ S c₀ : ℝ, 1 ≤ S ∧ 0 < c₀ ∧
    ∀ γ ς, VType γ₀ γ ς → ∃ g m₁ m₂ : ℝ → ℝ, Polar S c₀ (γ₀ / 4) γ ς g m₁ m₂ := by
  obtain ⟨S, c₀, hS, hc₀, -, H⟩ := exists_polar_corner hγ₀ hγ₁
  obtain ⟨S', hS', H'⟩ := exists_polar_b
  have hω : 0 < γ₀ / 4 := by positivity
  set ν := (γ₀ / 4) ^ 2 / 4 with hν
  have hν0 : 0 < ν := by positivity
  refine ⟨max S S', min c₀ ν, le_max_of_le_left hS, by positivity, fun γ ς h ↦ ?_⟩
  rcases h with ⟨h1, h2, rfl⟩ | ⟨rfl, rfl⟩
  · obtain ⟨g, m₁, m₂, P⟩ := H γ h1 h2
    exact ⟨g, m₁, m₂, P.mono (le_max_left _ _) (min_le_left _ _)⟩
  · obtain ⟨g, m₁, m₂, P⟩ := H' _ hω (by linarith)
    exact ⟨g, m₁, m₂, P.mono (le_max_right _ _) ((min_le_right _ _).trans (by linarith))⟩

lemma Jet.scale {B₁ B₂ : ℝ} {f : ℝ² → ℝ} {y : ℝ²} (h : Jet B₁ B₂ f y) (a : ℝ) :
    Jet (|a| * B₁) (|a| * B₂) (fun z ↦ a * f z) y := by
  have he : fderiv ℝ (fun z ↦ a * f z) =ᶠ[𝓝 y] fun z ↦ a • fderiv ℝ f z := by
    filter_upwards [h.ev] with z hz using (hz.hasFDerivAt.const_mul a).fderiv
  refine ⟨h.ev.mono fun z hz ↦ hz.const_mul a, ?_, Lp.congr ?_ he⟩
  · rw [he.self_of_nhds, norm_smul, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left h.d1 (abs_nonneg _)
  · filter_upwards [h.d2] with z hz
    rw [← smul_sub, norm_smul, Real.norm_eq_abs, mul_assoc]
    exact mul_le_mul_of_nonneg_left hz (abs_nonneg _)

lemma Germ.scale {c C K₁ K₂ A s : ℝ} {G : ℝ² → ℝ} {V : ℝ² → ℝ²} {y : ℝ²} (a : ℝ) (ha : a ≠ 0)
    (j : Jet K₁ A G y) (l : Lp K₂ V y) (df : ∀ d : ℝ², c * s ^ 2 * ‖d‖ ^ 2 ≤ qs G (comps V) y d ∧
    qs G (comps V) y d ≤ C * s ^ 2 * ‖d‖ ^ 2) {K : ℝ} (hK₁ : |a| * K₁ ≤ K) (hK₂ : a ^ 2 * K₂ ≤ K) :
    Germ (a ^ 2 * c) (a ^ 2 * C) K (|a| * A) s (fun z ↦ a * G z) (fun z ↦ a ^ 2 • V z) y := by
  refine ⟨(j.scale a).mono hK₁ le_rfl, ?_, fun hd d ↦ ?_⟩
  · refine Lp.mono (K := a ^ 2 * K₂) ?_ hK₂
    filter_upwards [l] with z hz
    rw [← smul_sub, norm_smul, norm_pow, Real.norm_eq_abs, sq_abs, mul_assoc]
    exact mul_le_mul_of_nonneg_left hz (sq_nonneg _)
  · have hV : DifferentiableAt ℝ V y := by
      refine (hd.const_smul (a ^ 2)⁻¹).congr_of_eventuallyEq (.of_forall fun z ↦ ?_)
      simp [smul_smul, ha]
    have h1 := df d
    rw [qs_eq_inner hV] at h1
    have h2 : fderiv ℝ (fun z ↦ a ^ 2 • V z) y = a ^ 2 • fderiv ℝ V y :=
      (hV.hasFDerivAt.const_smul (a ^ 2)).fderiv
    rw [qs_eq_inner hd, h2, (j.diff.hasFDerivAt.const_mul a).fderiv]
    simp only [FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, inner_smul_left, RCLike.conj_to_real]
    have ha2 : 0 ≤ a ^ 2 := sq_nonneg _
    constructor
    · linarith [mul_le_mul_of_nonneg_left h1.1 ha2]
    · linarith [mul_le_mul_of_nonneg_left h1.2 ha2]

/-- A model at a vertex: the sector has the angle `γ`, the curvatures on the two sides are `2 a` and
`2 ς a`. The second side is described after the reflection `refR γ`. -/
structure VModel (C₀ c₀ ω γ ς a : ℝ) (G : ℝ² → ℝ) (W : ℝ² → ℝ²) : Prop where
  near₁ : ∀ q : ℝ², 0 < q 1 → q 1 ≤ ω * q 0 → ‖q‖ ≤ 1 → NearRay C₀ c₀ a G W q
  near₂ : ∀ q : ℝ², 0 < q 1 → q 1 ≤ ω * q 0 → ‖q‖ ≤ 1 →
    NearRay C₀ c₀ (ς * a) (fun q ↦ G (refR γ q)) (fun q ↦ refR γ (W (refR γ q))) q
  mid : ∀ θ, 0 < θ → ∀ q : ℝ², q ≠ 0 → θ * ‖q‖ ≤ q 1 → θ * ‖q‖ ≤ refR γ q 1 → ‖q‖ ≤ 1 →
    Germ (c₀ * θ ^ 2) C₀ C₀ C₀ ‖q‖ G W q
  gG : ∀ q : ℝ², 0 < q 1 → |G q| ≤ C₀ * ‖q‖ ^ 2
  gW : ∀ q : ℝ², 0 < q 1 → ‖q‖ ≤ 1 → ‖W q‖ ≤ C₀ * ‖q‖ ^ 3

/-- The angle close to the first side. -/
lemma ang_le {q : ℝ²} {ω : ℝ} (h1 : 0 < q 1) (h2 : q 1 ≤ ω * q 0) (hω : 0 < ω) :
    0 < q 0 ∧ ang q ≤ ω := by
  obtain ⟨hn, hφ, e0, e1⟩ := ang_spec h1
  have h0 : 0 < q 0 := pos_of_mul_pos_right (h1.trans_le h2) hω.le
  have hc : 0 < Real.cos (ang q) := pos_of_mul_pos_right (e0 ▸ h0) hn.le
  have h3 : ang q < Real.pi / 2 := by
    by_contra h
    exact absurd (Real.cos_nonpos_of_pi_div_two_le_of_le (not_lt.1 h)
      (by linarith [hφ.2, Real.pi_pos])) (not_le.2 hc)
  refine ⟨h0, (Real.le_tan hφ.1.le h3).trans ?_⟩
  rw [Real.tan_eq_sin_div_cos, div_le_iff₀ hc]
  rw [e0, e1] at h2
  have : ‖q‖ * Real.sin (ang q) ≤ ‖q‖ * (ω * Real.cos (ang q)) := by linarith
  exact le_of_mul_le_mul_left this hn

theorem exists_vmodel {M γ₀ : ℝ} (hM : 1 ≤ M) (hγ₀ : 0 < γ₀) (hγ₁ : γ₀ ≤ 1) :
    ∃ C₀ c₀ : ℝ, 1 ≤ C₀ ∧ 0 < c₀ ∧ ∀ γ ς a : ℝ, VType γ₀ γ ς → 1 / (4 * M) ≤ |a| → |a| ≤ M →
      ∃ (G : ℝ² → ℝ) (W : ℝ² → ℝ²), VModel C₀ c₀ (γ₀ / 4) γ ς a G W := by
  obtain ⟨S, c₁, hS, hc₁, H⟩ := exists_polar hγ₀ hγ₁
  have hM0 : 0 < M := by linarith
  have hS0 : 0 < S := by linarith
  have hMM : M ≤ M ^ 2 := by nlinarith
  refine ⟨50 * S * M ^ 2, c₁ / (16 * M ^ 2), by nlinarith, by positivity, fun γ ς a ht ha1 ha2 ↦ ?_⟩
  obtain ⟨g, m₁, m₂, P⟩ := H γ ς ht
  set ω := γ₀ / 4 with hωd
  have hω : 0 < ω := by positivity
  have hω1 : ω ≤ 1 := by linarith
  have hπ := Real.pi_gt_three
  have hγ : γ ≤ Real.pi := by rcases ht with ⟨-, h, -⟩ | ⟨rfl, -⟩ <;> linarith
  have hωγ : ω < γ := by rcases ht with ⟨h, -, -⟩ | ⟨rfl, -⟩ <;> linarith
  have hς : ς ^ 2 = 1 := by rcases ht with ⟨-, -, rfl⟩ | ⟨-, rfl⟩ <;> norm_num
  have ha0 : 0 < |a| := lt_of_lt_of_le (by positivity) ha1
  have hane : a ≠ 0 := abs_pos.1 ha0
  have a2 : a ^ 2 ≤ M ^ 2 := by rw [← sq_abs]; gcongr
  have a1 : 1 / (16 * M ^ 2) ≤ a ^ 2 := by
    rw [← sq_abs a]
    calc _ = (1 / (4 * M)) ^ 2 := by field_simp; norm_num
      _ ≤ _ := by gcongr
  have a3 : c₁ / (16 * M ^ 2) ≤ a ^ 2 * c₁ := by
    calc _ = 1 / (16 * M ^ 2) * c₁ := by ring
      _ ≤ _ := by gcongr
  have b1 : a ^ 2 * S ≤ 50 * S * M ^ 2 := by nlinarith
  have b2 : |a| * (41 * S) ≤ 50 * S * M ^ 2 := by nlinarith
  have b3 : a ^ 2 * (42 * S) ≤ 50 * S * M ^ 2 := by nlinarith
  -- the germ, for any bound for the defect
  have jG : ∀ q : ℝ², 0 < q 1 → Jet (6 * S * ‖q‖) (41 * S) (pG g) q := fun q hq ↦ by
    have hφ := (ang_spec hq).2.1
    obtain ⟨c1, c2, c3⟩ := P.bg _ hφ
    exact jet_pG hq P.smooth hS0 c1 c2 c3
  have gm : ∀ (q : ℝ²) (c s : ℝ), 0 < q 1 → ‖q‖ ≤ 1 → (∀ d, c * s ^ 2 * ‖d‖ ^ 2 ≤
      qs (pG g) (comps (pV m₁ m₂)) q d ∧ qs (pG g) (comps (pV m₁ m₂)) q d ≤
        S * s ^ 2 * ‖d‖ ^ 2) → Germ (a ^ 2 * c) (50 * S * M ^ 2) (50 * S * M ^ 2) (50 * S * M ^ 2) s
          (fun q ↦ a * pG g q) (fun q ↦ a ^ 2 • pV m₁ m₂ q) q := fun q c s hq hq1 hd ↦ by
    have hφ := (ang_spec hq).2.1
    obtain ⟨c1, c2, c3, c4⟩ := P.bm _ hφ
    obtain ⟨l1, -⟩ := lp_pV hq hq1 hS0 (P.d₁ _) (P.d₂ _) c1 c2 c3 c4
    refine (Germ.scale a hane (jG q hq) l1 hd (K := 50 * S * M ^ 2) ?_ b3).mono le_rfl b2 le_rfl ?_
    · calc _ ≤ M * (6 * S * 1) := by gcongr
        _ ≤ _ := by nlinarith
    · gcongr
  have gr : ∀ q : ℝ², 0 < q 1 → q 1 ≤ ω * q 0 →
      |a| * (6 * S * ‖q‖) ≤ 50 * S * M ^ 2 * q 0 := fun q h1 h2 ↦ by
    obtain ⟨h0, -⟩ := ang_le h1 h2 hω
    have h3 : ‖q‖ ≤ 2 * q 0 := by
      refine (vec_norm_le _).trans ?_
      rw [abs_of_pos h0, abs_of_pos h1]
      nlinarith
    calc _ ≤ M ^ 2 * (6 * S * (2 * q 0)) := by gcongr; linarith
      _ ≤ _ := by
          have : 0 ≤ S * M ^ 2 * q 0 := by positivity
          linarith
  -- the value close to a side
  have vl : ∀ (q : ℝ²) (t σ : ℝ), 0 < q 1 → q 1 ≤ ω * q 0 → |t - σ| ≤ S * Real.sin (ang q) ^ 4 →
      |a * (‖q‖ ^ 2 * t) - σ * a * (q 0 ^ 2 + q 1 ^ 2)| ≤ 50 * S * M ^ 2 * q 1 ^ 4 / q 0 ^ 2 :=
    fun q t σ h1 h2 h3 ↦ by
      obtain ⟨h0, -⟩ := ang_le h1 h2 hω
      obtain ⟨hn, -, -, e1⟩ := ang_spec h1
      rw [← normSq, show a * (‖q‖ ^ 2 * t) - σ * a * ‖q‖ ^ 2 = a * ‖q‖ ^ 2 * (t - σ) by ring,
        abs_mul, abs_mul, abs_of_nonneg (sq_nonneg ‖q‖)]
      have h4 : ‖q‖ ^ 2 * Real.sin (ang q) ^ 4 = q 1 ^ 4 / ‖q‖ ^ 2 := by
        rw [show q 1 ^ 4 = (‖q‖ * Real.sin (ang q)) ^ 4 by rw [← e1]]
        field_simp
      have h5 : q 0 ^ 2 ≤ ‖q‖ ^ 2 := by rw [normSq]; nlinarith
      calc _ ≤ M ^ 2 * ‖q‖ ^ 2 * (S * Real.sin (ang q) ^ 4) := by gcongr; linarith
        _ = S * M ^ 2 * (‖q‖ ^ 2 * Real.sin (ang q) ^ 4) := by ring
        _ = S * M ^ 2 * (q 1 ^ 4 / ‖q‖ ^ 2) := by rw [h4]
        _ ≤ 50 * S * M ^ 2 * (q 1 ^ 4 / q 0 ^ 2) := by gcongr; linarith
        _ = _ := by ring
  refine ⟨fun q ↦ a * pG g q, fun q ↦ a ^ 2 • pV m₁ m₂ q, fun q h1 h2 hq1 ↦ ?_,
    fun q h1 h2 hq1 ↦ ?_, fun θ hθ q hne h1 h2 hq1 ↦ ?_, fun q h1 ↦ ?_, fun q h1 hq1 ↦ ?_⟩
  · -- the first side
    obtain ⟨h0, h3⟩ := ang_le h1 h2 hω
    obtain ⟨n1, n2, n3⟩ := P.near₁ _ (ang_spec h1).2.1.1 h3
    refine ⟨?_, fun j ↦ ?_, ?_, (gm q c₁ _ h1 hq1 (P.df₁ q h1 h3)).mono le_rfl le_rfl
      (by gcongr) le_rfl⟩
    · have := vl q _ 1 h1 h2 n1
      rwa [one_mul, normSq] at this
    · have h4 := pV_knot q h1 j
      have h5 : pV m₁ m₂ q j = knotV 1 j q := by
        rw [← h4]
        simp only [pV, n2, n3]
      rw [PiLp.smul_apply, h5, knotV, knotV]
      split_ifs <;> simp
    · exact ((jG q h1).scale a).d1.trans (gr q h1 h2)
  · -- the second side
    obtain ⟨h0, h3⟩ := ang_le h1 h2 hω
    obtain ⟨p1, p2, p3⟩ := refR_ang hγ h1 (h3.trans_lt hωγ)
    have hφ := (ang_spec h1).2.1
    obtain ⟨n1, n2, n3⟩ := P.near₂ _ hφ.1 h3
    set F : Frame := ⟨0, refR γ⟩ with hF
    have hloc : ∀ q, F.loc q = refR γ q := fun q ↦ by simp [Frame.loc, hF]
    have hpull : ∀ (V : ℝ² → ℝ²) q, F.pull V q = refR γ (V (refR γ q)) := fun V q ↦ by
      simp only [Frame.pull, hloc]
      exact refR_symm γ _
    have g1 := gm (refR γ q) c₁ _ p1 (p3.trans_le hq1) (P.df₂ _ p1
      (by rw [p2]; linarith [hφ.1]) (by rw [p2]; linarith))
    rw [p2, p3, sub_sub_cancel, ← (ang_spec h1).2.2.2, ← hloc] at g1
    have g2 := g1.loc
    refine ⟨?_, fun j ↦ ?_, ?_, ((g2.congr (.of_forall fun z ↦ ?_)
      (.of_forall fun z ↦ (hpull _ z).symm)).mono le_rfl le_rfl (by gcongr) le_rfl)⟩
    · have := vl q _ ς h1 h2 n1
      simp only [pG]
      rwa [← normSq (refR γ q), p2, p3]
    · have h4 := pV_knot q h1 j
      have h5 : ∀ j, pV m₁ m₂ (refR γ q) j = ‖q‖ ^ 2 * (if j = 0 then
          m₁ (γ - ang q) * refR γ q 0 - m₂ (γ - ang q) * refR γ q 1 else
          m₁ (γ - ang q) * refR γ q 1 + m₂ (γ - ang q) * refR γ q 0) := fun j ↦ by
        simp only [pV, ← normSq, p2, p3]
      have h6 : refR γ (pV m₁ m₂ (refR γ q)) j = knotV 1 j q := by
        rw [← h4]
        have e0 := congrArg (fun z : ℝ² ↦ z 0) (refR_refR γ q)
        have e1 := congrArg (fun z : ℝ² ↦ z 1) (refR_refR γ q)
        simp only at e0 e1
        generalize pV m₁ m₂ (refR γ q) = w at h5 ⊢
        rw [refR_zero] at e0
        rw [refR_one] at e1
        fin_cases j
        · simp only [Fin.zero_eta, refR_zero γ w, h5, pV, ← normSq, n2, n3, ite_true,
            one_ne_zero, ite_false]
          linear_combination (‖q‖ ^ 2 * (4 / 3 * (1 + Real.sin (ang q) ^ 2))) * e0 +
            (‖q‖ ^ 2 * (4 / 3 * (Real.sin (ang q) * Real.cos (ang q)))) * e1
        · simp only [Fin.mk_one, refR_one γ w, h5, pV, ← normSq, n2, n3, ite_true,
            one_ne_zero, ite_false]
          linear_combination (‖q‖ ^ 2 * (4 / 3 * (1 + Real.sin (ang q) ^ 2))) * e1 -
            (‖q‖ ^ 2 * (4 / 3 * (Real.sin (ang q) * Real.cos (ang q)))) * e0
      rw [map_smul, PiLp.smul_apply, h6, knotV, knotV]
      split_ifs <;> simp [mul_pow, hς]
    · have h4 := (((jG (refR γ q) p1).scale a))
      rw [← hloc] at h4
      have h5 := h4.loc.d1
      simp only [hloc, p3] at h5
      exact h5.trans (gr q h1 h2)
    · simp only [hloc]
  · -- the interior of the sector
    have hn : 0 < ‖q‖ := norm_pos_iff.2 hne
    have hq : 0 < q 1 := (by positivity : 0 < θ * ‖q‖).trans_le h1
    obtain ⟨-, hφ, e0, e1⟩ := ang_spec hq
    have e2 : refR γ q 1 = ‖q‖ * Real.sin (γ - ang q) := by
      rw [refR_one, Real.sin_sub]
      linear_combination Real.sin γ * e0 - Real.cos γ * e1
    have s1 : θ ≤ Real.sin (ang q) := by
      rw [e1] at h1
      exact le_of_mul_le_mul_left (by linarith) hn
    have s2 : θ ≤ Real.sin (γ - ang q) := by
      rw [e2] at h2
      exact le_of_mul_le_mul_left (by linarith) hn
    have hφγ : ang q < γ := by
      by_contra h
      have := Real.sin_nonpos_of_nonpos_of_neg_pi_le (x := γ - ang q) (by linarith)
        (by linarith [hφ.2])
      linarith
    have s3 := Real.sin_le_one (ang q)
    have s4 := Real.sin_le_one (γ - ang q)
    have hθ1 : θ ≤ 1 := s1.trans s3
    have hd : ∀ d, c₁ * θ ^ 2 * ‖q‖ ^ 2 * ‖d‖ ^ 2 ≤ qs (pG g) (comps (pV m₁ m₂)) q d ∧
        qs (pG g) (comps (pV m₁ m₂)) q d ≤ S * ‖q‖ ^ 2 * ‖d‖ ^ 2 := fun d ↦ by
      have hs : ∀ s : ℝ, θ ≤ s → s ≤ 1 → c₁ * θ ^ 2 * ‖q‖ ^ 2 * ‖d‖ ^ 2 ≤
          c₁ * (‖q‖ * s) ^ 2 * ‖d‖ ^ 2 ∧
          S * (‖q‖ * s) ^ 2 * ‖d‖ ^ 2 ≤ S * ‖q‖ ^ 2 * ‖d‖ ^ 2 := fun s k1 k2 ↦ by
        have hs0 : 0 ≤ s := hθ.le.trans k1
        constructor
        · calc _ = c₁ * (‖q‖ * θ) ^ 2 * ‖d‖ ^ 2 := by ring
            _ ≤ _ := by gcongr
        · calc _ ≤ S * (‖q‖ * 1) ^ 2 * ‖d‖ ^ 2 := by gcongr
            _ = _ := by rw [mul_one]
      rcases le_total (ang q) ω with h | h
      · obtain ⟨k1, k2⟩ := P.df₁ q hq h d
        rw [e1] at k1 k2
        exact ⟨(hs _ s1 s3).1.trans k1, k2.trans (hs _ s1 s3).2⟩
      rcases le_total (γ - ω) (ang q) with h' | h'
      · obtain ⟨k1, k2⟩ := P.df₂ q hq hφγ h' d
        exact ⟨(hs _ s2 s4).1.trans k1, k2.trans (hs _ s2 s4).2⟩
      · obtain ⟨k1, k2⟩ := P.df₃ q hq h h' d
        refine ⟨k1.trans' ?_, k2⟩
        have : θ ^ 2 ≤ 1 := pow_le_one₀ hθ.le hθ1
        calc _ ≤ c₁ * 1 * ‖q‖ ^ 2 * ‖d‖ ^ 2 := by gcongr
          _ = _ := by rw [mul_one]
    refine (gm q _ _ hq hq1 hd).mono le_rfl le_rfl ?_ le_rfl
    rw [← mul_assoc (a ^ 2)]
    gcongr
  · have hφ := (ang_spec h1).2.1
    rw [pG, ← normSq, abs_mul, abs_mul, abs_of_nonneg (sq_nonneg ‖q‖)]
    calc _ ≤ M ^ 2 * (‖q‖ ^ 2 * S) := by
          gcongr
          · linarith
          · exact (P.bg _ hφ).1
      _ ≤ _ := by
          have : 0 ≤ S * M ^ 2 * ‖q‖ ^ 2 := by positivity
          linarith
  · have hφ := (ang_spec h1).2.1
    obtain ⟨c1, c2, c3, c4⟩ := P.bm _ hφ
    obtain ⟨-, l1⟩ := lp_pV h1 hq1 hS0 (P.d₁ _) (P.d₂ _) c1 c2 c3 c4
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg a)]
    calc _ ≤ M ^ 2 * (4 * S * ‖q‖ ^ 3) := by gcongr
      _ ≤ _ := by
          have : 0 ≤ S * M ^ 2 * ‖q‖ ^ 3 := by positivity
          linarith

end Confinement
