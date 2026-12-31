/-
Copyright (c) 2026 Sergio Conti, Francesco Maggi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sergio Conti, Francesco Maggi
-/
import Confinement.Filling.Extend
import Confinement.Filling.Cutoff

/-!
# Chords in the collar

[CM], proof of Lemma 5.1. If the defect of a pair is positive in a neighborhood of the boundary of a
convex set, and the chords between distant boundary points are strictly short, then the pair is
strictly short on the set of the points whose distance to the boundary is between `s` and `3 s`.
-/

open MeasureTheory Set Metric Filter Topology
open scoped NNReal

namespace Confinement

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)

/-- The distance to the boundary, zero outside `Ω`. -/
noncomputable def bd (Ω : Set ℝ²) (y : ℝ²) : ℝ := infDist y Ωᶜ

/-- A pair which is given in a neighborhood of the boundary of a convex set, see [CM], proof of
Lemma 5.1. The function `h` is the distance to the exact sides. The fields are extended arbitrarily
to the plane. -/
structure Collar (c C D m₀ σ A : ℝ) (K : ℝ≥0) (G : ℝ² → ℝ) (V : ℝ² → ℝ²) (h : ℝ² → ℝ)
    (Ω : Set ℝ²) : Prop where
  isOpen : IsOpen Ω
  convex : Convex ℝ Ω
  diam : ∀ q ∈ closure Ω, ∀ q' ∈ closure Ω, ‖q - q'‖ ≤ D
  lip_G : LipschitzWith K G
  lip_V : LipschitzWith K V
  le_h : ∀ y ∈ Ω, bd Ω y ≤ h y
  h_le : ∀ y ∈ Ω, h y ≤ D
  diff : ∀ y ∈ Ω, bd Ω y < σ → DifferentiableAt ℝ G y
  hess : ∀ q q', segment ℝ q q' ⊆ {y ∈ Ω | bd Ω y < σ} →
    ‖fderiv ℝ G q - fderiv ℝ G q'‖ ≤ A * ‖q - q'‖
  defect : ∀ᵐ y, y ∈ Ω → bd Ω y < σ → ∀ d : ℝ², c * h y ^ 2 * ‖d‖ ^ 2 ≤ qs G (comps V) y d ∧
    qs G (comps V) y d ≤ C * h y ^ 2 * ‖d‖ ^ 2
  chord : ∀ q ∈ frontier Ω, ∀ q' ∈ frontier Ω, σ / 8 ≤ ‖q - q'‖ → m₀ ≤ Gam G (comps V) q q'

lemma Gam_eq (G : ℝ² → ℝ) (V : ℝ² → ℝ²) (q q' : ℝ²) :
    Gam G (comps V) q q' = inner ℝ (V q - V q') (q - q') - (G q - G q') ^ 2 := by
  rw [EuclideanSpace.inner_eq_star_dotProduct]
  simp [Gam, comps, dotProduct, Fin.sum_univ_two]
  ring

lemma bd_lip (Ω : Set ℝ²) (x y : ℝ²) : |bd Ω x - bd Ω y| ≤ ‖x - y‖ := by
  rw [← Real.dist_eq, ← dist_eq_norm]
  have := (lipschitz_infDist_pt Ωᶜ).dist_le_mul x y
  rwa [NNReal.coe_one, one_mul] at this

lemma continuous_bd (Ω : Set ℝ²) : Continuous (bd Ω) := continuous_infDist_pt _

lemma bd_of_notMem {Ω : Set ℝ²} {y : ℝ²} (hy : y ∉ Ω) : bd Ω y = 0 := infDist_zero_of_mem hy

lemma mem_of_bd_pos {Ω : Set ℝ²} {y : ℝ²} (hy : 0 < bd Ω y) : y ∈ Ω := by
  by_contra h
  rw [bd_of_notMem h] at hy
  exact hy.false

lemma ball_bd_subset (Ω : Set ℝ²) (y : ℝ²) : ball y (bd Ω y) ⊆ Ω := by
  exact ball_infDist_compl_subset

section

variable {c C D m₀ σ A : ℝ} {K : ℝ≥0} {G : ℝ² → ℝ} {V : ℝ² → ℝ²} {h : ℝ² → ℝ} {Ω : Set ℝ²}

lemma Collar.compl_nonempty (H : Collar c C D m₀ σ A K G V h Ω) : (Ωᶜ).Nonempty := by
  by_contra hn
  rw [not_nonempty_iff_eq_empty, compl_empty_iff] at hn
  have h1 := H.diam ((|D| + 1) • e 0) (subset_closure (hn ▸ mem_univ _)) 0
    (subset_closure (hn ▸ mem_univ _))
  have h2 : ‖(e 0 : ℝ²)‖ = 1 := by simp [e]
  rw [sub_zero, norm_smul, h2, mul_one, Real.norm_eq_abs, abs_of_pos (by positivity)] at h1
  linarith [le_abs_self D]

/-- The function `bd` is concave on `Ω`; here only its superlevel sets are used. -/
lemma Collar.bd_seg (H : Collar c C D m₀ σ A K G V h Ω) {s : ℝ} {q q' : ℝ²}
    (hq : s ≤ bd Ω q) (hq' : s ≤ bd Ω q') : ∀ y ∈ segment ℝ q q', s ≤ bd Ω y := by
  rintro y ⟨a, b, ha, hb, hab, rfl⟩
  refine (le_infDist H.compl_nonempty).2 fun z hz ↦ ?_
  by_contra hlt
  push Not at hlt
  rw [dist_comm, dist_eq_norm] at hlt
  set w := z - (a • q + b • q') with hw
  refine hz ?_
  have h1 : q + w ∈ Ω := ball_bd_subset Ω q (by simpa using hlt.trans_le hq)
  have h2 : q' + w ∈ Ω := ball_bd_subset Ω q' (by simpa using hlt.trans_le hq')
  have h3 := H.convex h1 h2 ha hb hab
  have h4 : a • (q + w) + b • (q' + w) = z := by
    have : a • (q + w) + b • (q' + w) = a • q + b • q' + (a + b) • w := by module
    rw [this, hab, one_smul, hw]
    abel
  rwa [h4] at h3

/-- The closest point of the boundary. -/
lemma Collar.exists_proj (H : Collar c C D m₀ σ A K G V h Ω) {q : ℝ²} (hq : 0 < bd Ω q) :
    ∃ p ∈ frontier Ω, ‖q - p‖ = bd Ω q := by
  obtain ⟨p, hp, hqp⟩ := H.isOpen.isClosed_compl.exists_infDist_eq_dist H.compl_nonempty q
  refine ⟨p, ?_, by rw [← dist_eq_norm, ← hqp, bd]⟩
  rw [H.isOpen.frontier_eq]
  refine ⟨closure_mono (ball_bd_subset Ω q) ?_, hp⟩
  rw [closure_ball q hq.ne', mem_closedBall, dist_comm, ← hqp, bd]

/-- Strictly short chords in the collar. -/
theorem Collar.chords (H : Collar c C D m₀ σ A K G V h Ω) (hc : 0 < c) (hD : 0 < D)
    {s : ℝ} (hs : 0 < s) (hσ : 48 * s ≤ σ) (hm : 24 * (K * (1 + K) * D) * s ≤ m₀) (hm₀ : 0 < m₀)
    {q q' : ℝ²} (hq : s ≤ bd Ω q ∧ bd Ω q ≤ 3 * s) (hq' : s ≤ bd Ω q' ∧ bd Ω q' ≤ 3 * s) :
    min (c * (s / 2) ^ 2) (m₀ / (2 * D ^ 2)) * ‖q - q'‖ ^ 2 ≤ Gam G (comps V) q q' := by
  have hΩ : ∀ {y}, s ≤ bd Ω y → y ∈ Ω := fun hy ↦ mem_of_bd_pos (hs.trans_le hy)
  rcases le_total ‖q - q'‖ (σ / 4) with hn | hn
  · refine le_trans (mul_le_mul_of_nonneg_right (min_le_left _ _) (sq_nonneg _)) ?_
    have hcb := continuous_bd Ω
    refine gam_ge H.lip_G (lip_comps H.lip_V) (U := {y | s / 2 < bd Ω y ∧ bd Ω y < σ})
      ((isOpen_lt continuous_const hcb).inter (isOpen_lt hcb continuous_const)) (fun y hy ↦ ?_) ?_
    · refine ⟨by linarith [H.bd_seg hq'.1 hq.1 y hy], ?_⟩
      have h1 : ‖y - q‖ ≤ ‖q' - q‖ := by
        have := (convex_closedBall q ‖q' - q‖).segment_subset
          (mem_closedBall_iff_norm.2 le_rfl) (mem_closedBall_self (norm_nonneg _)) hy
        exact mem_closedBall_iff_norm.1 this
      rw [norm_sub_rev q' q] at h1
      have := (abs_le.1 (bd_lip Ω y q)).2
      linarith
    · filter_upwards [H.defect] with y hy hyU d
      have hyΩ : y ∈ Ω := mem_of_bd_pos ((half_pos hs).trans hyU.1)
      refine le_trans ?_ (hy hyΩ hyU.2 d).1
      have := hyU.1.le.trans (H.le_h y hyΩ)
      gcongr
  · refine le_trans (mul_le_mul_of_nonneg_right (min_le_right _ _) (sq_nonneg _)) ?_
    obtain ⟨p, hp, hqp⟩ := H.exists_proj (hs.trans_le hq.1)
    obtain ⟨p', hp', hqp'⟩ := H.exists_proj (hs.trans_le hq'.1)
    have hK : (0 : ℝ) ≤ K := K.2
    have d1 : ‖(q - q') - (p - p')‖ ≤ 6 * s := by
      rw [sub_sub_sub_comm]
      exact (norm_sub_le _ _).trans (by linarith)
    have d2 : ‖(V q - V q') - (V p - V p')‖ ≤ 6 * s * K := by
      rw [sub_sub_sub_comm]
      have h1 := H.lip_V.dist_le_mul q p
      have h2 := H.lip_V.dist_le_mul q' p'
      rw [dist_eq_norm, dist_eq_norm] at h1 h2
      refine (norm_sub_le _ _).trans ?_
      nlinarith
    have d3 : |(G q - G q') - (G p - G p')| ≤ 6 * s * K := by
      rw [sub_sub_sub_comm]
      have h1 := lip_abs H.lip_G q p
      have h2 := lip_abs H.lip_G q' p'
      refine (abs_sub _ _).trans ?_
      nlinarith
    have hq1 := H.diam q (subset_closure (hΩ hq.1)) q' (subset_closure (hΩ hq'.1))
    have hp1 := H.diam p (frontier_subset_closure hp) p' (frontier_subset_closure hp')
    have v1 : ‖V q - V q'‖ ≤ K * D := by
      have h1 := H.lip_V.dist_le_mul q q'
      rw [dist_eq_norm, dist_eq_norm] at h1
      exact h1.trans (by gcongr)
    have g1 : |G q - G q'| ≤ K * D := by
      exact (lip_abs H.lip_G q q').trans (by gcongr)
    have g2 : |G p - G p'| ≤ K * D := by
      exact (lip_abs H.lip_G p p').trans (by gcongr)
    have hfar := H.chord p hp p' hp' (by
      have := norm_sub_norm_le (q - q') (p - p')
      linarith)
    rw [Gam_eq] at hfar ⊢
    have i1 : inner ℝ (V q - V q') (q - q') - inner ℝ (V p - V p') (p - p') =
        inner ℝ (V q - V q') ((q - q') - (p - p')) +
          inner ℝ ((V q - V q') - (V p - V p')) (p - p') := by
      simp only [inner_sub_left, inner_sub_right]
      ring
    have i2 : |inner ℝ (V q - V q') ((q - q') - (p - p'))| ≤ K * D * (6 * s) :=
      (abs_real_inner_le_norm _ _).trans (by gcongr)
    have i3 : |inner ℝ ((V q - V q') - (V p - V p')) (p - p')| ≤ 6 * s * K * D :=
      (abs_real_inner_le_norm _ _).trans (by gcongr)
    have i4 : |(G q - G q') ^ 2 - (G p - G p') ^ 2| ≤ 6 * s * K * (2 * (K * D)) := by
      rw [show (G q - G q') ^ 2 - (G p - G p') ^ 2 =
        ((G q - G q') - (G p - G p')) * ((G q - G q') + (G p - G p')) by ring, abs_mul]
      gcongr
      exact (abs_add_le _ _).trans (by linarith)
    have i5 : m₀ / (2 * D ^ 2) * ‖q - q'‖ ^ 2 ≤ m₀ / 2 := by
      calc _ ≤ m₀ / (2 * D ^ 2) * D ^ 2 := by gcongr
        _ = _ := by field_simp
    have a2 := (abs_le.1 i2).1
    have a3 := (abs_le.1 i3).1
    have a4 := (abs_le.1 i4).2
    nlinarith

end

end Confinement
