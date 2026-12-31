/-
Copyright (c) 2026 Sergio Conti, Francesco Maggi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sergio Conti, Francesco Maggi
-/
import Confinement.Junction.Sites
import Confinement.Mesh.Junctions

/-!
# The estimates for the sites of a triangle

[CM], (4.4) and Section 4.5. The data at two sites which are joined by an edge satisfy
`SiteJet.Close`, also after the additional rotations. The unit of the slopes can be replaced by the
one of another site.
-/

open Set Metric
open scoped RealInnerProductSpace

namespace Confinement

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)

open GFrame (J inner_two)

namespace SiteJet

/-- A site compared with itself. -/
lemma rel_self (r : ℝ) (a : SiteJet) (O g : ℝ²) (G : ℝ) : rel r a a O G g = 0 := by
  ext i
  · simp [rel]
  · simp [rel]
  · simp only [rel, dW, sub_self, PiLp.zero_apply, Aff.zero_ω]
    ring
  · simp [rel, axis]

/-- Larger constants. -/
lemma Close.mono {ζ ζ' D l l' : ℝ} {a b : SiteJet} (H : Close ζ D l a b) (h1 : ζ * l ≤ ζ' * l')
    (h2 : ζ ≤ ζ') (h3 : ζ' ≤ 1) (hl : 0 < l') (hx : ‖b.x - a.x‖ ≤ l') : Close ζ' D l' a b := by
  obtain ⟨hD, hl0, hζ, hζ1, -, hp, hE, hU, hW⟩ := H
  refine ⟨hD, hl, hζ.trans h2, h3, hx, hp.trans (by gcongr), hE.trans ?_, hU.trans ?_,
    hW.trans (by gcongr)⟩
  · calc _ = D * (ζ * l) := by ring
      _ ≤ D * (ζ' * l') := by gcongr
      _ = _ := by ring
  · calc _ = D ^ 2 * (ζ * l) := by ring
      _ ≤ D ^ 2 * (ζ' * l') := by gcongr
      _ = _ := by ring

/-- **Another unit for the slopes.** -/
lemma Close.unit {ζ ε D D' l : ℝ} {a b : SiteJet} (H : Close ζ D l a b)
    (hD' : 0 < D') (h1 : D ≤ 2 * D') (h2 : |(D / D') ^ 2 - 1| ≤ ε)
    (h3 : 4 * ζ + ε ≤ 1) : Close (4 * ζ + ε) D' l a b := by
  obtain ⟨hD, hl, hζ, hζ1, hx, hp, hE, hU, hW⟩ := H
  have hε : 0 ≤ ε := (abs_nonneg _).trans h2
  have hD2 : D ^ 2 ≤ 4 * D' ^ 2 := by nlinarith
  refine ⟨hD', hl, by positivity, h3, hx, ?_, ?_, ?_, ?_⟩
  · calc _ ≤ ζ * D := hp
      _ ≤ ζ * (2 * D') := by gcongr
      _ ≤ _ := by nlinarith [mul_nonneg hζ hD'.le, mul_nonneg hε hD'.le]
  · calc _ ≤ ζ * D * l := hE
      _ ≤ ζ * (2 * D') * l := by gcongr
      _ = 2 * (ζ * (D' * l)) := by ring
      _ ≤ 4 * (ζ * (D' * l)) + ε * (D' * l) := by
        have : 0 ≤ ζ * (D' * l) := by positivity
        have : 0 ≤ ε * (D' * l) := by positivity
        linarith
      _ = _ := by ring
  · have e : dU a b - D' ^ 2 • (b.x - a.x) =
        (dU a b - D ^ 2 • (b.x - a.x)) + (D' ^ 2 * ((D / D') ^ 2 - 1)) • (b.x - a.x) := by
      have : D' ^ 2 * ((D / D') ^ 2 - 1) = D ^ 2 - D' ^ 2 := by field_simp
      rw [this]
      module
    rw [e]
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul, Real.norm_eq_abs, abs_mul, abs_of_pos (by positivity : 0 < D' ^ 2)]
    calc _ ≤ ζ * D ^ 2 * l + D' ^ 2 * ε * l := by gcongr
      _ ≤ ζ * (4 * D' ^ 2) * l + D' ^ 2 * ε * l := by gcongr
      _ = _ := by ring
  · calc _ ≤ ζ * D ^ 2 := hW
      _ ≤ ζ * (4 * D' ^ 2) := by gcongr
      _ ≤ _ := by nlinarith [mul_nonneg hε (sq_nonneg D')]

/-- **The additional rotations.** -/
lemma Close.rot {ζ ε D l c c' : ℝ} {a b : SiteJet} (H : Close ζ D l a b)
    (h1 : |c| ≤ ε * D ^ 2) (h2 : |c'| ≤ 2 * ε * D ^ 2) (h3 : ζ + 3 * ε ≤ 1) :
    Close (ζ + 3 * ε) D l (a.rot c) (b.rot c') := by
  obtain ⟨hD, hl, hζ, hζ1, hx, hp, hE, hU, hW⟩ := H
  have hε : 0 ≤ ε := by
    have := (abs_nonneg _).trans h1
    exact (mul_nonneg_iff_of_pos_right (by positivity)).1 this
  refine ⟨hD, hl, by positivity, h3, hx, hp.trans ?_, hE.trans ?_, ?_, ?_⟩
  · gcongr
    linarith
  · gcongr
    linarith
  · have e : dU (a.rot c) (b.rot c') - D ^ 2 • ((b.rot c').x - (a.rot c).x) =
        (dU a b - D ^ 2 • (b.x - a.x)) - c • J (b.x - a.x) := by
      simp only [dU, SiteJet.rot]
      module
    rw [e]
    refine (norm_sub_le _ _).trans ?_
    rw [norm_smul, Real.norm_eq_abs, norm_J]
    calc _ ≤ ζ * D ^ 2 * l + ε * D ^ 2 * l := by gcongr
      _ ≤ _ := by nlinarith [mul_nonneg hε (mul_nonneg (sq_nonneg D) hl.le)]
  · have e : dW (a.rot c) (b.rot c') = dW a b + c' - c := by
      simp only [dW, SiteJet.rot]
      ring
    rw [e]
    have := abs_sub (dW a b + c') c
    have := abs_add_le (dW a b) c'
    calc _ ≤ ζ * D ^ 2 + 2 * ε * D ^ 2 + ε * D ^ 2 := by linarith
      _ = _ := by ring

/-- The estimates for the coefficients with one constant. -/
theorem rel_form {r ζ D l B : ℝ} {a b : SiteJet} (H : Close ζ D l a b) {O g : ℝ²} {G : ℝ}
    (K : At B D l a b O G g) (hr0 : 0 ≤ r) (hr1 : r ≤ 1) {η : ℝ} (hη : 8 * B ^ 2 * ζ ≤ η) :
    ‖(rel r a b O G g).p‖ ≤ (1 - r ^ 2) * (η * D) ∧ |(rel r a b O G g).c| ≤ (1 - r ^ 2) *
    (η * D * l) ∧ |(rel r a b O G g).ω| ≤ (1 - r ^ 2) * (η * D ^ 2) ∧ ‖(rel r a b O G g).b -
    ((1 - r ^ 2) * D ^ 2) • (b.x - a.x)‖ ≤ (1 - r ^ 2) * (η * D ^ 2 * l) := by
  obtain ⟨h1, h2, h3, h4⟩ := rel_small r H K hr0 hr1
  have hB := K.one_le
  have hD := H.D_pos
  have hl := H.l_pos
  have hζ := H.ζ_nonneg
  have hτ : 0 ≤ 1 - r ^ 2 := by nlinarith
  have k : ∀ c : ℝ, c ≤ 8 * B ^ 2 → c * ζ ≤ η :=
    fun c hc ↦ (mul_le_mul_of_nonneg_right hc hζ).trans hη
  have k1 := k 1 (by nlinarith)
  have k2 := k (2 * B) (by nlinarith)
  have k3 := k (5 * B) (by nlinarith)
  rw [one_mul] at k1
  exact ⟨h1.trans (by gcongr), h2.trans (by gcongr), h3.trans (by gcongr), h4.trans (by gcongr)⟩

end SiteJet

namespace Dyadic.Dart

variable {δ Cδ a₀ κ K B : ℝ} {F : ℝ² → ℝ} {V : ℝ² → ℝ²} {R : Region} {N : ℕ} {x : Key × ℕ → ℝ}
  {Y : Coord R.β R.A a₀} {G : ℝ² → ℝ} {g : Fc R.β R.A a₀ → ℝ²}

/-- The bound for the ratio of the lengths. -/
noncomputable def cQ (κ K : ℝ) : ℝ := 2 * K ^ 6 / κ ^ 3

/-- **The edges are not short.** -/
lemma len_vec (M : MeshOK κ K N x Y) (h : Dart N x Y) :
    0 < ‖h.vec‖ ∧ K * h.len ≤ cQ κ K * ‖h.vec‖ := by
  have hK := M.one_le
  have hκ := M.κ_pos
  have hl := h.len_pos
  have h1 := h.area_ge M
  have h2 : cr (h.s₂ - h.s₁) (h.s₃ - h.s₁) ≤ ‖h.vec‖ * (K * h.len) := by
    rw [cr_eq]
    refine (real_inner_le_norm _ _).trans ?_
    rw [norm_J]
    have h3 : ‖h.s₃ - h.s₁‖ ≤ K * h.len := by
      rw [← dist_eq_norm]
      exact M.diam h.q _ (sites_subset (M.sited _) h.tr.v.c₃.1) _ (mem_T₁ h M)
    exact mul_le_mul_of_nonneg_left h3 (norm_nonneg _)
  have h4 : κ ^ 3 * h.len ≤ 2 * K ^ 5 * ‖h.vec‖ := by
    refine le_of_mul_le_mul_right ?_ hl
    calc κ ^ 3 * h.len * h.len = κ ^ 3 * h.len ^ 2 := by ring
      _ ≤ 2 * K ^ 4 * cr (h.s₂ - h.s₁) (h.s₃ - h.s₁) := h1
      _ ≤ 2 * K ^ 4 * (‖h.vec‖ * (K * h.len)) := by gcongr
      _ = _ := by ring
  refine ⟨?_, ?_⟩
  · have : 0 < κ ^ 3 * h.len := by positivity
    exact (mul_pos_iff_of_pos_left (by positivity : (0 : ℝ) < 2 * K ^ 5)).1 (this.trans_le h4)
  · rw [cQ, div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
    calc _ = K * (κ ^ 3 * h.len) := by ring
      _ ≤ K * (2 * K ^ 5 * ‖h.vec‖) := by gcongr
      _ = _ := by ring

end Dyadic.Dart

end Confinement
