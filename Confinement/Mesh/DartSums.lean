/-
Copyright (c) 2026 Sergio Conti, Francesco Maggi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sergio Conti, Francesco Maggi
-/
import Confinement.Mesh.Sums
import Confinement.Mesh.DartMesh

/-!
# Sums over the edges of the mesh

[CM], (3.7): the sum of `D²` over all edges of the triangulation is controlled by the area, since
there is a bounded number of edges in each affine triangle (`tsum_dart_le`).
-/

open Set MeasureTheory

namespace Confinement

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)

namespace Dyadic

variable {β : ℝ² → ℝ} {A₀ a₀ : ℝ}

/-- The squares of the mesh are contained in the domain. -/
lemma hsq_subset (hA : 0 < A₀) (ha : 0 < a₀) (t : Idx β A₀ a₀) : hsq t.1.1 ⊆ {z | 0 < β z} :=
  fun z hz ↦ by
  have h1 := t.1.2.small hA.le z (by
    have h0 : (0 : ℝ) < 2 ^ t.1.1.1 := by positivity
    intro i
    have h2 := congrFun (show pos t.1.1.1 z = t.1.1.2 from hz) i
    simp only [pos, Int.floor_eq_iff, le_div_iff₀ h0, div_lt_iff₀ h0] at h2
    exact ⟨h2.1, h2.2.le⟩)
  have h3 : 0 < a₀ * β z := lt_of_lt_of_le (by positivity) h1
  exact (mul_pos_iff_of_pos_left ha).1 h3

/-- `D²` is controlled by the area of the square, also if the square is the one of the other
triangle at the edge. -/
lemma beta_sq_le (hA : 0 < A₀) (ha : 0 < a₀) (ha' : a₀ < 1 / 2)
    (hβ : ∀ z w, |β z - β w| ≤ A₀ * ‖z - w‖) (Y : Coord β A₀ a₀) {q : Fc β A₀ a₀}
    {z : ℝ²} (hz : z ∈ tri (Y.S q)) : ENNReal.ofReal (β z ^ 2) ≤
    ENNReal.ofReal (1024 * (A₀ ^ 2 / a₀ ^ 2)) * ENNReal.ofReal (((2 : ℝ) ^ q.1.1.1.1.1) ^ 2) := by
  rw [← ENNReal.ofReal_mul (by positivity)]
  refine ENNReal.ofReal_le_ofReal ?_
  obtain ⟨σ, -, h0⟩ := Y.near_T hA ha ha' hβ hz
  have h1 := (size_T hA.le ha.le hβ _ h0).2
  -- the common endpoint
  have h2 := (size_T hA.le ha.le hβ _ (endOf_ep true (sd σ q.1)).mem).1
  rw [ep_sd hA ha ha' hβ] at h2
  have h3 := (size_T hA.le ha.le hβ _ (endOf_ep true q.1).mem).2
  obtain ⟨s, hs⟩ : ∃ s, s = (2 : ℝ) ^ q.1.1.1.1.1 := ⟨_, rfl⟩
  obtain ⟨s', hs'⟩ : ∃ s', s' = (2 : ℝ) ^ (sd σ q.1).1.1.1.1 := ⟨_, rfl⟩
  have p0 : 0 < s := hs ▸ by positivity
  have p1 : 0 < s' := hs' ▸ by positivity
  rw [← hs'] at h1 h2
  rw [← hs] at h3 ⊢
  have h4 : a₀ * β z ≤ 32 * (s * A₀) := by
    have k0 : 0 < s * A₀ := by positivity
    have k1 : a₀ * (s * A₀) ≤ 1 / 2 * (s * A₀) := by gcongr
    have k2 : a₀ * (s' * A₀) ≤ 1 / 2 * (s' * A₀) := by gcongr
    linarith
  have h5 : 0 ≤ a₀ * β z :=
    le_trans (by positivity) (size_T hA.le ha.le hβ _ h0).1
  have h6 := pow_le_pow_left₀ h5 h4 2
  rw [show 1024 * (A₀ ^ 2 / a₀ ^ 2) * s ^ 2 = (32 * (s * A₀)) ^ 2 / a₀ ^ 2 by ring,
    le_div_iff₀ (by positivity)]
  linarith [mul_pow a₀ (β z) 2]

namespace Dart

variable {κ K : ℝ} {N : ℕ} {x : Key × ℕ → ℝ} {Y : Coord β A₀ a₀}

/-- The number of darts in one triangle. -/
noncomputable def nT (N : ℕ) : ENNReal :=
  (Fintype.card ((Fin 3 × Option Bool) × (SI N × SI N)) : ENNReal)

/-- **The sum over the edges.** -/
theorem tsum_dart_le (M : MeshOK κ K N x Y) (D : Set ℝ²) (f : Dart N x Y → ENNReal)
    (c : ENNReal) (hf : ∀ h, f h ≤ c * ENNReal.ofReal (β h.s₁ ^ 2)) :
    ∑' h : {h : Dart N x Y // hsq h.q.1.1.1.1 ⊆ D}, f h.1 ≤
    c * (ENNReal.ofReal (1024 * (A₀ ^ 2 / a₀ ^ 2)) * (nT N * (maxLen * volume D))) := by
  have hA := M.hA
  have ha := M.ha
  have h1 : ∀ h : Dart N x Y, ∃ j, st (Y.S h.q) (qt N x h.q) j = h.s₁ := fun h ↦ h.tr.v.c₁.1
  have h2 : ∀ h : Dart N x Y, ∃ j, st (Y.S h.q) (qt N x h.q) j = h.s₂ := fun h ↦ h.tr.v.c₂.1
  choose j₁ hj₁ using h1
  choose j₂ hj₂ using h2
  let φ : {h : Dart N x Y // hsq h.q.1.1.1.1 ⊆ D} →
      {t : Idx β A₀ a₀ // hsq t.1.1 ⊆ D} × ((Fin 3 × Option Bool) × (SI N × SI N)) :=
    fun h ↦ (⟨h.1.q.1.1, h.2⟩, ((h.1.q.1.2, h.1.q.2), (j₁ h.1, j₂ h.1)))
  have hφ : Function.Injective φ := by
    rintro ⟨h, hs⟩ ⟨h', hs'⟩ e
    simp only [φ, Prod.mk.injEq, Subtype.mk.injEq] at e
    obtain ⟨e1, ⟨e2, e3⟩, e4, e5⟩ := e
    have hq : h.q = h'.q := Prod.ext (Prod.ext e1 e2) e3
    refine Subtype.ext (unique M ?_ ?_)
    · rw [← hj₁, ← hj₁, e4, hq]
    · rw [← hj₂, ← hj₂, e5, hq]
  let G : {t : Idx β A₀ a₀ // hsq t.1.1 ⊆ D} × ((Fin 3 × Option Bool) × (SI N × SI N)) →
      ENNReal := fun p ↦
    c * (ENNReal.ofReal (1024 * (A₀ ^ 2 / a₀ ^ 2)) * ENNReal.ofReal (((2 : ℝ) ^ p.1.1.1.1.1) ^ 2))
  calc _ ≤ ∑' h : {h : Dart N x Y // hsq h.q.1.1.1.1 ⊆ D}, G (φ h) := by
        refine tsum_le_tsum fun h ↦ (hf h.1).trans ?_
        refine mul_le_mul_right ?_ c
        exact beta_sq_le hA ha M.ha' M.hβ Y (mem_T₁ h.1 M)
    _ ≤ ∑' p, G p := tsum_comp_le_tsum_of_injective hφ G
    _ = ∑' t : {t : Idx β A₀ a₀ // hsq t.1.1 ⊆ D}, nT N * (c * (ENNReal.ofReal (1024 *
        (A₀ ^ 2 / a₀ ^ 2)) * ENNReal.ofReal (((2 : ℝ) ^ t.1.1.1.1) ^ 2))) := by
        refine (tsum_prod (f := fun t c' ↦ G (t, c'))).trans ?_
        refine tsum_congr fun t ↦ ?_
        simp only [G]
        rw [tsum_fintype, Finset.sum_const, nsmul_eq_mul, Finset.card_univ, nT]
    _ = nT N *
        (c * (ENNReal.ofReal (1024 * (A₀ ^ 2 / a₀ ^ 2)) * ∑' t : {t : Idx β A₀ a₀ // hsq t.1.1 ⊆ D},
        ENNReal.ofReal (((2 : ℝ) ^ t.1.1.1.1) ^ 2))) := by
        rw [ENNReal.tsum_mul_left, ENNReal.tsum_mul_left, ENNReal.tsum_mul_left]
    _ ≤ nT N * (c * (ENNReal.ofReal (1024 * (A₀ ^ 2 / a₀ ^ 2)) * (maxLen * volume D))) := by
        gcongr
        exact tsum_sq_le hA.le D
    _ = _ := by ring

end Dart

end Dyadic

end Confinement
