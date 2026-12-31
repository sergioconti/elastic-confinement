/-
Copyright (c) 2026 Sergio Conti, Francesco Maggi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sergio Conti, Francesco Maggi
-/
import Confinement.Mesh.Edges
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.MeasureTheory.Measure.Haar.OfBasis

/-!
# The sums over the triangulation

[CM], Section 4.3, equation (3.7). As `P(Ω) = a₀⁻² A² |Ω|` and `a₀ β / A` is comparable to the side
of the square, all sums there follow from one estimate: the sum over all triangles of the area of
their squares is bounded by a constant times the area. The number of sites and of dual edges in one
triangle is bounded. The set `D` is `Ω`, or a period cell.
-/

open Set MeasureTheory

namespace Confinement

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)

namespace Dyadic

/-- The half-open square. -/
def hsq (c : ℤ × (Fin 2 → ℤ)) : Set ℝ² := {z | pos c.1 z = c.2}

lemma hsq_eq (c : ℤ × (Fin 2 → ℤ)) : hsq c = (WithLp.ofLp : ℝ² → Fin 2 → ℝ) ⁻¹'
    (univ.pi fun i ↦ Ico (c.2 i * (2 : ℝ) ^ c.1) ((c.2 i + 1) * (2 : ℝ) ^ c.1)) := by
  have h : (0 : ℝ) < 2 ^ c.1 := by positivity
  ext z
  simp only [hsq, mem_ofPred_eq, funext_iff, pos, Int.floor_eq_iff, mem_preimage, mem_univ_pi,
    mem_Ico, le_div_iff₀ h, div_lt_iff₀ h]

lemma measurableSet_hsq (c : ℤ × (Fin 2 → ℤ)) : MeasurableSet (hsq c) := by
  rw [hsq_eq]
  exact (PiLp.volume_preserving_ofLp (Fin 2)).measurable
    (MeasurableSet.univ_pi fun _ ↦ measurableSet_Ico)

lemma volume_hsq (c : ℤ × (Fin 2 → ℤ)) : volume (hsq c) = ENNReal.ofReal (((2 : ℝ) ^ c.1) ^ 2) := by
  have h : (0 : ℝ) < 2 ^ c.1 := by positivity
  rw [hsq_eq, (PiLp.volume_preserving_ofLp (Fin 2)).measure_preimage
    (MeasurableSet.univ_pi fun _ ↦ measurableSet_Ico).nullMeasurableSet, Real.volume_pi_Ico,
    Fin.prod_univ_two, ← ENNReal.ofReal_mul (by nlinarith)]
  congr 1
  ring

variable {β : ℝ² → ℝ} {A₀ a₀ : ℝ}

lemma disjoint_hsq (hA : 0 ≤ A₀) {c c' : ℤ × (Fin 2 → ℤ)} (h : Cell β A₀ a₀ c)
    (h' : Cell β A₀ a₀ c') (hne : c ≠ c') : Disjoint (hsq c) (hsq c') := by
  rw [Set.disjoint_left]
  intro z hz hz'
  have e : pos c.1 z = c.2 := hz
  have e' : pos c'.1 z = c'.2 := hz'
  rw [Cell, ← e, par_pos] at h
  rw [Cell, ← e', par_pos] at h'
  have h1 : c.1 = c'.1 := add_right_cancel (Maxi.unique hA h h')
  exact hne (Prod.ext h1 (by rw [← e, ← e', h1]))

/-- The largest number of triangles in one square. -/
def maxLen : ℕ := max (max mesh0.length mesh1.length) (max mesh2.length mesh3.length)

lemma length_le (c : ℤ × (Fin 2 → ℤ)) : (cellMesh β A₀ a₀ c).length ≤ maxLen := by
  have h : ∀ r b, (meshOf r b).length ≤ maxLen := fun r b ↦ by
    cases r <;> cases b <;> simp [meshOf, maxLen]
  exact h _ _

/-- **The sum of the areas.** -/
theorem tsum_sq_le (hA : 0 ≤ A₀) (D : Set ℝ²) : ∑' t : {t : Idx β A₀ a₀ // hsq t.1.1 ⊆ D},
    ENNReal.ofReal (((2 : ℝ) ^ t.1.1.1.1) ^ 2) ≤ maxLen * volume D := by
  set K := {c : {c : ℤ × (Fin 2 → ℤ) // Cell β A₀ a₀ c} // hsq c.1 ⊆ D} with hK
  -- the sum over the squares
  have h1 : ∑' c : K, volume (hsq c.1.1) ≤ volume D := by
    rw [← measure_iUnion (fun c c' hne ↦ disjoint_hsq hA c.1.2
      c'.1.2 fun e ↦ hne (Subtype.ext (Subtype.ext e))) fun c ↦ measurableSet_hsq _]
    exact measure_mono (iUnion_subset fun c ↦ c.2)
  let f : (Σ c : K, Fin (cellMesh β A₀ a₀ c.1.1).length) → ENNReal := fun u ↦ volume (hsq u.1.1.1)
  let g : {t : Idx β A₀ a₀ // hsq t.1.1 ⊆ D} → Σ c : K, Fin (cellMesh β A₀ a₀ c.1.1).length :=
    fun t ↦ ⟨⟨t.1.1, t.2⟩, t.1.2⟩
  have hg : Function.Injective g := by
    rintro ⟨⟨c, k⟩, h⟩ ⟨⟨c', k'⟩, h'⟩ e
    obtain ⟨e1, e2⟩ := Sigma.mk.inj_iff.1 e
    have e3 : c = c' := congrArg Subtype.val e1
    subst e3
    have e4 : k = k' := eq_of_heq e2
    subst e4
    rfl
  calc _ = ∑' t : {t : Idx β A₀ a₀ // hsq t.1.1 ⊆ D}, f (g t) := by
        refine tsum_congr fun t ↦ ?_
        exact (volume_hsq _).symm
    _ ≤ ∑' u, f u := _root_.tsum_comp_le_tsum_of_injective hg f
    _ = ∑' c : K, ((cellMesh β A₀ a₀ c.1.1).length : ENNReal) * volume (hsq c.1.1) := by
        rw [_root_.tsum_sigma']
        refine tsum_congr fun c ↦ ?_
        rw [tsum_fintype]
        change ∑ _b : Fin (cellMesh β A₀ a₀ c.1.1).length, volume (hsq c.1.1) = _
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    _ ≤ ∑' c : K, (maxLen : ENNReal) * volume (hsq c.1.1) := by
        refine _root_.tsum_le_tsum fun c ↦ ?_
        gcongr
        exact length_le _
    _ ≤ maxLen * volume D := by
        rw [ENNReal.tsum_mul_left]
        gcongr

/-- **[CM], (3.7).** The sum of `D²`, where `D` is the value of `β` at any point of the triangle. -/
theorem tsum_beta_le (hA : 0 < A₀) (ha : 0 < a₀)
    (ha' : a₀ < 1 / 2) (hβ : ∀ z w, |β z - β w| ≤ A₀ * ‖z - w‖)
    (D : Set ℝ²) (ζ : Idx β A₀ a₀ → ℝ²) (hζ : ∀ t, ζ t ∈ tri (T β A₀ a₀ t)) :
    ∑' t : {t : Idx β A₀ a₀ // hsq t.1.1 ⊆ D}, ENNReal.ofReal (β (ζ t) ^ 2) ≤
    ENNReal.ofReal (64 * (A₀ ^ 2 / a₀ ^ 2)) * (maxLen * volume D) := by
  calc _ ≤ ∑' t : {t : Idx β A₀ a₀ // hsq t.1.1 ⊆ D},
        ENNReal.ofReal (64 * (A₀ ^ 2 / a₀ ^ 2)) * ENNReal.ofReal (((2 : ℝ) ^ t.1.1.1.1) ^ 2) := by
        refine _root_.tsum_le_tsum fun t ↦ ?_
        rw [← ENNReal.ofReal_mul (by positivity)]
        refine ENNReal.ofReal_le_ofReal ?_
        obtain ⟨h1, h2⟩ := size_T hA.le ha.le hβ t.1 (hζ t)
        have h3 : 0 < (2 : ℝ) ^ t.1.1.1.1 := by positivity
        obtain ⟨s, hs⟩ : ∃ s, s = (2 : ℝ) ^ t.1.1.1.1 := ⟨_, rfl⟩
        rw [← hs] at h1 h2 h3 ⊢
        have h4 : a₀ * β (ζ t) ≤ 8 * (s * A₀) := by
          have : a₀ * (s * A₀) ≤ 1 / 2 * (s * A₀) := by gcongr
          linarith
        have h5 : 0 ≤ a₀ * β (ζ t) := le_trans (by positivity) h1
        have h6 := pow_le_pow_left₀ h5 h4 2
        rw [show 64 * (A₀ ^ 2 / a₀ ^ 2) * s ^ 2 = (8 * (s * A₀)) ^ 2 / a₀ ^ 2 by ring,
          le_div_iff₀ (by positivity)]
        linarith [mul_pow a₀ (β (ζ t)) 2]
    _ ≤ _ := by
        rw [ENNReal.tsum_mul_left]
        gcongr
        exact tsum_sq_le hA.le D

end Dyadic

end Confinement
