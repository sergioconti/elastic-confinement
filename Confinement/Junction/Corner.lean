/-
Copyright (c) 2026 Sergio Conti, Francesco Maggi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sergio Conti, Francesco Maggi
-/
import Confinement.Junction.Uniform

/-!
# The triangles of the mesh as references, and the corners

[CM], Section 7.1. We rescale the junction so that the half teeth have size close to one, and show
that the triangles of the mesh give admissible references. `Jt.agree` is used for the corners, where
the strips of both sides continue the affine pair of the site (`End.lean`).
-/

open Set Metric Filter Topology
open scoped RealInnerProductSpace ContDiff NNReal

namespace Confinement

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)

open GFrame (J inner_two)

/-! ### Change of the unit -/

namespace Jn

/-- The parameters if the unit of length is multiplied by `s`. -/
noncomputable def sc (s : ℝ) (ϑ : P) : P :=
  (ϑ.1, ϑ.2.1, (ϑ.2.2.1.1, s⁻¹ * ϑ.2.2.1.2), (ϑ.2.2.2.1, s⁻¹ • ϑ.2.2.2.2))

lemma sc_le {s : ℝ} (hs : 0 < s) (ϑ : P) : ‖sc s ϑ‖ ≤ max 1 s⁻¹ * ‖ϑ‖ := by
  have m1 : 1 ≤ max 1 s⁻¹ := le_max_left _ _
  have m2 : s⁻¹ ≤ max 1 s⁻¹ := le_max_right _ _
  have k : ∀ {E : Type} [NormedAddCommGroup E] (x : E), ‖x‖ ≤ ‖ϑ‖ → ‖x‖ ≤ max 1 s⁻¹ * ‖ϑ‖ :=
    fun x h ↦ h.trans (le_mul_of_one_le_left (norm_nonneg _) m1)
  have b1 := norm_fst_le ϑ
  have b2 := norm_snd_le ϑ
  have b3 := (norm_fst_le ϑ.2).trans b2
  have b4 := (norm_snd_le ϑ.2).trans b2
  have b5 := (norm_fst_le ϑ.2.2).trans b4
  have b6 := (norm_snd_le ϑ.2.2).trans b4
  have b7 := (norm_fst_le ϑ.2.2.1).trans b5
  have b8 := (norm_snd_le ϑ.2.2.1).trans b5
  have b9 := (norm_fst_le ϑ.2.2.2).trans b6
  have b10 := (norm_snd_le ϑ.2.2.2).trans b6
  have hi : ‖s⁻¹‖ = s⁻¹ := Real.norm_of_nonneg (inv_nonneg.2 hs.le)
  refine norm_prod_le_iff.2 ⟨k _ b1, norm_prod_le_iff.2
    ⟨k _ b3, norm_prod_le_iff.2 ⟨norm_prod_le_iff.2 ⟨k _ b7, ?_⟩, norm_prod_le_iff.2 ⟨k _ b9, ?_⟩⟩⟩⟩
  · change ‖s⁻¹ * ϑ.2.2.1.2‖ ≤ _
    rw [norm_mul, hi]
    gcongr
  · change ‖s⁻¹ • ϑ.2.2.2.2‖ ≤ _
    rw [norm_smul, hi]
    gcongr

lemma sc_eq {s : ℝ} (hs : 0 < s) (a σ : ℝ) (t A : ℝ²) (G' : Pc.Th × ℝ² → ℝ)
    (W : Pc.Th × ℝ² → ℝ²) (ϑ : P) (X : ℝ²) : loc a t ϑ (s • X) = loc (a / s) t (sc s ϑ) X ∧
    G a σ t A G' ϑ (s • X) = s * G (a / s) σ t (s⁻¹ • A) G' (sc s ϑ) X ∧
    V a σ t A G' W ϑ (s • X) = s • V (a / s) σ t (s⁻¹ • A) G' W (sc s ϑ) X := by
  have h0 := hs.ne'
  have e : loc a t ϑ (s • X) = loc (a / s) t (sc s ϑ) X := by
    simp only [loc, sc, fr_smul, smul_smul]
    congr 2
    rw [div_mul_eq_mul_div, inv_div, div_eq_mul_inv, mul_comm]
  have e0 : G₀ a σ t G' ϑ (s • X) = s * G₀ (a / s) σ t G' (sc s ϑ) X := by
    rw [G₀, G₀, e]
    simp only [sc]
    field_simp
  refine ⟨e, ?_, ?_⟩
  · rw [G, G, e0]
    simp only [Aff.G, Aff.g, aff, sc, real_inner_smul_right]
    field_simp
  · have eJ : J (s • X) = s • J X := by
      ext i
      fin_cases i <;> simp [J]
    rw [V, V, e0, e]
    simp only [Aff.V, Aff.v, aff, sc, real_inner_smul_right, eJ, smul_add, smul_smul]
    have e1 : a * (1 + ϑ.2.1.2.1) ^ 2 / (1 + ϑ.2.1.1) =
        s * (a / s * (1 + ϑ.2.1.2.1) ^ 2 / (1 + ϑ.2.1.1)) := by field_simp
    have e2 : s * s⁻¹ = 1 := mul_inv_cancel₀ h0
    rw [e1, e2]
    module

end Jn

namespace Jt

/-! ### The reference of a triangle -/

/-- A real number is close to an odd one. -/
lemma exists_odd {x : ℝ} (hx : 1 ≤ x) : ∃ n : ℕ, |x - (2 * n + 1)| ≤ 1 ∧ (n : ℝ) ≤ x := by
  have h0 : 0 ≤ x / 2 := by linarith
  have h1 := Nat.floor_le h0
  have h2 := Nat.lt_floor_add_one (x / 2)
  refine ⟨⌊x / 2⌋₊, ?_, by linarith⟩
  rw [abs_le]
  constructor <;> linarith

/-- The size of the teeth is close to the given one. -/
lemma exists_teeth {x ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1)
    (hx : 2 / ε ≤ x) : ∃ n : ℕ, |x / (2 * n + 1) - 1| ≤ ε ∧ (n : ℝ) ≤ x := by
  have h2 : 2 ≤ 2 / ε := by rw [le_div_iff₀ hε]; linarith
  have h3 := (div_le_iff₀ hε).1 hx
  obtain ⟨n, h, h'⟩ := exists_odd (x := x) (by linarith)
  have hn : (0 : ℝ) < 2 * n + 1 := by positivity
  refine ⟨n, ?_, h'⟩
  have e : x / (2 * n + 1) - 1 = (x - (2 * n + 1)) / (2 * n + 1) := by field_simp
  have := (abs_le.1 h).2
  rw [e, abs_div, abs_of_pos hn, div_le_iff₀ hn]
  nlinarith

/-- The reference of the triangle with corners `q i`, with circumcenter `O`. The unit of length is
`ℓ`, and `s` is the size of a half tooth in this unit. -/
noncomputable def yT (q : Fin 3 → ℝ²) (O : ℝ²) (ℓ s : ℝ) (n : Fin 3 → ℕ) (i : Fin 3) : YS :=
  (‖q (i + 1) - q i‖ / ((2 * n i + 1) * ℓ) / s, ‖q (i + 1) - q i‖⁻¹ • (q (i + 1) - q i),
    s⁻¹ • (6 * ℓ)⁻¹ • (q i - q 0), (2 / (ℓ * s)) • (q i - O))

/-- **The triangles are admissible references.** -/
theorem refOK_tri {q : Fin 3 → ℝ²} {O : ℝ²} {ℓ s g B ε ρ : ℝ} {n : Fin 3 → ℕ} (hℓ : 0 < ℓ)
    (hs : 0 < s) (hg : 0 < g) (hε : ε ≤ 1) (hO : ∀ i, ‖q i - O‖ = ρ) (hB : 2 * ρ ≤ B * (ℓ * s))
    (hq : ∀ i, q (i + 1) ≠ q i) (ht : ∀ i, g ≤ wd (‖q (i + 1) - q i‖⁻¹ • (q (i + 1) - q i))
    (‖q (i + 1 + 1) - q (i + 1)‖⁻¹ • (q (i + 1 + 1) - q (i + 1))))
    (hn : ∀ i, |‖q (i + 1) - q i‖ / ((2 * n i + 1) * ℓ) / s - 1| ≤ ε / 2) :
    RefOK g B ε n (yT q O ℓ s n) := by
  have L0 : ∀ i, 0 < ‖q (i + 1) - q i‖ := fun i ↦ norm_pos_iff.2 (sub_ne_zero.2 (hq i))
  have hp : 0 < ℓ * s := mul_pos hℓ hs
  have ρ0 : 0 ≤ ρ := hO 0 ▸ norm_nonneg _
  have e : ∀ i, ‖q (i + 1) - q i‖ • ‖q (i + 1) - q i‖⁻¹ • (q (i + 1) - q i) = q (i + 1) - q i :=
    fun i ↦ smul_inv_smul₀ (L0 i).ne' _
  have N0 : ∀ i, (0 : ℝ) < 2 * n i + 1 := fun i ↦ by positivity
  refine ⟨⟨hg, fun i ↦ ?_, fun i ↦ ?_, fun i ↦ ?_, ht⟩, fun i ↦ ?_, fun i ↦ ?_, fun i ↦ ?_,
    fun i ↦ ?_, fun i ↦ ?_, fun i ↦ ?_, fun i ↦ ?_⟩
  · simp only [yT]
    rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (L0 i).ne']
  · have := L0 i
    have := N0 i
    simp only [yT]
    positivity
  · have e1 : 2 * (2 * n i + 1) * (‖q (i + 1) - q i‖ / ((2 * n i + 1) * ℓ) / s) =
        2 / (ℓ * s) * ‖q (i + 1) - q i‖ := by
      have := (N0 i).ne'
      field_simp
    simp only [yT]
    rw [e1, mul_smul, e i]
    module
  · have := (abs_le.1 (hn i)).1
    simp only [yT]
    linarith
  · have := (abs_le.1 (hn i)).2
    simp only [yT]
    linarith
  · have h1 := abs_le.1 (hn i)
    have h2 := abs_le.1 (hn (i + 1))
    simp only [yT]
    rw [abs_le]
    constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]
  · have e1 : ‖q (i + 1) - q i‖ / ((2 * n i + 1) * ℓ) / s * (2 * (2 * n i + 1) / 12) =
        s⁻¹ * (6 * ℓ)⁻¹ * ‖q (i + 1) - q i‖ := by
      have := (N0 i).ne'
      field_simp
      ring
    simp only [yT]
    rw [e1, mul_smul, e i]
    module
  · have h1 : ⟪q (i + 1) - q i, q i - O⟫ = -(‖q (i + 1) - q i‖ ^ 2 / 2) := by
      have h2 := norm_add_sq_real (q (i + 1) - q i) (q i - O)
      rw [sub_add_sub_cancel, hO, hO] at h2
      linarith
    simp only [yT]
    rw [real_inner_smul_left, real_inner_smul_right, h1]
    have := (N0 i).ne'
    have := (L0 i).ne'
    field_simp
  · simp only [yT]
    have h1 : ‖q i - q 0‖ ≤ 2 * ρ := by
      have h2 := norm_sub_le (q i - O) (q 0 - O)
      rw [sub_sub_sub_cancel_right, hO, hO] at h2
      linarith
    rw [norm_smul, norm_smul, norm_inv, norm_inv, Real.norm_of_nonneg hs.le,
      Real.norm_of_nonneg (by positivity : 0 ≤ 6 * ℓ), ← mul_assoc, ← mul_inv,
      inv_mul_le_iff₀ (by positivity)]
    nlinarith
  · simp only [yT]
    rw [norm_smul, hO, Real.norm_of_nonneg (by positivity), div_mul_eq_mul_div, div_le_iff₀ hp]
    exact hB

/-! ### The corners -/

/-- Two functions which agree on a convex set with interior points agree to first order at all
points of its closure. -/
lemma agree {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {f f' : ℝ² → E}
    {S : Set ℝ²} {X : ℝ²} (hS : Convex ℝ S) (hi : (interior S).Nonempty)
    (hX : X ∈ closure S) (h : ∀ y ∈ S, f y = f' y) (hf : DifferentiableAt ℝ f X)
    (hf' : DifferentiableAt ℝ f' X) : f X = f' X ∧ fderiv ℝ f X = fderiv ℝ f' X := by
  have h0 : f X = f' X := by
    have : NeBot (𝓝[S] X) := mem_closure_iff_nhdsWithin_neBot.1 hX
    refine tendsto_nhds_unique (l := 𝓝[S] X) (hf.continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
        ?_
    exact (hf'.continuousAt.tendsto.mono_left nhdsWithin_le_nhds).congr'
      (eventually_nhdsWithin_of_forall fun y hy ↦ (h y hy).symm)
  have hu := uniqueDiffWithinAt_convex hS hi hX
  refine ⟨h0, ?_⟩
  rw [← hf.fderivWithin hu, ← hf'.fderivWithin hu]
  exact fderivWithin_congr h h0

/-- A convex set with interior points which has `X` in its closure. -/
def Wedge (X : ℝ²) (S : Set ℝ²) : Prop := Convex ℝ S ∧ (interior S).Nonempty ∧ X ∈ closure S

end Jt

end Confinement
