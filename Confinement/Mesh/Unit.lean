/-
Copyright (c) 2026 Sergio Conti, Francesco Maggi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sergio Conti, Francesco Maggi
-/
import Confinement.Mesh.EdgeFrame

/-!
# The perturbation argument with uniform constants

[CM], Section 4.2. The cotangents of the angles are in a finite set `C`. In the coordinates of an
edge, with endpoints `(1, 0)`, `(-1, 0)`, the centers are `(0, r)` and `(0, -r')` with `r`, `r'` in
`C`. We obtain the statements of `Mesh/Perturb.lean` with constants which depend only on `C`, for
all positions of the edge.
-/

open Set Metric
open scoped RealInnerProductSpace

namespace Confinement

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)

/-- Constants for finitely many cases. -/
lemma exists_unif {ι : Type*} {S : Set ι} (hS : S.Finite) {P : ι → ℝ → ℝ → Prop}
    (mono : ∀ s K η K' η', P s K η → K ≤ K' → η' ≤ η → P s K' η')
    (h : ∀ s ∈ S, ∃ K η : ℝ, 0 < K ∧ 0 < η ∧ P s K η) :
    ∃ K η : ℝ, 0 < K ∧ 0 < η ∧ ∀ s ∈ S, P s K η := by
  induction S, hS using Set.Finite.induction_on with
  | empty => exact ⟨1, 1, one_pos, one_pos, fun s hs ↦ absurd hs (notMem_empty s)⟩
  | @insert a S _ _ ih =>
    obtain ⟨K, η, hK, hη, H⟩ := ih fun s hs ↦ h s (mem_insert_of_mem _ hs)
    obtain ⟨K', η', hK', hη', H'⟩ := h a (mem_insert _ _)
    refine ⟨max K K', min η η', lt_max_of_lt_left hK, lt_min hη hη', fun s hs ↦ ?_⟩
    rcases mem_insert_iff.1 hs with rfl | hs
    · exact mono _ _ _ _ _ H' (le_max_right _ _) (min_le_right _ _)
    · exact mono _ _ _ _ _ (H s hs) (le_max_left _ _) (min_le_left _ _)

/-! ### The center -/

/-- The vertices of the triangle on the positive side. -/
noncomputable def tv (α β : ℝ) : Fin 3 → ℝ² := ![!₂[1, 0], !₂[-1, 0], apex α β]

lemma indep_tv {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) :
    LinearIndependent ℝ ![tv α β 1 - tv α β 0, tv α β 2 - tv α β 0] := by
  rw [LinearIndependent.pair_iff]
  intro s t h
  have hy : 0 < 2 / (α + β) := by positivity
  have h0 := congrFun (congrArg WithLp.ofLp h) 0
  have h1 := congrFun (congrArg WithLp.ofLp h) 1
  have e1 : t * (2 / (α + β)) = 0 := by simpa [tv, apex] using h1
  have ht : t = 0 := (mul_eq_zero.1 e1).resolve_right hy.ne'
  subst ht
  have e0 : s * (-1 - 1) = 0 := by simpa [tv, apex] using h0
  exact ⟨by linarith, rfl⟩

/-- The weights of the circumcenter are not negative. -/
lemma weights_nonneg {α β r : ℝ} (hα : 0 < α) (hβ : 0 < β) (hr : 0 < r)
    (h : α * β + r * (α + β) = 1) {w : Fin 3 → ℝ} (hw : ∑ i, w i = 1)
    (hc : ∑ i, w i • tv α β i = !₂[0, r]) : ∀ i, 0 ≤ w i := by
  have h0 := congrFun (congrArg WithLp.ofLp hc) 0
  have h1 := congrFun (congrArg WithLp.ofLp hc) 1
  rw [Fin.sum_univ_three] at hw
  have e1 : w 2 * (2 / (α + β)) = r := by simpa [tv, apex, Fin.sum_univ_three] using h1
  have e0 : w 0 + -w 1 + w 2 * (1 - α * (2 / (α + β))) = 0 := by
    simpa [tv, apex, Fin.sum_univ_three] using h0
  have hs : 0 < α + β := by positivity
  have k2 : w 2 = r * (α + β) / 2 := by
    field_simp at e1
    linarith
  have k3 : w 0 - w 1 + w 2 - α * r = 0 := by
    rw [← e1]
    linarith
  have p1 := mul_pos hα hβ
  have p2 := mul_pos hr hα
  have p3 := mul_pos hr hβ
  intro i
  fin_cases i
  · change 0 ≤ w 0
    nlinarith
  · change 0 ≤ w 1
    nlinarith
  · change 0 ≤ w 2
    rw [k2]
    positivity

/-- **The center, with uniform constants.** -/
theorem unit_center {C : Set ℝ} (hC : C.Finite) (hC0 : ∀ r ∈ C, 0 < r) :
    ∃ K η : ℝ, 0 < K ∧ 0 < η ∧ ∀ α ∈ C, ∀ β ∈ C, ∀ r ∈ C, α * β + r * (α + β) = 1 →
      ∀ (m : ℝ²) (L : ℝ² ≃ₗᵢ[ℝ] ℝ²) (F : Fin 3 → ℝ) (V : Fin 3 → ℝ²) (ε : ℝ), ε < η →
      (∀ i, |F i| ≤ ε) → (∀ i, ‖V i - (m + L (tv α β i))‖ ≤ ε) → ∃ (G : ℝ) (Z : ℝ²),
        IsCenter (fun i ↦ m + L (tv α β i)) F V (m + L !₂[0, r]) G Z ∧
        |G - √(1 + r ^ 2)| ≤ K * ε ∧ ‖Z - (m + L !₂[0, r])‖ ≤ K * ε := by
  have U := exists_unif (S := {p : ℝ × ℝ × ℝ | p ∈ C ×ˢ C ×ˢ C ∧
      p.1 * p.2.1 + p.2.2 * (p.1 + p.2.1) = 1}) ((hC.prod (hC.prod hC)).subset fun p hp ↦ hp.1)
      (P := fun p K η ↦ ∀ (m : ℝ²) (L : ℝ² ≃ₗᵢ[ℝ] ℝ²) (F : Fin 3 → ℝ) (V : Fin 3 → ℝ²)
      (ε : ℝ), ε < η → (∀ i, |F i| ≤ ε) → (∀ i, ‖V i - (m + L (tv p.1 p.2.1 i))‖ ≤ ε) →
      ∃ (G : ℝ) (Z : ℝ²), IsCenter (fun i ↦ m + L (tv p.1 p.2.1 i)) F V (m + L !₂[0, p.2.2]) G Z ∧
      |G - √(1 + p.2.2 ^ 2)| ≤ K * ε ∧ ‖Z - (m + L !₂[0, p.2.2])‖ ≤ K * ε)
      (fun p K η K' η' h hK hη m L F V ε hε hF hV ↦ by
      obtain ⟨G, Z, h1, h2, h3⟩ := h m L F V ε (hε.trans_le hη) hF hV
      have hε0 : 0 ≤ ε := (abs_nonneg _).trans (hF 0)
      have h4 : K * ε ≤ K' * ε := by gcongr
      exact ⟨G, Z, h1, h2.trans h4, h3.trans h4⟩)
  refine Exists.elim (U ?_) ?_
  rotate_left
  · rintro K ⟨η, hK, hη, H⟩
    exact ⟨K, η, hK, hη, fun α hα β hβ r hr h ↦ H (α, β, r) ⟨⟨hα, hβ, hr⟩, h⟩⟩
  rintro ⟨α, β, r⟩ ⟨⟨hα, hβ, hr⟩, h⟩
  replace hα := hC0 _ hα
  replace hβ := hC0 _ hβ
  replace hr := hC0 _ hr
  dsimp only at hα hβ hr h ⊢
  obtain ⟨-, -, c0, c1, c2⟩ := cc_coord hα hβ h
  have hR : 1 ≤ √(1 + r ^ 2) := Real.one_le_sqrt.2 (by nlinarith)
  obtain ⟨K, ρ, η, hK, hρ, hη, H⟩ := exists_center (q := tv α β) (c := !₂[0, r])
    (R := √(1 + r ^ 2)) (by linarith)
    (fun i ↦ by fin_cases i; exacts [c0, c1, c2]) (indep_tv hα hβ)
  refine ⟨K, min η (1 / (1 + K)), hK, by positivity, fun m L F V ε hε hF hV ↦ ?_⟩
  obtain ⟨hε1, hε2⟩ := lt_min_iff.1 hε
  rw [lt_div_iff₀ (by positivity)] at hε2
  have hε0 : 0 ≤ ε := (abs_nonneg _).trans (hF 0)
  have hback : ∀ W, m + L (L.symm (W - m)) = W := fun W ↦ by
    rw [L.apply_symm_apply, add_sub_cancel]
  have hdist : ∀ W w, ‖L.symm (W - m) - w‖ = ‖W - (m + L w)‖ := fun W w ↦ by
    rw [← L.norm_map, map_sub, L.apply_symm_apply, sub_sub]
  obtain ⟨G, Z, h1, h2, h3, -⟩ := H F (fun i ↦ L.symm (V i - m)) ε hε1 hF
    fun i ↦ (hdist _ _).trans_le (hV i)
  refine ⟨G, m + L Z, ⟨fun i ↦ ?_, fun w hw hc ↦ ?_⟩, h2, ?_⟩
  · have := (linked_map L m).2 (h1 i)
    rwa [hback] at this
  · have e1 : ∑ i, w i • tv α β i = !₂[0, r] := by
      have e2 := pos_sum 1 m L hw (tv α β)
      simp only [pos, one_smul] at e2
      rw [e2] at hc
      exact L.injective (add_left_cancel hc)
    have h0 := weights_nonneg hα hβ hr h hw e1
    have h4 : ∑ i, w i * F i ≤ ∑ i, w i * ε :=
      Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left (abs_le.1 (hF i)).2 (h0 i)
    rw [← Finset.sum_mul, hw, one_mul] at h4
    have h5 := (abs_le.1 h2).1
    linarith
  · rwa [add_sub_add_left_eq_sub, ← map_sub, L.norm_map]

/-! ### The nodes -/

/-- **The nodes, with uniform constants.** -/
theorem unit_node {C : Set ℝ} (hC : C.Finite) (hC0 : ∀ r ∈ C, 0 < r) :
    ∃ K η : ℝ, 0 < K ∧ 0 < η ∧ ∀ ρ : Bool → ℝ, (∀ σ, ρ σ ∈ C) → ∀ (m : ℝ²) (L : ℝ² ≃ₗᵢ[ℝ] ℝ²)
      (F : Bool ⊕ Bool → ℝ) (V : Bool ⊕ Bool → ℝ²) (ε : ℝ), ε < η → (∀ i, |F i - nbG ρ i| ≤ ε) →
      (∀ i, ‖V i - (m + L (nb ρ i))‖ ≤ ε) →
      ∃ (w : Bool → ℝ) (G : ℝ) (Z : Bool → ℝ²), (∀ σ, 0 < w σ ∧ w σ < ρ σ) ∧
        IsNode ρ m L F V (K * ε) w G Z ∧ ∀ (w' : Bool → ℝ) (G' : ℝ) (Z' : Bool → ℝ²),
          IsNode ρ m L F V η w' G' Z' → w' = w ∧ G' = G ∧ Z' = Z := by
  refine exists_unif (S := {ρ : Bool → ℝ | ∀ σ, ρ σ ∈ C}) (Set.Finite.pi' fun _ ↦ hC)
    (P := fun ρ K η ↦ ∀ (m : ℝ²) (L : ℝ² ≃ₗᵢ[ℝ] ℝ²)
      (F : Bool ⊕ Bool → ℝ) (V : Bool ⊕ Bool → ℝ²) (ε : ℝ), ε < η → (∀ i, |F i - nbG ρ i| ≤ ε) →
      (∀ i, ‖V i - (m + L (nb ρ i))‖ ≤ ε) →
      ∃ (w : Bool → ℝ) (G : ℝ) (Z : Bool → ℝ²), (∀ σ, 0 < w σ ∧ w σ < ρ σ) ∧
        IsNode ρ m L F V (K * ε) w G Z ∧ ∀ (w' : Bool → ℝ) (G' : ℝ) (Z' : Bool → ℝ²),
          IsNode ρ m L F V η w' G' Z' → w' = w ∧ G' = G ∧ Z' = Z)
    (fun ρ K η K' η' h hK hη m L F V ε hε hF hV ↦ ?_)
    fun ρ hρ ↦ exists_node_pos fun σ ↦ hC0 _ (hρ σ)
  obtain ⟨w, G, Z, h1, h2, h3⟩ := h m L F V ε (hε.trans_le hη) hF hV
  have hε0 : 0 ≤ ε := (abs_nonneg _).trans (hF (.inl true))
  exact ⟨w, G, Z, h1, ⟨h2.1, h2.2.mono (by gcongr)⟩,
    fun w' G' Z' h ↦ h3 w' G' Z' ⟨h.1, h.2.mono hη⟩⟩

/-! ### The affine pairs -/

/-- A linear map with given values on two independent vectors. -/
lemma exists_lin {a b : ℝ²} (h : LinearIndependent ℝ ![a, b]) (s t : ℝ) (v w : ℝ²) :
    ∃ (g : ℝ² →L[ℝ] ℝ) (A : ℝ² →L[ℝ] ℝ²), g a = s ∧ g b = t ∧ A a = v ∧ A b = w := by
  have key : ∀ s t : ℝ, ∃ g : ℝ² →L[ℝ] ℝ, g a = s ∧ g b = t := fun s t ↦ by
    obtain ⟨p, h1, h2⟩ := exists_vec h s t
    exact ⟨InnerProductSpace.toDual ℝ ℝ² p, h1, h2⟩
  obtain ⟨g, g1, g2⟩ := key s t
  obtain ⟨A₁, a1, a2⟩ := key (v 0) (w 0)
  obtain ⟨A₂, b1, b2⟩ := key (v 1) (w 1)
  refine ⟨g, A₁.smulRight (EuclideanSpace.single 0 1) + A₂.smulRight (EuclideanSpace.single 1 1),
    g1, g2, ?_, ?_⟩
  · ext i
    fin_cases i <;> simp [a1, b1]
  · ext i
    fin_cases i <;> simp [a2, b2]

/-- The affine pairs on a small triangle with vertices close to `P₀`. The normalized values at the
vertices are close to the heights `h₀` and the vectors `z₀`. Then the linear parts are bounded,
close to those of the reference triangle, and the pair is exact if the vertices are linked. -/
def AffNear (P₀ z₀ : Fin 3 → ℝ²) (h₀ : Fin 3 → ℝ) (K η : ℝ) : Prop :=
  ∃ (g₀ : ℝ² →L[ℝ] ℝ) (A₀ : ℝ² →L[ℝ] ℝ²), ‖g₀‖ ≤ K ∧ ‖A₀‖ ≤ K ∧
    (∀ k, g₀ (P₀ k - P₀ 0) = h₀ k - h₀ 0) ∧
    ∀ (m : ℝ²) (L : ℝ² ≃ₗᵢ[ℝ] ℝ²) (P : Fin 3 → ℝ²) (f : Fin 3 → ℝ) (v : Fin 3 → ℝ²) (ε : ℝ), ε < η →
      (∀ k, ‖P k - P₀ k‖ ≤ ε) → (∀ k, |f k - h₀ k| ≤ ε) → (∀ k, ‖v k - (m + L (z₀ k))‖ ≤ ε) →
      ∃ (g : ℝ² →L[ℝ] ℝ) (A : ℝ² →L[ℝ] ℝ²), (∀ k, g (P k - P 0) = f k - f 0) ∧
        (∀ k, A (P k - P 0) = L.symm (v k - v 0)) ∧ ‖g - g₀‖ ≤ K * ε ∧ ‖A - A₀‖ ≤ K * ε ∧
        ((∀ i j, Linked (m + L (P i)) (f i) (v i) (m + L (P j)) (f j) (v j)) →
          ∀ d, ⟪A d, d⟫ = g d ^ 2)

lemma exists_affNear {P₀ : Fin 3 → ℝ²} (h : LinearIndependent ℝ ![P₀ 1 - P₀ 0, P₀ 2 - P₀ 0])
    (z₀ : Fin 3 → ℝ²) (h₀ : Fin 3 → ℝ) : ∃ K η : ℝ, 0 < K ∧ 0 < η ∧ AffNear P₀ z₀ h₀ K η := by
  obtain ⟨g₀, A₀, g1, g2, a1, a2⟩ :=
    exists_lin h (h₀ 1 - h₀ 0) (h₀ 2 - h₀ 0) (z₀ 1 - z₀ 0) (z₀ 2 - z₀ 0)
  obtain ⟨K, η, hK, hη, H⟩ := exists_affine h g₀ A₀
  refine ⟨2 * K + ‖g₀‖ + ‖A₀‖, η / 2, by positivity, by positivity, g₀, A₀, ?_, ?_, fun k ↦ ?_,
    fun m L P f v ε hε hP hf hv ↦ ?_⟩
  · linarith [norm_nonneg A₀]
  · linarith [norm_nonneg g₀]
  · fin_cases k
    exacts [by simp, g1, g2]
  have hε0 : 0 ≤ ε := (abs_nonneg _).trans (hf 0)
  have e1 : ∀ k, ‖P k - P 0 - (P₀ k - P₀ 0)‖ ≤ 2 * ε := fun k ↦ by
    rw [sub_sub_sub_comm]
    exact (norm_sub_le _ _).trans (by linarith [hP k, hP 0])
  have e2 : ∀ k, |f k - f 0 - (h₀ k - h₀ 0)| ≤ 2 * ε := fun k ↦ by
    rw [sub_sub_sub_comm]
    exact (abs_sub _ _).trans (by linarith [hf k, hf 0])
  have e3 : ∀ k, ‖L.symm (v k - v 0) - (z₀ k - z₀ 0)‖ ≤ 2 * ε := fun k ↦ by
    rw [← L.norm_map, map_sub, L.apply_symm_apply, map_sub,
      show v k - v 0 - (L (z₀ k) - L (z₀ 0)) =
        (v k - (m + L (z₀ k))) - (v 0 - (m + L (z₀ 0))) by abel]
    exact (norm_sub_le _ _).trans (by linarith [hv k, hv 0])
  obtain ⟨-, g, A, h1, h2, h3, h4, h5, h6, h7⟩ := H (P 1 - P 0) (P 2 - P 0) (f 1 - f 0) (f 2 - f 0)
    (L.symm (v 1 - v 0)) (L.symm (v 2 - v 0)) (2 * ε) (by linarith) (e1 1) (e1 2)
    (by rw [g1]; exact e2 1) (by rw [g2]; exact e2 2) (by rw [a1]; exact e3 1)
    (by rw [a2]; exact e3 2)
  have hb1 : K * (2 * ε) ≤ (2 * K + ‖g₀‖ + ‖A₀‖) * ε := by
    have : 0 ≤ (‖g₀‖ + ‖A₀‖) * ε := by positivity
    linarith
  refine ⟨g, A, fun k ↦ ?_, fun k ↦ ?_, h5.trans hb1, h6.trans hb1, fun l ↦ h7 ?_ ?_ ?_⟩
  · fin_cases k
    exacts [by simp, h1, h2]
  · fin_cases k
    exacts [by simp, h3, h4]
  all_goals rw [← L.inner_map_map]
  · have := l 0 1
    rwa [Linked, add_sub_add_left_eq_sub, ← map_sub, ← L.apply_symm_apply (v 1 - v 0)] at this
  · have := l 0 2
    rwa [Linked, add_sub_add_left_eq_sub, ← map_sub, ← L.apply_symm_apply (v 2 - v 0)] at this
  · have := l 1 2
    rw [← map_sub, sub_sub_sub_cancel_right, sub_sub_sub_cancel_right, sub_sub_sub_cancel_right,
      L.apply_symm_apply]
    rwa [Linked, add_sub_add_left_eq_sub, ← map_sub] at this

/-- The triangles at an edge are not degenerate. -/
lemma indep_face {ρ w : Bool → ℝ} (h : ∀ σ, 0 < w σ ∧ w σ < ρ σ) (σ : Bool) (o : Option Bool) :
    LinearIndependent ℝ ![face uE (uM w) (uC ρ) σ o 1 - face uE (uM w) (uC ρ) σ o 0,
      face uE (uM w) (uC ρ) σ o 2 - face uE (uM w) (uC ρ) σ o 0] := by
  rw [LinearIndependent.pair_iff]
  intro s t e
  have e0 := congrFun (congrArg WithLp.ofLp e) 0
  have e1 := congrFun (congrArg WithLp.ofLp e) 1
  have key : ∀ (b : Bool) (c d : ℝ), s * (0 - bs b) + t * (0 - bs b) = 0 →
      s * (c - 0) + t * (d - 0) = 0 → c ≠ d → s = 0 ∧ t = 0 := fun b c d h1 h2 h3 ↦ by
    have h4 : s + t = 0 := by linear_combination -bs b * h1 - (s + t) * bs_sq b
    have h5 : s = 0 := (mul_eq_zero.1
      (by linear_combination h2 - d * h4 : s * (c - d) = 0)).resolve_right (sub_ne_zero.2 h3)
    exact ⟨h5, by linarith⟩
  rcases o with _ | b
  · refine key σ (bs true * w true) (bs false * w false) e0 e1 ?_
    have := h true
    have := h false
    simp only [bs, ite_true, Bool.false_eq_true, ite_false]
    linarith
  · refine key b (bs σ * w σ) (bs σ * ρ σ) e0 e1 fun h1 ↦ ?_
    have h2 : w σ = ρ σ := by linear_combination bs σ * h1 - (w σ - ρ σ) * bs_sq σ
    exact (h σ).2.ne h2

/-- **The affine pairs on the small triangles, with uniform constants.** -/
theorem unit_affine {C : Set ℝ} (hC : C.Finite) (hC0 : ∀ r ∈ C, 0 < r) :
    ∃ K η : ℝ, 0 < K ∧ 0 < η ∧ ∀ ρ : Bool → ℝ, (∀ σ, ρ σ ∈ C) → ∀ σ o,
      AffNear (face uE (uM (uW ρ)) (uC ρ) σ o) (face uE (fun _ ↦ 0) (uC ρ) σ o)
        (face (fun _ ↦ 0) (fun _ ↦ 1) (uR ρ) σ o) K η := by
  obtain ⟨K, η, hK, hη, H⟩ := exists_unif (S := {ρ : Bool → ℝ | ∀ σ, ρ σ ∈ C} ×ˢ
      (univ : Set (Bool × Option Bool))) ((Set.Finite.pi' fun _ ↦ hC).prod finite_univ)
    (P := fun p ↦ AffNear (face uE (uM (uW p.1)) (uC p.1) p.2.1 p.2.2)
      (face uE (fun _ ↦ 0) (uC p.1) p.2.1 p.2.2)
      (face (fun _ ↦ 0) (fun _ ↦ 1) (uR p.1) p.2.1 p.2.2))
    (fun p K η K' η' h hK hη ↦ by
      obtain ⟨g₀, A₀, k1, k2, k3, h⟩ := h
      refine ⟨g₀, A₀, k1.trans hK, k2.trans hK, k3, fun m L P f v ε hε e1 e2 e3 ↦ ?_⟩
      obtain ⟨g, A, h1, h2, h3, h4, h5⟩ := h m L P f v ε (hε.trans_le hη) e1 e2 e3
      have hε0 : 0 ≤ ε := (abs_nonneg _).trans (e2 0)
      have h8 : K * ε ≤ K' * ε := by gcongr
      exact ⟨g, A, h1, h2, h3.trans h8, h4.trans h8, h5⟩)
    (fun p hp ↦ exists_affNear (indep_face (fun σ ↦ ⟨uW_pos (fun σ ↦ hC0 _ (hp.1 σ)) σ,
      uW_lt (fun σ ↦ hC0 _ (hp.1 σ)) σ⟩) _ _) _ _)
  exact ⟨K, η, hK, hη, fun ρ hρ σ o ↦ H (ρ, σ, o) ⟨hρ, mem_univ _⟩⟩

end Confinement
