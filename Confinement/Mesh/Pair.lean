/-
Copyright (c) 2026 Sergio Conti, Francesco Maggi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sergio Conti, Francesco Maggi
-/
import Confinement.Mesh.Affine
import Confinement.Mesh.Faces

/-!
# The piecewise affine pair

[CM], Section 4.2. The affine interpolation `(G, Z)` of the values at the vertices, the centers and
the nodes is exact on each affine triangle, and it is close to the given pair, with the bounds
(4.2).
-/

open Set Metric Topology
open scoped RealInnerProductSpace

namespace Confinement

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)

namespace Dyadic

variable {β : ℝ² → ℝ} {A₀ a₀ : ℝ} {F : ℝ² → ℝ} {V : ℝ² → ℝ²}

/-- The values at the centers and at the nodes. -/
structure Values (F : ℝ² → ℝ) (V : ℝ² → ℝ²) (β : ℝ² → ℝ) (A₀ a₀ : ℝ) where
  /-- the centers -/
  C : Cens F V β A₀ a₀
  /-- the coordinates of the nodes -/
  Y : Coord β A₀ a₀
  /-- the scalar at the nodes -/
  nG : Ed β A₀ a₀ → ℝ
  /-- the vector at the nodes -/
  nZ : Ed β A₀ a₀ → ℝ²

/-- The values are close to the reference, with error `ε`, and the nodes are unique with tolerance
`η`. -/
structure Values.Near (W : Values F V β A₀ a₀) (ε η : ℝ) : Prop where
  four_F : ∀ p i, |fourF W.C p i - nbG (rh p) i| ≤ ε
  four_V : ∀ p i, ‖fourV W.C p i - (edgeM (eA p) (eB p) + edgeL (eA p) (eB p) (nb (rh p) i))‖ ≤ ε
  node : ∀ p, IsNd W.C p ε (W.Y.wh p) (fun σ ↦ W.nG (sd σ p)) fun σ ↦ W.nZ (sd σ p)
  unique : ∀ p (w' G' : Bool → ℝ) (Z' : Bool → ℝ²), IsNd W.C p η w' G' Z' →
    w' = W.Y.wh p ∧ (G' = fun σ ↦ W.nG (sd σ p)) ∧ Z' = fun σ ↦ W.nZ (sd σ p)

/-- The values of the scalar at the vertices of an affine triangle. -/
noncomputable def Values.vG (W : Values F V β A₀ a₀) (q : Fc β A₀ a₀) : Fin 3 → ℝ :=
  vals F W.nG W.C.G q

/-- The values of the vector field at the vertices of an affine triangle. -/
noncomputable def Values.vZ (W : Values F V β A₀ a₀) (q : Fc β A₀ a₀) : Fin 3 → ℝ² :=
  vals V W.nZ W.C.Z q

lemma vals_tag {E : Type*} (f : ℝ² → E) (n : Ed β A₀ a₀ → E) (c : Idx β A₀ a₀ → E)
    (q : Fc β A₀ a₀) (k : Fin 3) : vals f n c q k = vtOf (fun s ↦ f (ep s q.1))
      (fun σ ↦ n (sd σ q.1)) (fun σ ↦ c (sd σ q.1).1) (ftag (side q.1) q.2 k) :=
  face_tag _ _ _ _ _ _

lemma Coord.S_tag (Y : Coord β A₀ a₀) (q : Fc β A₀ a₀) (k : Fin 3) : Y.S q k =
    vtOf (fun s ↦ ep s q.1) (fun σ ↦ Y.nd (sd σ q.1)) (fun σ ↦ cc (T β A₀ a₀ (sd σ q.1).1))
      (ftag (side q.1) q.2 k) := vals_tag _ _ _ _ _

lemma isNd_opp (hA : 0 < A₀) (ha : 0 < a₀) (ha' : a₀ < 1 / 2)
    (hβ : ∀ z w, |β z - β w| ≤ A₀ * ‖z - w‖) (C : Cens F V β A₀ a₀) (p : Ed β A₀ a₀) (ε : ℝ)
    (w G : Bool → ℝ) (Z : Bool → ℝ²) : IsNd C (opp p) ε w G Z ↔ IsNd C p ε w G Z := by
  obtain ⟨h1, h2⟩ := (opp_spec hA ha ha' hβ p).ends
  have h3 : rh (opp p) = rh p := funext fun σ ↦ by rw [rh, rh, sd_opp hA ha ha' hβ]
  have h4 : nei (opp p) = nei p := by simp only [nei, ep, h1, h2, sd_opp hA ha ha' hβ]
  have h5 : nbF C (opp p) = nbF C p := by simp only [nbF, ep, h1, h2, sd_opp hA ha ha' hβ]
  have h6 : nbV C (opp p) = nbV C p := by simp only [nbV, ep, h1, h2, sd_opp hA ha ha' hβ]
  have h7 : fourF C (opp p) = fourF C p := funext fun i ↦ by rw [fourF, fourF, h1, h2, h4, h5]
  have h8 : fourV C (opp p) = fourV C p := funext fun i ↦ by rw [fourV, fourV, h1, h2, h4, h5, h6]
  rw [IsNd, IsNd, h1, h2, h3, h7, h8]

/-- **All values.** -/
theorem exists_values : ∃ K η : ℝ,
    1 ≤ K ∧ 0 < η ∧ ∀ (δ Cδ a₀ : ℝ) (F : ℝ² → ℝ) (V : ℝ² → ℝ²) (R : Region), Good δ Cδ a₀ F V R →
    K * err δ a₀ < η → ∃ W : Values F V R.β R.A a₀, W.Near (K * err δ a₀) η := by
  obtain ⟨K, η, hK, hη, H⟩ := exists_nodes
  refine ⟨K, η, hK, hη, fun δ Cδ a₀ F V R h herr ↦ ?_⟩
  have he0 : 0 ≤ err δ a₀ := by
    have := h.δ_nonneg
    have := h.a_pos
    rw [err]
    positivity
  have hle : err δ a₀ ≤ K * err δ a₀ := le_mul_of_one_le_left he0 hK
  obtain ⟨⟨C⟩, H⟩ := H δ Cδ a₀ F V R h (by linarith)
  choose h1 h2 w G Z h3 h4 h5 using H C
  have hopp := isNd_opp h.adm.A_pos h.a_pos h.a_lt h.adm.β_lip C
  have key : ∀ σ p, w (sd σ p) = w p ∧ G (sd σ p) = G p ∧ Z (sd σ p) = Z p := fun σ p ↦ by
    rw [sd]
    split_ifs
    · exact ⟨rfl, rfl, rfl⟩
    · exact h5 p _ _ _ (((hopp p _ _ _ _).1 (h4 (opp p))).mono herr.le)
  have hs := side_sd h.adm.A_pos h.a_pos h.a_lt h.adm.β_lip
  let W : Values F V R.β R.A a₀ := ⟨C, ⟨fun p ↦ w p (side p), fun p ↦ (h3 p _).1,
    fun p ↦ (h3 p _).2.trans_eq (rh_side p)⟩, fun p ↦ G p (side p), fun p ↦ Z p (side p)⟩
  have e1 : ∀ p, W.Y.wh p = w p := fun p ↦ funext fun σ ↦ by
    change w (sd σ p) (side (sd σ p)) = _
    rw [hs, (key σ p).1]
  have e2 : ∀ p, (fun σ ↦ W.nG (sd σ p)) = G p := fun p ↦ funext fun σ ↦ by
    change G (sd σ p) (side (sd σ p)) = _
    rw [hs, (key σ p).2.1]
  have e3 : ∀ p, (fun σ ↦ W.nZ (sd σ p)) = Z p := fun p ↦ funext fun σ ↦ by
    change Z (sd σ p) (side (sd σ p)) = _
    rw [hs, (key σ p).2.2]
  refine ⟨W, h1, h2, fun p ↦ ?_, fun p ↦ ?_⟩
  · rw [e1, e2, e3]
    exact h4 p
  · rw [e1, e2, e3]
    exact h5 p

/-- The vertices of the affine triangle for the reference pair, in the coordinates of the edge. -/
noncomputable def uf (q : Fc β A₀ a₀) : Fin 3 → ℝ² :=
  face uE (uM (uW (rh q.1))) (uC (rh q.1)) (side q.1) q.2

/-- The heights at these vertices for the reference pair. -/
noncomputable def uh (q : Fc β A₀ a₀) : Fin 3 → ℝ :=
  face (fun _ ↦ 0) (fun _ ↦ 1) (uR (rh q.1)) (side q.1) q.2

/-- The linear parts of the pair on an affine triangle, in normalized coordinates: they are bounded,
close to those of the reference pair, and exact. -/
structure Parts (W : Values F V β A₀ a₀) (q : Fc β A₀ a₀) (K ε : ℝ) (g₀ g : ℝ² →L[ℝ] ℝ)
    (A : ℝ² →L[ℝ] ℝ²) : Prop where
  ref : ∀ k, g₀ (uf q k - uf q 0) = uh q k - uh q 0
  norm_g : ‖g‖ ≤ K
  norm_A : ‖A‖ ≤ K
  near : ‖g - g₀‖ ≤ ε
  exact : ∀ d, ⟪A d, d⟫ = g d ^ 2
  val_G : ∀ k, W.vG q k = W.vG q 0 +
    (eframe F V β (eA q.1) (eB q.1)).gOf (edgeL (eA q.1) (eB q.1)) g (W.Y.S q k - W.Y.S q 0)
  val_Z : ∀ k, W.vZ q k = W.vZ q 0 +
    (eframe F V β (eA q.1) (eB q.1)).AOf (edgeL (eA q.1) (eB q.1)) g A (W.Y.S q k - W.Y.S q 0)

/-- **The affine parts.** -/
theorem exists_parts : ∃ K η : ℝ, 0 < K ∧ 0 < η ∧ ∀ (δ Cδ a₀ : ℝ) (F : ℝ² → ℝ) (V : ℝ² → ℝ²)
    (R : Region), Good δ Cδ a₀ F V R → ∀ (W : Values F V R.β R.A a₀) (ε η' : ℝ),
    ε < η → W.Near ε η' → ∀ q, ∃ g₀ g A, Parts W q K (K * ε) g₀ g A := by
  obtain ⟨K, η, hK, hη, H⟩ := unit_affine cots_finite cots_pos
  refine ⟨K + K * η, η, by positivity, hη, fun δ Cδ a₀ F V R h W ε η' hε hW q ↦ ?_⟩
  have hA := h.adm.A_pos
  have ha := h.a_pos
  have ha' := h.a_lt
  have hβ := h.adm.β_lip
  obtain ⟨p, o⟩ := q
  obtain ⟨g₀, A₀, b1, b2, r1, H⟩ := H (rh p) (fun σ ↦ eC_mem _) (side p) o
  have hl := edgeH_pos (atEdge p).facts.1
  have hS := W.Y.S_coord hA ha ha' hβ (p, o)
  set a := eframe F V R.β (eA p) (eB p) with haf
  have hD : 0 < R.β (eA p) := (vertex_near h.adm h.δ_nonneg ha h.a_le' (atEdge p) 0).1
  have al0 : a.l ≠ 0 := hl.ne'
  have aD0 : a.D ≠ 0 := hD.ne'
  set m := edgeM (eA p) (eB p) with hm
  set L := edgeL (eA p) (eB p) with hL
  have inv : ∀ y, a.l⁻¹ • epos (eA p) (eB p) y = m + L y := fun y ↦ inv_smul_pos hl.ne' _ _ _
  obtain ⟨g', n1, n2, n3⟩ := hW.node p
  have hF := hW.four_F p
  have hV := hW.four_V p
  have hε0 : 0 ≤ ε := (abs_nonneg _).trans (hF (.inl true))
  -- the normalized values at the three vertices
  have hf : ∀ k, a.S (W.Y.S (p, o) k) (W.vG (p, o) k) = face (fun s ↦ fourF W.C p (.inl s))
      (fun _ ↦ g') (fun σ ↦ fourF W.C p (.inr σ)) (side p) o k := fun k ↦ by
    rw [Coord.S_tag, Values.vG, vals_tag, face_tag]
    generalize ftag (side p) o k = x
    rcases x with s | σ | σ
    · rfl
    · rw [← n1 σ, ← W.Y.nd_sd hA ha ha' hβ]
      rfl
    · rfl
  have hv : ∀ k, a.T (W.Y.S (p, o) k) (W.vG (p, o) k) (W.vZ (p, o) k) =
      face (fun s ↦ fourV W.C p (.inl s)) (fun σ ↦ a.T (epos (eA p) (eB p) (uM (W.Y.wh p) σ))
        (W.nG (sd σ p)) (W.nZ (sd σ p))) (fun σ ↦ fourV W.C p (.inr σ)) (side p) o k := fun k ↦ by
    rw [Coord.S_tag, Values.vG, Values.vZ, vals_tag, vals_tag, face_tag]
    generalize ftag (side p) o k = x
    rcases x with s | σ | σ
    · rfl
    · exact congrArg (fun z ↦ a.T z (W.nG (sd σ p)) (W.nZ (sd σ p))) (W.Y.nd_sd hA ha ha' hβ σ p)
    · rfl
  -- the links between the endpoints and the centers
  have hEC : ∀ s σ, Linked (m + L (nb (rh p) (.inl s))) (fourF W.C p (.inl s))
      (fourV W.C p (.inl s)) (m + L (nb (rh p) (.inr σ))) (fourF W.C p (.inr σ))
      (fourV W.C p (.inr σ)) := fun s σ ↦ by
    rw [← inv, ← inv, ← nei_coord hA ha ha' hβ, ← nei_coord hA ha ha' hβ]
    refine (a.linked_iff al0 aD0).2 ?_
    obtain ⟨i, hi⟩ : ∃ i, ep s (sd σ p) = T R.β R.A a₀ (sd σ p).1 i := by
      rw [ep, eA_eq, eB_eq]
      split_ifs
      exacts [⟨_, rfl⟩, ⟨_, rfl⟩]
    have h1 := (W.C.spec (sd σ p).1).1 i
    rw [Function.comp_apply, Function.comp_apply, ← hi, ep_sd hA ha ha' hβ] at h1
    exact h1
  have hlk := n2.face hEC (side p) o
  obtain ⟨g, A, g1, a1, c1, c2, ex⟩ := H m L (face uE (uM (W.Y.wh p)) (uC (rh p)) (side p) o)
    (fun k ↦ a.S (W.Y.S (p, o) k) (W.vG (p, o) k))
    (fun k ↦ a.T (W.Y.S (p, o) k) (W.vG (p, o) k) (W.vZ (p, o) k)) ε hε
    (face_rel (r := fun x y : ℝ² ↦ ‖x - y‖ ≤ ε) (fun s ↦ by rwa [sub_self, norm_zero])
      (fun σ ↦ by
        refine (vec_norm_le _).trans ?_
        have e0 : (uM (W.Y.wh p) σ - uM (uW (rh p)) σ) 0 = 0 := by simp [uM]
        have e1 : (uM (W.Y.wh p) σ - uM (uW (rh p)) σ) 1 =
            bs σ * (W.Y.wh p σ - uW (rh p) σ) := by
          simp [uM]
          ring
        rw [e0, e1, abs_zero, zero_add, abs_mul, bs_abs, one_mul]
        exact n3.w_near σ) (fun s ↦ by rwa [sub_self, norm_zero]) _ _)
    (fun k ↦ by
      rw [hf]
      exact face_rel (r := fun x y : ℝ ↦ |x - y| ≤ ε) (fun s ↦ hF (.inl s)) (fun σ ↦ n3.G_near)
        (fun σ ↦ hF (.inr σ)) _ _ k)
    (fun k ↦ by
      rw [hv]
      exact face_rel (r := fun x y : ℝ² ↦ ‖x - (m + L y)‖ ≤ ε) (fun s ↦ hV (.inl s))
        (fun σ ↦ by
          rw [map_zero, add_zero]
          exact n3.Z_near σ) (fun σ ↦ hV (.inr σ)) _ _ k)
  have b3 : K * ε ≤ K * η := by gcongr
  have b4 : K * ε ≤ (K + K * η) * ε := by
    have : 0 ≤ K * η * ε := by positivity
    linarith
  have hval := fun k ↦ a.of_values al0 aD0 L (q := W.Y.S (p, o) 0) (q' := W.Y.S (p, o) k)
    (v := W.vZ (p, o) 0) (v' := W.vZ (p, o) k) (f := W.vG (p, o) 0) (f' := W.vG (p, o) k)
    (by rw [hS, hS]; exact pos_sub _ _ _ _ _) (g1 k) (a1 k)
  refine ⟨g₀, g, A, r1, ?_, ?_, c1.trans b4, ex fun i j ↦ ?_, fun k ↦ (hval k).1,
    fun k ↦ (hval k).2⟩
  · calc ‖g‖ = ‖g₀ + (g - g₀)‖ := by rw [add_sub_cancel]
      _ ≤ ‖g₀‖ + ‖g - g₀‖ := norm_add_le _ _
      _ ≤ K + K * η := add_le_add b1 (c1.trans b3)
  · calc ‖A‖ = ‖A₀ + (A - A₀)‖ := by rw [add_sub_cancel]
      _ ≤ ‖A₀‖ + ‖A - A₀‖ := norm_add_le _ _
      _ ≤ K + K * η := add_le_add b2 (c2.trans b3)
  · have := hlk i j
    rw [hf, hf, hv, hv, face_map (fun z ↦ m + L z), face_map (fun z ↦ m + L z)]
    exact this

end Dyadic

end Confinement
