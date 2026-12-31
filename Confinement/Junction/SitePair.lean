/-
Copyright (c) 2026 Sergio Conti, Francesco Maggi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sergio Conti, Francesco Maggi
-/
import Confinement.Junction.Main

/-!
# The pairs of the sites in the junction frame

[CM], Section 7.1. Outside of the teeth the strip of an edge is the affine pair of one of the two
sites. We compute this pair in the junction frame. The result depends only on the site and on the
triangle, and not on the edge.
-/

open Set Metric
open scoped RealInnerProductSpace

namespace Confinement

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)

open GFrame (J inner_two)
open Lift

lemma Aff.G_zero_eq (γ : Aff) (y : ℝ²) : γ.G 0 y = γ.g y := by rw [Aff.G, zero_add]
lemma Aff.V_zero_eq (γ : Aff) (y : ℝ²) : γ.V 0 0 y = γ.v y := by
  rw [Aff.V, mul_zero, zero_smul, add_zero, zero_add]

/-- If a pair is `β` in the gauge `γ`, then its values in the given units are those of `β` in these
units. -/
lemma Aff.unit_of {γ β : Aff} {l h u : ℝ} (hl : 0 < l) (hh : 0 < h) (hu : 0 < u)
    (H : h ^ 2 = l * u) {g₀ : ℝ} {v₀ y : ℝ²} (h1 : γ.G (h * g₀) (l • y) = (γ.comp β).g (l • y))
    (h2 : γ.V (h * g₀) (u • v₀) (l • y) = (γ.comp β).v (l • y)) :
    g₀ = (β.unit l h u).g y ∧ v₀ = (β.unit l h u).v y := by
  obtain ⟨c1, c2⟩ := Aff.comp_eq γ β 0 0 (l • y)
  obtain ⟨u1, u2⟩ := β.unit_eq hl hh hu H 0 0 y
  rw [mul_zero, Aff.G_zero_eq, Aff.G_zero_eq] at u1
  rw [mul_zero, smul_zero, Aff.V_zero_eq, Aff.V_zero_eq] at u2
  rw [Aff.G_zero_eq, Aff.G_zero_eq] at c1
  rw [Aff.V_zero_eq, Aff.G_zero_eq, Aff.V_zero_eq] at c2
  rw [c1, Aff.G, Aff.G, add_left_inj, u1] at h1
  have e := mul_left_cancel₀ hh.ne' h1
  refine ⟨e, ?_⟩
  rw [c2, Aff.V, Aff.V, u1, ← e, u2, add_left_inj, add_left_inj] at h2
  exact smul_right_injective _ hu.ne' h2

namespace Dyadic.Dart

variable {a₀ κ K B : ℝ} {F : ℝ² → ℝ} {V : ℝ² → ℝ²} {R : Region} {N : ℕ} {x : Key × ℕ → ℝ}
  {Y : Coord R.β R.A a₀} {G : ℝ² → ℝ} {Z : ℝ² → ℝ²} {g : Fc R.β R.A a₀ → ℝ²}
  {A : Fc R.β R.A a₀ → ℝ² →L[ℝ] ℝ²}

/-- The pair of the first site of `h` in the junction frame of the triangle of `h₀`, in the units of
the junction. -/
noncomputable def sAff (K : ℝ) (F : ℝ² → ℝ) (V : ℝ² → ℝ²) (g : Fc R.β R.A a₀ → ℝ²)
    (r : ℝ) (P : Dart N x Y → ℝ²) (s : Dart N x Y → ℝ) (Λ H U : ℝ) (h₀ h : Dart N x Y) : Aff :=
  (SiteJet.rel r (h₀.ja K F V s) (h.ja K F V s) (h₀.z + P h₀) (h₀.val F g (h₀.z + P h₀))
    (g h₀.q)).unit Λ H U

variable (M : MeshOK κ K N x Y) (S : ScalarOK B a₀ F R Y G g) {r : ℝ} {P : Dart N x Y → ℝ²}
  {m s : Dart N x Y → ℝ}

include S in
/-- The pair of a site on the side `ν` of the edge `e`, in the gauge of the junction. -/
theorem site_pair (hZ : ∀ q, ∀ z ∈ tri (Y.S q), Z z = V (Y.S q 0) + A q (z - Y.S q 0))
  (hA : ∀ q d, ⟪A q d, d⟫ = ⟪g q, d⟫ ^ 2) {h₀ e h h' : Dart N x Y} {ν : ℝ} (H : Side M e h ν)
  (T : Tri h₀ h) {b : SiteJet} (hj : h'.ja K F V s = b) (z : ℝ²) :
    let γ := b.aff r (e.cut m) (e.val F g (e.cut m)) (e.valZ V A (e.cut m))
        (slp M g e + (ν * jmp M g e) • J e.dir) (rtm M g A e - ν * jmp M g e * ⟪slp M g e, e.dir⟫)
    let β := (pr K F V g A r P s h₀ h₀).comp (SiteJet.rel r (h₀.ja K F V s) (h'.ja K F V s)
        (h₀.z + P h₀) (h₀.val F g (h₀.z + P h₀)) (g h₀.q))
    γ.g (e.cut m + z - e.cut m) = β.g (e.cut m + z - (h₀.z + P h₀)) ∧
    γ.v (e.cut m + z - e.cut m) = β.v (e.cut m + z - (h₀.z + P h₀)) := by
  intro γ β
  obtain ⟨c1, c2, c3, c4⟩ := crease M S hZ hA H
  have q1 : h.q = h₀.q := by rcases T with rfl | rfl | rfl <;> rfl
  have e1 : ∀ O, h.val F g O = h₀.val F g O := fun O ↦ by rw [val, val, q1]
  have e2 : ∀ O, h.valZ V A O = h₀.valZ V A O := fun O ↦ by rw [valZ, valZ, q1]
  have e3 : h.rot g A = h₀.rot g A := by rw [rot, rot, q1]
  have k1 : e.val F g (e.cut m) = h₀.val F g (e.cut m) := by rw [← e1]; exact (c3 (m e)).symm
  have k2 : e.valZ V A (e.cut m) = h₀.valZ V A (e.cut m) := by rw [← e2]; exact (c4 (m e)).symm
  have key : γ.at (h₀.z + P h₀ - e.cut m) = β := by
    change (b.aff r _ _ _ _ _).at _ = (pr K F V g A r P s h₀ h₀).comp _
    rw [pr, ← SiteJet.aff_comp, ← c1, ← c2, SiteJet.aff_at, add_sub_cancel, hj, k1, k2, q1, e3,
      ← val_add, ← valZ_add hA, add_sub_cancel]
  obtain ⟨a1, a2⟩ := γ.at_eq (h₀.z + P h₀ - e.cut m) 0 0 (e.cut m + z - (h₀.z + P h₀))
  rw [key,
    show h₀.z + P h₀ - e.cut m + (e.cut m + z - (h₀.z + P h₀)) = e.cut m + z - e.cut m by abel]
    at a1 a2
  rw [Aff.G_zero_eq, Aff.G_zero_eq] at a1
  rw [Aff.V_zero_eq, Aff.V_zero_eq] at a2
  exact ⟨a1.symm, a2.symm⟩

include S in
/-- **The strip outside of the teeth**, in the junction frame. The numbers `Jg`, `Jv` are the values
of the strip at the point `X`; the assumptions `hg`, `hv` are the conclusion of `junction_frame`. -/
theorem out_pair (hZ : ∀ q, ∀ z ∈ tri (Y.S q), Z z = V (Y.S q 0) + A q (z - Y.S q 0))
    (hA : ∀ q d, ⟪A q d, d⟫ = ⟪g q, d⟫ ^ 2) {h₀ e h h' : Dart N x Y} {ν : ℝ} (hS : Side M e h ν)
    (T : Tri h₀ h) (hD : 0 < R.β e.s₁) {Λ H U : ℝ} (hΛ : 0 < Λ) (hH : 0 < H) (hU : 0 < U)
    (hu : H ^ 2 = Λ * U) {g' : ℝ² → ℝ} {v' : ℝ² → ℝ²} {X : ℝ²} {Jg : ℝ} {Jv : ℝ²}
    (hg : phG (gam M F V g A r m s e) e.dir (e.cut m) ‖e.vec‖ (R.β e.s₁) g' (h₀.z + P h₀ + Λ • X) =
    (pr K F V g A r P s h₀ h₀).G (H * Jg) (Λ • X))
    (hv : phV (gam M F V g A r m s e) e.dir (e.cut m) ‖e.vec‖ (R.β e.s₁) g' v'
    (h₀.z + P h₀ + Λ • X) = (pr K F V g A r P s h₀ h₀).V (H * Jg) (U • Jv) (Λ • X))
    {y : ℝ²} (hy : y = ‖e.vec‖⁻¹ • fr e.dir (h₀.z + P h₀ + Λ • X - e.cut m))
    (h : h'.ja K F V s = e.ja K F V s ∧ g' y = ν * dd M g r e * y 1 ∧
    v' y = !₂[0, dd M g r e ^ 2 * y 1] ∨ h'.ja K F V s = e.nxt.ja K F V s ∧ g' y = gR (dd M g r e)
    ((nums M F V g r m s e).p 0) ((nums M F V g r m s e).p 1) (nums M F V g r m s e).c
    (ν * y 1) (y 0) (y 1) ∧ v' y = !₂[vR₁ (dd M g r e) ((nums M F V g r m s e).p 0)
    ((nums M F V g r m s e).p 1) (nums M F V g r m s e).ω ((nums M F V g r m s e).b 0) (ν * y 1)
    (y 0) (y 1), vR₂ (dd M g r e) ((nums M F V g r m s e).p 0) ((nums M F V g r m s e).p 1)
    (nums M F V g r m s e).ω ((nums M F V g r m s e).b 1) (ν * y 1) (y 0) (y 1)]) :
    Jg = (sAff K F V g r P s Λ H U h₀ h').g X ∧ Jv = (sAff K F V g r P s Λ H U h₀ h').v X := by
  obtain ⟨v0, v1, v2⟩ := e.dir_spec M
  obtain ⟨z, hz⟩ : ∃ z, z = h₀.z + P h₀ + Λ • X - e.cut m := ⟨_, rfl⟩
  have ez : h₀.z + P h₀ + Λ • X = e.cut m + z := by rw [hz]; abel
  have eX : e.cut m + z - (h₀.z + P h₀) = Λ • X := by rw [← ez]; abel
  rw [phG, ← hy] at hg
  rw [phV, ← hy] at hv
  refine Aff.unit_of hΛ hH hU hu (hg.symm.trans ?_) (hv.symm.trans ?_) <;> rw [ez] <;> rw [ez] at hy
  · rcases h with ⟨hj, h1, h2⟩ | ⟨hj, h1, h2⟩
    · obtain ⟨p1, p2⟩ := site_pair (r := r) (P := P) (m := m) M S hZ hA hS T hj z
      obtain ⟨q1, q2⟩ := edge_left (a := e.ja K F V s) (r := r) (C := e.cut m)
          (g := slp M g e) (t := e.dir) (G := e.val F g (e.cut m))
          (Z := e.valZ V A (e.cut m)) (ω := rtm M g A e) (δ := jmp M g e) hS.sq v0 hD (e.cut m + z)
      rw [eX] at p1
      rw [← p1, ← q1, h1, phG, ← hy]
      rfl
    · obtain ⟨p1, p2⟩ := site_pair (r := r) (P := P) (m := m) M S hZ hA hS T hj z
      obtain ⟨q1, q2⟩ :=
        edge_right (a := e.ja K F V s) (b := e.nxt.ja K F V s) (r := r) (C := e.cut m)
          (g := slp M g e) (t := e.dir) (G := e.val F g (e.cut m)) (Z := e.valZ V A (e.cut m)) (ω :=
          rtm M g A e) (δ := jmp M g e) v1 hS.sq v0 hD (E := nums M F V g r m s e) rfl (e.cut m + z)
      rw [eX] at p1
      rw [← p1, ← q1, h1, phG, ← hy]
      rfl
  · rcases h with ⟨hj, h1, h2⟩ | ⟨hj, h1, h2⟩
    · obtain ⟨p1, p2⟩ := site_pair (r := r) (P := P) (m := m) M S hZ hA hS T hj z
      obtain ⟨q1, q2⟩ := edge_left (a := e.ja K F V s) (r := r) (C := e.cut m)
          (g := slp M g e) (t := e.dir) (G := e.val F g (e.cut m))
          (Z := e.valZ V A (e.cut m)) (ω := rtm M g A e) (δ := jmp M g e) hS.sq v0 hD (e.cut m + z)
      rw [eX] at p2
      rw [← p2, ← q2, h1, h2, phV, ← hy]
      rfl
    · obtain ⟨p1, p2⟩ := site_pair (r := r) (P := P) (m := m) M S hZ hA hS T hj z
      obtain ⟨q1, q2⟩ :=
        edge_right (a := e.ja K F V s) (b := e.nxt.ja K F V s) (r := r) (C := e.cut m)
          (g := slp M g e) (t := e.dir) (G := e.val F g (e.cut m)) (Z := e.valZ V A (e.cut m)) (ω :=
          rtm M g A e) (δ := jmp M g e) v1 hS.sq v0 hD (E := nums M F V g r m s e) rfl (e.cut m + z)
      rw [eX] at p2
      rw [← p2, ← q2, h1, h2, phV, ← hy]
      rfl

end Dyadic.Dart

end Confinement
