/-
Copyright (c) 2026 Sergio Conti, Francesco Maggi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sergio Conti, Francesco Maggi
-/
import Confinement.Junction.MeshJunction
import Confinement.Regions.Contact
import Confinement.Regions.OuterMesh

/-!
# The pairs in the original coordinates

[CM], Section 7.2, "Coverage and traces". All pairs are written as functions on the plane, without a
choice of a frame. `sG`, `sV` is the pair of a site in a triangle, `eG`, `eV` the pair with given
values in the units of an edge. Before the first ruling a strip is equal to the pair of the first
site, after the last ruling to the one of the second site, and at the rulings they agree to first
order (`strip_left`, `strip_right`).
-/

open Set Metric Filter Topology
open scoped RealInnerProductSpace

namespace Confinement

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)

open GFrame (J inner_two)

namespace Dyadic.Dart

variable {δ Cδ a₀ κ K B : ℝ} {F : ℝ² → ℝ} {V : ℝ² → ℝ²} {R : Region} {N : ℕ} {x : Key × ℕ → ℝ}
  {Y : Coord R.β R.A a₀} {G : ℝ² → ℝ} {Z : ℝ² → ℝ²} {g : Fc R.β R.A a₀ → ℝ²}
  {A : Fc R.β R.A a₀ → ℝ² →L[ℝ] ℝ²}

/-! ### The pair of a site -/

section

variable (K : ℝ) (F : ℝ² → ℝ) (V : ℝ² → ℝ²) (g : Fc R.β R.A a₀ → ℝ²)
  (A : Fc R.β R.A a₀ → ℝ² →L[ℝ] ℝ²) (r : ℝ) (s : Dart N x Y → ℝ)

/-- **The pair of the first site of `h`**, in the triangle of `h`. -/
noncomputable def sG (h : Dart N x Y) (z : ℝ²) : ℝ := (h.ja K F V s).fG r z (h.val F g z)
noncomputable def sV (h : Dart N x Y) (z : ℝ²) : ℝ² :=
  (h.ja K F V s).fZ r z (h.val F g z) (h.valZ V A z)

end

lemma dif_shift {g₀ : ℝ² → ℝ} {v₀ : ℝ² → ℝ²} (h1 : Differentiable ℝ g₀) (h2 : Differentiable ℝ v₀)
    (O z : ℝ²) : Jt.Dif (fun z ↦ g₀ (z - O)) (fun z ↦ v₀ (z - O)) z := by
  have e : Differentiable ℝ fun z : ℝ² ↦ z - O := differentiable_id.sub_const O
  have e1 := h1.comp e
  have e2 := h2.continuous.comp e.continuous
  exact ⟨e1 z, e2.continuousAt⟩

/-- It depends only on the site and on the triangle. -/
lemma site_congr {M : MeshOK κ K N x Y} {r ε : ℝ} {P : Dart N x Y → ℝ²}
    {m s : Dart N x Y → ℝ} (Ju : Junctions M F V G g r ε P m s) {h h' : Dart N x Y}
    (h1 : h.s₁ = h'.s₁) : h.ja K F V s = h'.ja K F V s := by
  change (sjet F V R _ h.s₁).rot (R.β h.s₁ ^ 2 * s h) =
    (sjet F V R _ h'.s₁).rot (R.β h'.s₁ ^ 2 * s h')
  rw [h1, Ju.site _ _ h1]

variable {r : ℝ} {m s : Dart N x Y → ℝ}

lemma sG_congr {h h' : Dart N x Y} (hq : h.q = h'.q) (hj : h.ja K F V s = h'.ja K F V s) :
    sG K F V g r s h = sG K F V g r s h' ∧ sV K F V g A r s h = sV K F V g A r s h' := by
  constructor
  · funext z
    rw [sG, sG, hj, val, val, hq]
  · funext z
    rw [sV, sV, hj, val, val, valZ, valZ, hq]

/-- The pair of a site is affine and exact. -/
lemma site_aff (hA : ∀ q d, ⟪A q d, d⟫ = ⟪g q, d⟫ ^ 2) (h : Dart N x Y) (O z : ℝ²) :
    sG K F V g r s h z = ((h.ja K F V s).aff r O (h.val F g O) (h.valZ V A O) (g h.q) (h.rot g A)).g
    (z - O) ∧ sV K F V g A r s h z =
    ((h.ja K F V s).aff r O (h.val F g O) (h.valZ V A O) (g h.q) (h.rot g A)).v (z - O) := by
  obtain ⟨h1, h2⟩ :=
    SiteJet.aff_eq r (h.ja K F V s) O (z - O) (g h.q) (h.valZ V A O) (h.val F g O) (h.rot g A)
  rw [← val_add, add_sub_cancel] at h1 h2
  rw [← valZ_add hA, add_sub_cancel] at h2
  exact ⟨h1, h2⟩

lemma site_diff (hA : ∀ q d, ⟪A q d, d⟫ = ⟪g q, d⟫ ^ 2) (h : Dart N x Y)
    (z : ℝ²) : Jt.Dif (sG K F V g r s h) (sV K F V g A r s h) z := by
  obtain ⟨d1, d2⟩ :=
    Aff.diff ((h.ja K F V s).aff r 0 (h.val F g 0) (h.valZ V A 0) (g h.q) (h.rot g A))
  rw [show sG K F V g r s h = fun z ↦ _ from funext fun z ↦ (site_aff hA h 0 z).1,
    show sV K F V g A r s h = fun z ↦ _ from funext fun z ↦ (site_aff hA h 0 z).2]
  exact dif_shift d1 d2 0 z

/-! ### The pairs in the units of an edge -/

section

variable (M : MeshOK κ K N x Y) (F : ℝ² → ℝ) (V : ℝ² → ℝ²) (g : Fc R.β R.A a₀ → ℝ²)
  (A : Fc R.β R.A a₀ → ℝ² →L[ℝ] ℝ²) (r : ℝ) (m s : Dart N x Y → ℝ)

/-- The pair with the values `g'`, `v'` in the units of the edge `e`. -/
noncomputable def eG (e : Dart N x Y) (g' : ℝ² → ℝ) (z : ℝ²) : ℝ :=
  phG (gam M F V g A r m s e) e.dir (e.cut m) ‖e.vec‖ (R.β e.s₁) g' z
noncomputable def eV (e : Dart N x Y) (g' : ℝ² → ℝ) (v' : ℝ² → ℝ²) (z : ℝ²) : ℝ² :=
  phV (gam M F V g A r m s e) e.dir (e.cut m) ‖e.vec‖ (R.β e.s₁) g' v' z

end

variable {M : MeshOK κ K N x Y}

lemma e_congr {e : Dart N x Y} {g₁ g₂ : ℝ² → ℝ} {v₁ v₂ : ℝ² → ℝ²} {z : ℝ²}
    (h1 : g₁ (eu m e z) = g₂ (eu m e z)) (h2 : v₁ (eu m e z) = v₂ (eu m e z)) :
    eG M F V g A r m s e g₁ z = eG M F V g A r m s e g₂ z ∧
    eV M F V g A r m s e g₁ v₁ z = eV M F V g A r m s e g₂ v₂ z := by
  simp only [eG, eV, phG, phV]
  rw [eu] at h1 h2
  rw [h1, h2]
  exact ⟨rfl, rfl⟩

lemma eu_diff (e : Dart N x Y) : Differentiable ℝ (eu m e) := by
  have h1 : Differentiable ℝ fun z : ℝ² ↦ Jn.frL e.dir (z - e.cut m) :=
    (Jn.frL e.dir).differentiable.comp (differentiable_id.sub_const _)
  exact h1.const_smul ‖e.vec‖⁻¹

/-- A change of gauge. -/
lemma _root_.Confinement.Aff.dif (γ : Aff) (O : ℝ²)
    {f : ℝ² → ℝ} {w : ℝ² → ℝ²} {z : ℝ²} (h : Jt.Dif f w z) :
    Jt.Dif (fun z ↦ γ.G (f z) (z - O)) (fun z ↦ γ.V (f z) (w z) (z - O)) z := by
  obtain ⟨d1, d2⟩ := Aff.diff γ
  obtain ⟨e1, e2⟩ := dif_shift d1 d2 O z
  exact ⟨h.1.add e1,
    (h.2.add ((continuousAt_const.mul h.1.continuousAt).smul continuousAt_const)).add e2⟩

lemma e_diff {e : Dart N x Y} {g' : ℝ² → ℝ} {v' : ℝ² → ℝ²} {z : ℝ²} (h : Jt.Dif g' v' (eu m e z)) :
    Jt.Dif (eG M F V g A r m s e g') (eV M F V g A r m s e g' v') z := by
  have d1 : DifferentiableAt ℝ (fun z ↦ g' (eu m e z)) z := h.1.comp z (eu_diff e z)
  have d2 : ContinuousAt (fun z ↦ v' (eu m e z)) z :=
    ContinuousAt.comp (f := eu m e) h.2 (eu_diff e z).continuousAt
  have d3 : Continuous (un e.dir) := (Jt.unL e.dir).continuous.congr fun x ↦ Jt.unL_apply _ _
  exact Aff.dif (gam M F V g A r m s e) (e.cut m) ⟨d1.const_mul (R.β e.s₁ * ‖e.vec‖),
    (d3.continuousAt.comp d2).const_smul (R.β e.s₁ ^ 2 * ‖e.vec‖)⟩

/-- **The values outside of the rulings** are those of the pairs of the sites. -/
theorem out_site (S : ScalarOK B a₀ F R Y G g)
    (hZ : ∀ q, ∀ z ∈ tri (Y.S q), Z z = V (Y.S q 0) + A q (z - Y.S q 0))
    (hA : ∀ q d, ⟪A q d, d⟫ = ⟪g q, d⟫ ^ 2) {e h h' : Dart N x Y} {ν : ℝ} (hS : Side M e h ν)
    (hD : 0 < R.β e.s₁) (hq : h'.q = h.q) {g' : ℝ² → ℝ} {v' : ℝ² → ℝ²} {z : ℝ²}
    (H : h'.ja K F V s = e.ja K F V s ∧ OutL M g r e ν g' v' (eu m e z) ∨
    h'.ja K F V s = e.nxt.ja K F V s ∧ OutR M F V g r m s e ν g' v' (eu m e z)) :
    eG M F V g A r m s e g' z = sG K F V g r s h' z ∧
    eV M F V g A r m s e g' v' z = sV K F V g A r s h' z := by
  obtain ⟨v0, v1, v2⟩ := e.dir_spec M
  obtain ⟨c1, c2, c3, c4⟩ := crease M S hZ hA hS
  have e1 : h'.val F g (e.cut m) = e.val F g (e.cut m) := by
    refine Eq.trans ?_ (c3 (m e))
    rw [val, val, hq]
    rfl
  have e2 : h'.valZ V A (e.cut m) = e.valZ V A (e.cut m) := by
    refine Eq.trans ?_ (c4 (m e))
    rw [valZ, valZ, hq]
    rfl
  have e3 : h'.rot g A = rtm M g A e - ν * jmp M g e * ⟪slp M g e, e.dir⟫ := by
    rw [← c2, rot, rot, hq]
  have e4 : g h'.q = slp M g e + (ν * jmp M g e) • J e.dir := by rw [hq, c1]
  obtain ⟨a1, a2⟩ := site_aff (r := r) (F := F) (V := V) (K := K) (s := s) hA h' (e.cut m) z
  rw [e1, e2, e3, e4] at a1 a2
  rw [a1, a2]
  rcases H with ⟨hj, h1, h2⟩ | ⟨hj, h1, h2⟩
  · obtain ⟨q1, q2⟩ := edge_left (a := e.ja K F V s) (r := r) (C := e.cut m)
        (g := slp M g e) (t := e.dir) (G := e.val F g (e.cut m))
        (Z := e.valZ V A (e.cut m)) (ω := rtm M g A e) (δ := jmp M g e) hS.sq v0 hD z
    rw [hj, ← q1, ← q2]
    exact e_congr h1 h2
  · obtain ⟨q1, q2⟩ :=
      edge_right (a := e.ja K F V s) (b := e.nxt.ja K F V s) (r := r) (C := e.cut m)
        (g := slp M g e) (t := e.dir) (G := e.val F g (e.cut m)) (Z := e.valZ V A (e.cut m))
        (ω := rtm M g A e) (δ := jmp M g e) v1 hS.sq v0 hD (E := nums M F V g r m s e) rfl z
    rw [hj, ← q1, ← q2]
    exact e_congr h1 h2

/-! ### The strips -/

lemma _root_.Confinement.Unit.W_eq (n : ℕ) (K₀ u : ℝ) :
    Unit.W K₀ u = (2 * n + 1) * Unit.w K₀ n u := by
  have : (0 : ℝ) < 2 * n + 1 := by positivity
  rw [Unit.W, Unit.w]
  field_simp

lemma fA_lin (e : Dart N x Y) (K₀ ν : ℝ) (z w : ℝ²) :
    fA M F V g r m s K₀ e ν z = ⟪nA M F V g r m s e ν, z - w⟫ + fA M F V g r m s K₀ e ν w := by
  rw [fA, fA, ← add_assoc, ← inner_add_right, sub_add_sub_cancel]

lemma fB_lin (e : Dart N x Y) (K₀ ν : ℝ) (z w : ℝ²) :
    fB M F V g r m s K₀ e ν z = ⟪nB M F V g r m s e ν, z - w⟫ + fB M F V g r m s K₀ e ν w := by
  simp only [fB]
  rw [← add_sub_assoc, ← inner_add_right, sub_add_sub_cancel]

section

variable (S : ScalarOK B a₀ F R Y G g)
  (hZ : ∀ q, ∀ z ∈ tri (Y.S q), Z z = V (Y.S q 0) + A q (z - Y.S q 0))
  (hA : ∀ q d, ⟪A q d, d⟫ = ⟪g q, d⟫ ^ 2) {e h h' : Dart N x Y} {ν : ℝ} (hS : Side M e h ν)
  (hD : 0 < R.β e.s₁) (hq : h'.q = h.q) {K₀ ζ Yk Cs : ℝ} {n : ℕ} {g' : ℝ² → ℝ} {v' : ℝ² → ℝ²}
  (H : HasSided M F V g r m s K₀ ζ n Yk Cs e ν g' v')

include H

lemma strip_diff {z : ℝ²} (h1 : |eu m e z 1| < Yk) :
    Jt.Dif (eG M F V g A r m s e g') (eV M F V g A r m s e g' v') z := by
  obtain ⟨P', F', V', Φ', St⟩ := H
  exact e_diff (St.diff h1)

/-- The strip before the first ruling, in the units of the edge. -/
theorem strip_outL {z : ℝ²} (h1 : |eu m e z 1| < Yk)
    (h2 : fA M F V g r m s K₀ e ν z ≤ 0) : OutL M g r e ν g' v' (eu m e z) := by
  obtain ⟨P', F', V', Φ', St⟩ := H
  obtain ⟨v0, v1, v2⟩ := e.dir_spec M
  obtain ⟨q, hq'⟩ := Φ'.surjective (eu m e z)
  rw [(line_eq M e ν z).1, ← hq'] at h2
  rw [← hq', St.snd] at h1
  rw [← hq']
  have h3 := nonpos_of_mul_nonpos_right h2 v0
  refine St.out_left h1 ((St.left_iff h1).1 ?_)
  rw [Unit.W_eq n] at h3
  rw [mm] at h3
  linarith

/-- The strip after the last ruling, in the units of the edge. -/
theorem strip_outR (hu : (nums M F V g r m s e).b 0 ≠ 0) (hT : Lift.T₀ ((nums M F V g r m s e).p 0)
    ((nums M F V g r m s e).b 0) (nums M F V g r m s e).c ≠ 0) {z : ℝ²} (h1 : |eu m e z 1| < Yk)
    (h2 : 0 ≤ fB M F V g r m s K₀ e ν z) : OutR M F V g r m s e ν g' v' (eu m e z) := by
  obtain ⟨P', F', V', Φ', St⟩ := H
  obtain ⟨v0, v1, v2⟩ := e.dir_spec M
  obtain ⟨q, hq'⟩ := Φ'.surjective (eu m e z)
  rw [(line_eq M e ν z).2, ← hq'] at h2
  rw [← hq', St.snd] at h1
  rw [← hq']
  have h3 := nonneg_of_mul_nonneg_right h2 v0
  refine St.out_right hu hT h1 ((St.right_iff hu hT h1).1 ?_)
  rw [Unit.W_eq n, tB, mB] at h3
  linarith

include S hZ hA hS hD hq

/-- **The strip before the first ruling** is the pair of the first site. -/
theorem strip_left (hj : h'.ja K F V s = e.ja K F V s) {z : ℝ²} (h1 : |eu m e z 1| < Yk)
    (h2 : fA M F V g r m s K₀ e ν z ≤ 0) : eG M F V g A r m s e g' z = sG K F V g r s h' z ∧
    eV M F V g A r m s e g' v' z = sV K F V g A r s h' z :=
  out_site S hZ hA hS hD hq (.inl ⟨hj, strip_outL H h1 h2⟩)

/-- **The strip after the last ruling** is the pair of the second site. -/
theorem strip_right (hu : (nums M F V g r m s e).b 0 ≠ 0) (hT :
    Lift.T₀ ((nums M F V g r m s e).p 0) ((nums M F V g r m s e).b 0) (nums M F V g r m s e).c ≠ 0)
    (hj : h'.ja K F V s = e.nxt.ja K F V s) {z : ℝ²} (h1 : |eu m e z 1| < Yk)
    (h2 : 0 ≤ fB M F V g r m s K₀ e ν z) : eG M F V g A r m s e g' z = sG K F V g r s h' z ∧
    eV M F V g A r m s e g' v' z = sV K F V g A r s h' z :=
  out_site S hZ hA hS hD hq (.inr ⟨hj, strip_outR H hu hT h1 h2⟩)

/-- **Contact at the first ruling**, and before it. -/
theorem strip_left_agr (hn : nA M F V g r m s e ν ≠ 0) (hj : h'.ja K F V s = e.ja K F V s) {z : ℝ²}
    (h1 : |eu m e z 1| < Yk) (h2 : fA M F V g r m s K₀ e ν z ≤ 0) : Jt.Agr (eG M F V g A r m s e g')
    (eV M F V g A r m s e g' v') (sG K F V g r s h') (sV K F V g A r s h') z := by
  refine Jt.first_half hn (fA_lin e K₀ ν) h2 ?_ (strip_diff H h1) (site_diff hA h' z)
  have c : ContinuousAt (fun z ↦ |eu m e z 1|) z :=
    ((co 1).continuous.comp (eu_diff e).continuous).abs.continuousAt
  filter_upwards [c.eventually (gt_mem_nhds h1)] with w h3 h4
    using strip_left S hZ hA hS hD hq H hj h3 h4

/-- **Contact at the last ruling**, and after it. -/
theorem strip_right_agr (hn : nB M F V g r m s e ν ≠ 0) (hu : (nums M F V g r m s e).b 0 ≠ 0) (hT :
    Lift.T₀ ((nums M F V g r m s e).p 0) ((nums M F V g r m s e).b 0) (nums M F V g r m s e).c ≠ 0)
    (hj : h'.ja K F V s = e.nxt.ja K F V s) {z : ℝ²}
    (h1 : |eu m e z 1| < Yk) (h2 : 0 ≤ fB M F V g r m s K₀ e ν z) : Jt.Agr (eG M F V g A r m s e g')
    (eV M F V g A r m s e g' v') (sG K F V g r s h') (sV K F V g A r s h') z := by
  refine Jt.first_half (n := -nB M F V g r m s e ν) (f := fun z ↦ -fB M F V g r m s K₀ e ν z)
      (neg_ne_zero.2 hn) (fun z w ↦ ?_) (by linarith) ?_ (strip_diff H h1) (site_diff hA h' z)
  · rw [fB_lin e K₀ ν z w, inner_neg_left]
    ring
  have c : ContinuousAt (fun z ↦ |eu m e z 1|) z :=
    ((co 1).continuous.comp (eu_diff e).continuous).abs.continuousAt
  filter_upwards [c.eventually (gt_mem_nhds h1)] with w h3 h4
    using strip_right S hZ hA hS hD hq H hu hT hj h3 (by linarith)

end

end Dyadic.Dart

end Confinement
