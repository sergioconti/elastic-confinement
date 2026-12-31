/-
Copyright (c) 2026 Sergio Conti, Francesco Maggi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sergio Conti, Francesco Maggi
-/
import Confinement.Mesh.PairBounds

/-!
# The piecewise affine pair and translations

[CM], Section 4.2. If `β`, `F` are invariant under the translation by `v`, `V` changes by the
constant `b`, and the triangulation is invariant, then `G` is invariant and `Z` changes by `b`. This
is used in the first step, where the pair is periodic up to an affine function.
-/

open Set Metric
open scoped RealInnerProductSpace

namespace Confinement

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)

lemma orient_add (a b c v : ℝ²) : orient (a + v) (b + v) (c + v) = orient a b c := by
  simp only [orient, PiLp.add_apply]
  ring

lemma lam_add {P P' : Fin 3 → ℝ²} {v : ℝ²} (h : ∀ i, P' i = P i + v) (l : Fin 3) (z : ℝ²) :
    lam P' l (z + v) = lam P l z := by
  rw [lam, lam, h, h, h, h, h, orient_add, orient_add]

lemma edgeH_add (A B v : ℝ²) : edgeH (A + v) (B + v) = edgeH A B := by
  rw [edgeH, edgeH, add_sub_add_right_eq_sub]

lemma edgeL_add (A B v : ℝ²) : edgeL (A + v) (B + v) = edgeL A B := by
  rw [edgeL, edgeL]
  have e : A + v - (B + v) = A - B := add_sub_add_right_eq_sub _ _ _
  simp only [e]

lemma edgeM_add {A B : ℝ²} (hAB : A ≠ B) (v : ℝ²) :
    edgeM (A + v) (B + v) = edgeM A B + (edgeH A B)⁻¹ • v := by
  have h0 := (edgeH_pos hAB).ne'
  rw [edgeM, edgeM, edgeH_add]
  ext i
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  field_simp
  ring

lemma epos_add {A B : ℝ²} (hAB : A ≠ B) (v y : ℝ²) : epos (A + v) (B + v) y = epos A B y + v := by
  have h0 := (edgeH_pos hAB).ne'
  rw [epos, epos, edgeH_add, edgeL_add, edgeM_add hAB, pos, pos, add_right_comm, smul_add,
    smul_smul, mul_inv_cancel₀ h0, one_smul]

section GFrame

variable {F : ℝ² → ℝ} {V : ℝ² → ℝ²} {v b : ℝ²} (hF : ∀ z, F (z + v) = F z)
  (hV : ∀ z, V (z + v) = V z + b)

include hF

lemma grad_add (x : ℝ²) : dvec F (x + v) = dvec F x := by
  have h1 : fderiv ℝ F (x + v) = fderiv ℝ F x := by
    rw [← fderiv_comp_add_right]
    congr 1
    exact funext hF
  rw [dvec, dvec, h1]

include hV

lemma cfield_add (x : ℝ²) (D : ℝ) (y : ℝ²) :
    cfield F V (x + v) D (y + v) = cfield F V x D y + b := by
  rw [cfield, cfield, grad_add hF, hF, hF, hV, add_sub_add_right_eq_sub]
  abel

lemma crot_add (x : ℝ²) (D r : ℝ) : crot F V (x + v) D r = crot F V x D r := by
  have e : (!₂[(x + v) 0 + r, (x + v) 1] : ℝ²) = !₂[x 0 + r, x 1] + v := by
    ext i
    fin_cases i
    · simp
      ring
    · simp
  rw [crot, crot, e, cfield_add hF hV, cfield_add hF hV]
  simp only [PiLp.add_apply]
  rw [add_sub_add_right_eq_sub]

/-- The normalized values do not change. -/
lemma cframe_add (K : ℝ) (x : ℝ²) (l D : ℝ) (q z : ℝ²) (f : ℝ) :
    (cframe F V K (x + v) l D).S (q + v) f = (cframe F V K x l D).S q f ∧
    (cframe F V K (x + v) l D).T (q + v) f (z + b) = (cframe F V K x l D).T q f z + l⁻¹ • v := by
  constructor
  · simp only [cframe, GFrame.S, grad_add hF, hF, add_sub_add_right_eq_sub]
  · simp only [cframe, GFrame.T, grad_add hF, hF, hV, crot_add hF hV, add_sub_add_right_eq_sub,
      smul_add]
    rw [add_assoc]

end GFrame

lemma linked_add {q q' Z Z' a c : ℝ²} {G G' : ℝ} :
    Linked (q + a) G (Z + c) (q' + a) G' (Z' + c) ↔ Linked q G Z q' G' Z' := by
  rw [Linked, Linked, add_sub_add_right_eq_sub, add_sub_add_right_eq_sub]

namespace Dyadic

variable {β : ℝ² → ℝ} {A₀ a₀ : ℝ} {F : ℝ² → ℝ} {V : ℝ² → ℝ²} {v b : ℝ²}

/-- The triangle `t'` is the translate of `t`. -/
def Shift (v : ℝ²) (t t' : Idx β A₀ a₀) : Prop := ∀ l, T β A₀ a₀ t' l = T β A₀ a₀ t l + v

lemma Shift.ends {t t' : Idx β A₀ a₀} (h : Shift v t t') (l : Fin 3) :
    eA ((t', l) : Ed β A₀ a₀) = eA ((t, l) : Ed β A₀ a₀) + v ∧
    eB ((t', l) : Ed β A₀ a₀) = eB ((t, l) : Ed β A₀ a₀) + v ∧
    kE (((t', l), true) : Ed β A₀ a₀ × Bool) = kE (((t, l), true) : Ed β A₀ a₀ × Bool) ∧
    side ((t', l) : Ed β A₀ a₀) = side ((t, l) : Ed β A₀ a₀) ∧
    eC ((t', l) : Ed β A₀ a₀) = eC ((t, l) : Ed β A₀ a₀) := by
  have hL : Larger (T β A₀ a₀ t' (l + 1)) (T β A₀ a₀ t' (l + 2)) ↔
      Larger (T β A₀ a₀ t (l + 1)) (T β A₀ a₀ t (l + 2)) := by
    rw [h, h]
    exact larger_add
  have h1 : eA ((t', l) : Ed β A₀ a₀) = eA ((t, l) : Ed β A₀ a₀) + v := by
    rw [eA, eA]
    dsimp only
    by_cases hc : Larger (T β A₀ a₀ t (l + 1)) (T β A₀ a₀ t (l + 2))
    · rw [ite_eq_left hc, ite_eq_left (hL.2 hc), h]
    · rw [ite_eq_right hc, ite_eq_right (fun hn ↦ hc (hL.1 hn)), h]
  have h2 : eB ((t', l) : Ed β A₀ a₀) = eB ((t, l) : Ed β A₀ a₀) + v := by
    rw [eB, eB]
    dsimp only
    by_cases hc : Larger (T β A₀ a₀ t (l + 1)) (T β A₀ a₀ t (l + 2))
    · rw [ite_eq_left hc, ite_eq_left (hL.2 hc), h]
    · rw [ite_eq_right hc, ite_eq_right (fun hn ↦ hc (hL.1 hn)), h]
  refine ⟨h1, h2, ?_, ?_, ?_⟩
  · change kA ((t', l) : Ed β A₀ a₀) = kA ((t, l) : Ed β A₀ a₀)
    rw [kA, kA]
    dsimp only
    by_cases hc : Larger (T β A₀ a₀ t (l + 1)) (T β A₀ a₀ t (l + 2))
    · rw [ite_eq_left hc, ite_eq_left (hL.2 hc)]
    · rw [ite_eq_right hc, ite_eq_right (fun hn ↦ hc (hL.1 hn))]
  · rw [side, side, h1, h2, eX, eX]
    dsimp only
    rw [h, orient_add]
  · rw [eC, eC, cotAt, cotAt]
    dsimp only
    rw [h, h, h, h, h, h, orient_add, add_sub_add_right_eq_sub, add_sub_add_right_eq_sub]

section

variable (hA : 0 < A₀) (ha : 0 < a₀) (ha' : a₀ < 1 / 2) (hβ : ∀ z w, |β z - β w| ≤ A₀ * ‖z - w‖)

include hA ha ha' hβ

/-- The other side of an edge is translated as well. -/
lemma Shift.opp {t t' : Idx β A₀ a₀} (h : Shift v t t') (hs : ∀ t : Idx β A₀ a₀, ∃ t', Shift v t t')
    (l : Fin 3) : ∃ u', Shift v (Dyadic.opp ((t, l) : Ed β A₀ a₀)).1 u' ∧
    Dyadic.opp ((t', l) : Ed β A₀ a₀) = (u', (Dyadic.opp ((t, l) : Ed β A₀ a₀)).2) := by
  have o := opp_spec hA ha ha' hβ ((t, l) : Ed β A₀ a₀)
  obtain ⟨u', hu⟩ := hs (Dyadic.opp ((t, l) : Ed β A₀ a₀)).1
  refine ⟨u', hu, (Opp.eq hA ha ha' hβ (p := (t', l)) ⟨fun e ↦ ?_, ?_⟩).symm⟩
  · refine not_range_subset hA ha.le ha' hβ o.1 ?_
    rintro _ ⟨k, rfl⟩
    refine ⟨k, ?_⟩
    have h1 := hu k
    dsimp only at e
    rw [← e] at h1
    exact add_right_cancel (h1.symm.trans (h k))
  · have h2 := o.2
    dsimp only [SameEdge] at h2 ⊢
    rw [h, h, hu, hu]
    rcases h2 with ⟨h2, h3⟩ | ⟨h2, h3⟩
    · exact .inl ⟨by rw [h2], by rw [h3]⟩
    · exact .inr ⟨by rw [h2], by rw [h3]⟩

lemma Shift.sd_eq {t t' : Idx β A₀ a₀} (h : Shift v t t')
    (hs : ∀ t : Idx β A₀ a₀, ∃ t', Shift v t t')
    (l : Fin 3) (σ : Bool) :
    Shift v (sd σ ((t, l) : Ed β A₀ a₀)).1 (sd σ ((t', l) : Ed β A₀ a₀)).1 ∧
    (sd σ ((t', l) : Ed β A₀ a₀)).2 = (sd σ ((t, l) : Ed β A₀ a₀)).2 := by
  obtain ⟨u', hu, he⟩ := h.opp hA ha ha' hβ hs l
  rw [sd, sd, (h.ends l).2.2.2.1, he]
  split_ifs
  · exact ⟨h, rfl⟩
  · exact ⟨hu, rfl⟩

lemma Shift.rh_eq {t t' : Idx β A₀ a₀} (h : Shift v t t')
    (hs : ∀ t : Idx β A₀ a₀, ∃ t', Shift v t t')
    (l : Fin 3) : rh ((t', l) : Ed β A₀ a₀) = rh ((t, l) : Ed β A₀ a₀) := funext fun σ ↦ by
  obtain ⟨h1, h2⟩ := h.sd_eq hA ha ha' hβ hs l σ
  have h3 := (h1.ends (sd σ ((t, l) : Ed β A₀ a₀)).2).2.2.2.2
  rw [← h2] at h3
  nth_rewrite 2 [h2] at h3
  exact h3

end

lemma Shift.ep_eq {t t' : Idx β A₀ a₀} (h : Shift v t t') (l : Fin 3) (s : Bool) :
    ep s ((t', l) : Ed β A₀ a₀) = ep s ((t, l) : Ed β A₀ a₀) + v := by
  obtain ⟨h1, h2, -⟩ := h.ends l
  rw [ep, ep, h1, h2]
  split_ifs <;> rfl

/-- The circumcenter is translated. -/
lemma Shift.cc {t t' : Idx β A₀ a₀} (h : Shift v t t') :
    cc (T β A₀ a₀ t') = cc (T β A₀ a₀ t) + v := by
  obtain ⟨h1, h2, -, h4, h5⟩ := h.ends 0
  have e1 := cc_coord_e (p := ((t, 0) : Ed β A₀ a₀)) rfl rfl
  have e2 := cc_coord_e (p := ((t', 0) : Ed β A₀ a₀)) rfl rfl
  dsimp only at e1 e2
  rw [e1, e2, h1, h2, h4, h5, epos_add (atEdge ((t, 0) : Ed β A₀ a₀)).facts.1]

section

variable (hF : ∀ z, F (z + v) = F z) (hV : ∀ z, V (z + v) = V z + b)

include hF hV

/-- The values at the centers are translated. -/
lemma Shift.cen {t t' : Idx β A₀ a₀} (h : Shift v t t') (C : Cens F V β A₀ a₀) :
    C.G t' = C.G t ∧ C.Z t' = C.Z t + b := by
  refine (C.spec t').unique ?_
  obtain ⟨h1, h2⟩ := C.spec t
  refine ⟨fun i ↦ ?_, fun w hw hc ↦ ?_⟩
  · rw [Function.comp_apply, Function.comp_apply, h i, hF, hV, h.cc]
    exact linked_add.2 (h1 i)
  · have e : ∑ i, w i • T β A₀ a₀ t i = Dyadic.cc (T β A₀ a₀ t) := by
      have h3 : ∑ i, w i • T β A₀ a₀ t' i = ∑ i, w i • T β A₀ a₀ t i + v := by
        simp only [h _, smul_add, Finset.sum_add_distrib, ← Finset.sum_smul, hw, one_smul]
      rw [h3, h.cc] at hc
      exact add_right_cancel hc
    have h4 := h2 w hw e
    simp only [Function.comp_apply, h _, hF] at h4 ⊢
    exact h4

variable (hβv : ∀ z, β (z + v) = β z)

include hβv

lemma eframe_add {A B : ℝ²} (q z : ℝ²) (f : ℝ) : (eframe F V β (A + v) (B + v)).S (q + v) f =
    (eframe F V β A B).S q f ∧ (eframe F V β (A + v) (B + v)).T (q + v) f (z + b) =
    (eframe F V β A B).T q f z + (edgeH A B)⁻¹ • v := by
  rw [eframe, eframe, edgeH_add, hβv]
  exact cframe_add hF hV _ _ _ _ _ _ _

variable (hA : 0 < A₀) (ha : 0 < a₀) (ha' : a₀ < 1 / 2) (hβ : ∀ z w, |β z - β w| ≤ A₀ * ‖z - w‖)

include hA ha ha' hβ

/-- The nodes are translated. -/
lemma Shift.isNd {t t' : Idx β A₀ a₀} (h : Shift v t t')
    (hs : ∀ t : Idx β A₀ a₀, ∃ t', Shift v t t') (C : Cens F V β A₀ a₀) (l : Fin 3) {ε : ℝ}
    {w G : Bool → ℝ} {Z : Bool → ℝ²} (hN : IsNd C (t, l) ε w G Z) :
    IsNd C (t', l) ε w G fun σ ↦ Z σ + b := by
  obtain ⟨h1, h2, -⟩ := h.ends l
  have hsd := h.sd_eq hA ha ha' hβ hs l
  have hAB := (atEdge ((t, l) : Ed β A₀ a₀)).facts.1
  have fr := fun q z f ↦
      eframe_add hF hV hβv (A := eA ((t, l) : Ed β A₀ a₀)) (B := eB ((t, l) : Ed β A₀ a₀)) q z f
  have n1 : ∀ i, nei ((t', l) : Ed β A₀ a₀) i = nei ((t, l) : Ed β A₀ a₀) i + v := by
    rintro (s | σ)
    exacts [h.ep_eq l s, (hsd σ).1.cc]
  have n2 : nbF C (t', l) = nbF C (t, l) := funext fun i ↦ by
    rcases i with s | σ
    · exact (congrArg F (h.ep_eq l s)).trans (hF _)
    · exact ((hsd σ).1.cen hF hV C).1
  have n3 : ∀ i, nbV C (t', l) i = nbV C (t, l) i + b := by
    rintro (s | σ)
    · exact (congrArg V (h.ep_eq l s)).trans (hV _)
    · exact ((hsd σ).1.cen hF hV C).2
  have e4 : fourF C (t', l) = fourF C (t, l) := funext fun i ↦ by
    rw [fourF, fourF, h1, h2, n1, n2, (fr _ 0 _).1]
  have e5 : ∀ i, fourV C (t', l) i = fourV C (t, l) i + (edgeH (eA (t, l)) (eB (t, l)))⁻¹ • v :=
    fun i ↦ by rw [fourV, fourV, h1, h2, n1, n2, n3, (fr _ _ _).2]
  obtain ⟨g, k1, ⟨k2, k3, k4⟩, k5, k6, k7⟩ := hN
  have e6 : ∀ y, edgeM (eA ((t', l) : Ed β A₀ a₀)) (eB ((t', l) : Ed β A₀ a₀)) +
      edgeL (eA ((t', l) : Ed β A₀ a₀)) (eB ((t', l) : Ed β A₀ a₀)) y =
      edgeM (eA (t, l)) (eB (t, l)) + edgeL (eA (t, l)) (eB (t, l)) y +
      (edgeH (eA (t, l)) (eB (t, l)))⁻¹ • v := fun y ↦ by
    rw [h1, h2, edgeL_add, edgeM_add hAB, add_right_comm]
  have e7 : ∀ σ, (eframe F V β (eA ((t', l) : Ed β A₀ a₀)) (eB ((t', l) : Ed β A₀ a₀))).T
      (epos (eA (t', l)) (eB (t', l)) (uM w σ)) (G σ) (Z σ + b) =
      (eframe F V β (eA (t, l)) (eB (t, l))).T (epos (eA (t, l)) (eB (t, l)) (uM w σ)) (G σ) (Z σ) +
      (edgeH (eA (t, l)) (eB (t, l)))⁻¹ • v := fun σ ↦ by
    rw [h1, h2, epos_add hAB, (fr _ _ _).2]
  have hr := h.rh_eq hA ha ha' hβ hs l
  refine ⟨g, fun σ ↦ ?_, ⟨⟨fun σ s ↦ ?_, fun σ ↦ ?_, ?_⟩,
    ⟨fun σ ↦ by rw [hr]; exact k5 σ, k6, fun σ ↦ ?_⟩⟩⟩
  · rw [h1, h2, epos_add hAB, (fr _ 0 _).1]
    exact k1 σ
  · dsimp only
    rw [e4, e5, e6, e6, e7, hr]
    exact linked_add.2 (k2 σ s)
  · dsimp only
    rw [e4, e5, e6, e6, e7, hr]
    exact linked_add.2 (k3 σ)
  · dsimp only
    rw [e6, e6, e7, e7]
    exact linked_add.2 k4
  · dsimp only
    rw [e7, h1, h2, edgeM_add hAB, add_sub_add_right_eq_sub]
    exact k7 σ

/-- The values at the nodes are translated. -/
lemma Shift.nodes {W : Values F V β A₀ a₀} {ε η : ℝ} (hW : W.Near ε η) (hεη : ε ≤ η)
    (hs : ∀ t : Idx β A₀ a₀, ∃ t', Shift v t t')
    {t t' : Idx β A₀ a₀} (h : Shift v t t') (l : Fin 3) (σ : Bool) :
    W.Y.w (sd σ (t', l)) = W.Y.w (sd σ (t, l)) ∧ W.nG (sd σ (t', l)) = W.nG (sd σ (t, l)) ∧
      W.nZ (sd σ (t', l)) = W.nZ (sd σ (t, l)) + b := by
  have hN := h.isNd hF hV hβv hA ha ha' hβ hs W.C l (hW.node (t, l))
  obtain ⟨h1, h2, h3⟩ := hW.unique (t', l) _ _ _ (hN.mono hεη)
  exact ⟨(congrFun h1 σ).symm, (congrFun h2 σ).symm, (congrFun h3 σ).symm⟩

lemma Shift.nd_eq {W : Values F V β A₀ a₀} {ε η : ℝ} (hW : W.Near ε η) (hεη : ε ≤ η)
    (hs : ∀ t : Idx β A₀ a₀, ∃ t', Shift v t t')
    {t t' : Idx β A₀ a₀} (h : Shift v t t') (l : Fin 3) (σ : Bool) :
    W.Y.nd (sd σ (t', l)) = W.Y.nd (sd σ (t, l)) + v := by
  obtain ⟨h1, h2, -⟩ := h.ends l
  have hw : W.Y.wh (t', l) = W.Y.wh (t, l) :=
    funext fun σ ↦ (h.nodes hF hV hβv hA ha ha' hβ hW hεη hs l σ).1
  rw [W.Y.nd_sd hA ha ha' hβ, W.Y.nd_sd hA ha ha' hβ, h1, h2, hw,
    epos_add (atEdge ((t, l) : Ed β A₀ a₀)).facts.1]

/-- The affine triangles are translated. -/
lemma Shift.S {W : Values F V β A₀ a₀} {ε η : ℝ} (hW : W.Near ε η) (hεη : ε ≤ η)
    (hs : ∀ t : Idx β A₀ a₀, ∃ t', Shift v t t') {t t' : Idx β A₀ a₀} (h : Shift v t t') (l : Fin 3)
    (o : Option Bool) (i : Fin 3) : W.Y.S ((t', l), o) i = W.Y.S ((t, l), o) i + v := by
  rw [Coord.S, Coord.S, vals, vals, (h.ends l).2.2.2.1]
  exact face_rel (r := fun x y ↦ x = y + v) (fun s ↦ h.ep_eq l s)
    (fun σ ↦ h.nd_eq hF hV hβv hA ha ha' hβ hW hεη hs l σ)
    (fun σ ↦ (h.sd_eq hA ha ha' hβ hs l σ).1.cc) _ _ _

/-- **Translations.** -/
theorem IsPair.translate {W : Values F V β A₀ a₀} {ε η : ℝ} (hW : W.Near ε η) (hεη : ε ≤ η)
    {G : ℝ² → ℝ} {Z : ℝ² → ℝ²} (hP : IsPair W G Z) (hs : ∀ t : Idx β A₀ a₀, ∃ t', Shift v t t')
    (z : ℝ²) : G (z + v) = G z ∧ Z (z + v) = Z z + b := by
  by_cases hz : 0 < β z
  · obtain ⟨q, hzq⟩ : ∃ q, z ∈ tri (W.Y.S q) := by
      have h1 : z ∈ ⋃ q, tri (W.Y.S q) := by
        rw [W.Y.iUnion_S hA ha ha' hβ]
        exact hz
      exact mem_iUnion.1 h1
    obtain ⟨⟨t, l⟩, s⟩ := q
    obtain ⟨t', h⟩ := hs t
    have hn := h.nodes hF hV hβv hA ha ha' hβ hW hεη hs l
    have hc := fun σ ↦ (h.sd_eq hA ha ha' hβ hs l σ).1.cen hF hV W.C
    have hS := h.S hF hV hβv hA ha ha' hβ hW hεη hs l s
    have hG : W.vG ((t', l), s) = W.vG ((t, l), s) := funext fun i ↦ by
      rw [Values.vG, Values.vG, vals, vals, (h.ends l).2.2.2.1]
      exact face_rel (r := fun x y : ℝ ↦ x = y) (fun s ↦ by rw [h.ep_eq l s, hF])
        (fun σ ↦ (hn σ).2.1) (fun σ ↦ (hc σ).1) _ _ _
    have hZ : ∀ i, W.vZ ((t', l), s) i = W.vZ ((t, l), s) i + b := fun i ↦ by
      rw [Values.vZ, Values.vZ, vals, vals, (h.ends l).2.2.2.1]
      exact face_rel (r := fun x y : ℝ² ↦ x = y + b) (fun s ↦ by rw [h.ep_eq l s, hV])
        (fun σ ↦ (hn σ).2.2) (fun σ ↦ (hc σ).2) _ _ _
    have hz' : z + v ∈ tri (W.Y.S ((t', l), s)) := by
      rw [mem_tri_iff (W.Y.orient_S hA ha ha' hβ _)] at hzq ⊢
      intro i
      rw [lam_add hS]
      exact hzq i
    rw [hP.G_eq _ _ hz', hP.G_eq _ _ hzq, hP.Z_eq _ _ hz', hP.Z_eq _ _ hzq]
    constructor
    · rw [aff, aff, hG]
      exact Finset.sum_congr rfl fun i _ ↦ by rw [lam_add hS]
    · rw [aff, aff]
      simp only [lam_add hS, hZ, smul_add, Finset.sum_add_distrib, ← Finset.sum_smul,
        (sum_lam (W.Y.orient_S hA ha ha' hβ _) z).1, one_smul]
  · obtain ⟨e1, e2⟩ := hP.off z hz
    obtain ⟨e3, e4⟩ := hP.off (z + v) (by rwa [hβv])
    rw [e1, e2, e3, e4]
    exact ⟨hF z, hV z⟩

end

/-- The triangulation is invariant under the translations in `translate_T`. -/
lemma exists_shift {K : ℤ} {w : Fin 2 → ℤ} (hA : 0 < A₀) (hv : ∀ i, v i = 2 ^ K * w i)
    (hper : ∀ z, β (z + v) = β z) (hK : ∀ z, a₀ * β z ≤ 2 ^ K * A₀)
    (t : Idx β A₀ a₀) : ∃ t', Shift v t t' := by
  obtain ⟨t', h⟩ := translate_T hA hv hper hK (mem_range_self t)
  exact ⟨t', fun l ↦ congrFun h l⟩

end Dyadic

end Confinement
