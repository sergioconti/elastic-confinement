/-
Copyright (c) 2026 Sergio Conti, Francesco Maggi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sergio Conti, Francesco Maggi
-/
import Confinement.Mesh.Edges
import Confinement.Mesh.Unit

/-!
# The centers of the triangles

[CM], Section 4.2. At the circumcenter of each triangle of the triangulation we choose the values
`(G, Z)` which are linked to the three vertices. In the frame centered at an endpoint of any edge of
the triangle they are close to the values of the reference pair, with constants which do not depend
on the pair or on the triangulation.
-/

open Set Metric
open scoped RealInnerProductSpace

namespace Confinement

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)

/-! ### Angles -/

lemma ctg_comm (X A B : ℝ²) : ctg X A B = ctg X B A := by
  have e : |orient A B X| = |orient B A X| := by
    rw [← abs_neg]
    congr 1
    simp only [orient]
    ring
  rw [ctg, ctg, real_inner_comm, e]

lemma indep_of_orient {P : Fin 3 → ℝ²} (hP : orient (P 0) (P 1) (P 2) ≠ 0) :
    LinearIndependent ℝ ![P 1 - P 0, P 2 - P 0] := by
  rw [LinearIndependent.pair_iff]
  intro s t h
  have h0 := congrFun (congrArg WithLp.ofLp h) 0
  have h1 := congrFun (congrArg WithLp.ofLp h) 1
  have e0 : s * (P 1 0 - P 0 0) + t * (P 2 0 - P 0 0) = 0 := h0
  have e1 : s * (P 1 1 - P 0 1) + t * (P 2 1 - P 0 1) = 0 := h1
  constructor
  · refine (mul_eq_zero.1 (?_ : s * orient (P 0) (P 1) (P 2) = 0)).resolve_right hP
    rw [orient]
    linear_combination (P 2 1 - P 0 1) * e0 - (P 2 0 - P 0 0) * e1
  · refine (mul_eq_zero.1 (?_ : t * orient (P 0) (P 1) (P 2) = 0)).resolve_right hP
    rw [orient]
    linear_combination (P 1 0 - P 0 0) * e1 - (P 1 1 - P 0 1) * e0

/-- The order of the vertices is not important. -/
lemma isCenter_perm (σ : Equiv.Perm (Fin 3)) {q : Fin 3 → ℝ²} {F : Fin 3 → ℝ} {V : Fin 3 → ℝ²}
    {c : ℝ²} {G : ℝ} {Z : ℝ²} : IsCenter (q ∘ σ) (F ∘ σ) (V ∘ σ) c G Z ↔ IsCenter q F V c G Z := by
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨fun i ↦ by simpa using h1 (σ.symm i), fun w hw hc ↦ ?_⟩
    have h3 := h2 (w ∘ σ) (by rw [← hw]; exact Equiv.sum_comp σ w)
      (by rw [← hc]; exact Equiv.sum_comp σ fun i ↦ w i • q i)
    rwa [← Equiv.sum_comp σ fun i ↦ w i * F i]
  · rintro ⟨h1, h2⟩
    refine ⟨fun i ↦ h1 (σ i), fun w hw hc ↦ ?_⟩
    have h3 := h2 (w ∘ σ.symm) (by rw [← hw]; exact Equiv.sum_comp σ.symm w) (by
      rw [← hc, ← Equiv.sum_comp σ]
      simp)
    rw [← Equiv.sum_comp σ] at h3
    simpa using h3

/-- The reflection as an isometry. -/
lemma exists_reflL : ∃ L : ℝ² ≃ₗᵢ[ℝ] ℝ², ∀ z, L z = refl z := by
  obtain ⟨L, hL⟩ := exists_isometry (u := !₂[1, 0]) (by simp) (s := -1) (by norm_num)
  exact ⟨L, fun z ↦ by rw [hL]; simp [refl]⟩

/-- A reflection on one of the two sides. -/
noncomputable def sideL (σ : Bool) : ℝ² ≃ₗᵢ[ℝ] ℝ² :=
  if σ then LinearIsometryEquiv.refl ℝ ℝ² else exists_reflL.choose

lemma sideL_apply (σ : Bool) (z : ℝ²) : sideL σ z = if σ then z else refl z := by
  cases σ
  · exact exists_reflL.choose_spec z
  · rfl

/-- The point `y` in the coordinates at the edge `A B`, reflected if `σ` is false. -/
noncomputable def spos (A B : ℝ²) (σ : Bool) (y : ℝ²) : ℝ² := epos A B (sideL σ y)

lemma spos_eq (A B : ℝ²) (σ : Bool) (y : ℝ²) :
    spos A B σ y = pos (edgeH A B) (edgeM A B) ((sideL σ).trans (edgeL A B)) y := rfl

namespace Dyadic

variable {β : ℝ² → ℝ} {A₀ a₀ : ℝ}

/-- The set of the cotangents of all angles of all triangulations. -/
def cots : Set ℝ :=
  {r | ∃ (β : ℝ² → ℝ) (A₀ a₀ : ℝ) (t : Idx β A₀ a₀) (l : Fin 3), r = cotAt (T β A₀ a₀ t) l}

lemma cots_finite : cots.Finite := by
  have h1 :
      ((⋃ q ∈ {q | q ∈ mesh0 ++ mesh1 ++ mesh2 ++ mesh3}, range fun l ↦ cotI q l)).Finite :=
    (List.finite_toSet _).biUnion fun q _ ↦ finite_range _
  refine h1.subset ?_
  rintro _ ⟨β, A₀, a₀, t, l, rfl⟩
  have h : ∀ r b, ∀ q ∈ meshOf r b, q ∈ mesh0 ++ mesh1 ++ mesh2 ++ mesh3 := fun r b q hq ↦ by
    cases r <;> cases b <;> simp only [meshOf, Bool.false_eq_true, ite_false, ite_true] at hq <;>
      simp only [List.mem_append] <;> tauto
  exact mem_iUnion₂.2 ⟨itri t, h _ _ _ (itri_mem t), l, cotI_eq t l⟩

lemma cots_pos : ∀ r ∈ cots, 0 < r := by
  rintro _ ⟨β, A₀, a₀, t, l, rfl⟩
  exact div_pos (acute_T t l) (abs_pos.2 (orient_T t))

/-- The edge `A B` is the edge of `t` opposite to the vertex `l`, with one of the two orders. -/
def AtEdge (t : Idx β A₀ a₀) (l : Fin 3) (A B : ℝ²) : Prop :=
  (A = T β A₀ a₀ t (l + 1) ∧ B = T β A₀ a₀ t (l + 2)) ∨
    (A = T β A₀ a₀ t (l + 2) ∧ B = T β A₀ a₀ t (l + 1))

lemma cotAt_eq (P : Fin 3 → ℝ²) (l : Fin 3) : cotAt P l = ctg (P l) (P (l + 1)) (P (l + 2)) := by
  rw [cotAt, ctg, orient_cyc]

lemma add_one_ne_add_two : ∀ l : Fin 3, l + 1 ≠ l + 2 := by decide

/-- The angles at an edge. -/
theorem AtEdge.facts {t : Idx β A₀ a₀} {l : Fin 3} {A B : ℝ²}
    (h : AtEdge t l A B) : A ≠ B ∧ orient A B (T β A₀ a₀ t l) ≠ 0 ∧ ctg A B (T β A₀ a₀ t l) ∈ cots ∧
    ctg B (T β A₀ a₀ t l) A ∈ cots ∧ ctg (T β A₀ a₀ t l) A B = cotAt (T β A₀ a₀ t) l := by
  have hP := orient_T t
  have hi := injective_of_orient hP
  have n := add_one_ne_add_two l
  have e1 : ∀ l : Fin 3, l + 1 + 1 = l + 2 ∧ l + 1 + 2 = l ∧ l + 2 + 1 = l ∧ l + 2 + 2 = l + 1 := by
    decide
  obtain ⟨a1, a2, a3, a4⟩ := e1 l
  have c1 := cotAt_eq (T β A₀ a₀ t) (l + 1)
  have c2 := cotAt_eq (T β A₀ a₀ t) (l + 2)
  rw [a1, a2] at c1
  rw [a3, a4] at c2
  have m1 : cotAt (T β A₀ a₀ t) (l + 1) ∈ cots := ⟨β, A₀, a₀, t, _, rfl⟩
  have m2 : cotAt (T β A₀ a₀ t) (l + 2) ∈ cots := ⟨β, A₀, a₀, t, _, rfl⟩
  rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact ⟨hi.ne n, by rwa [orient_cyc], c1 ▸ m1, c2 ▸ m2, (cotAt_eq _ _).symm⟩
  · refine ⟨hi.ne n.symm, fun h ↦ hP ?_, ?_, ?_, ?_⟩
    · rw [← orient_cyc _ l]
      simp only [orient] at h ⊢
      linarith
    · rw [ctg_comm, ← c2]
      exact m2
    · rw [ctg_comm, ← c1]
      exact m1
    · rw [ctg_comm, cotAt_eq]

/-- The side of the edge on which the triangle is. -/
def OnSideOf (σ : Bool) (A B X : ℝ²) : Prop := if σ then orient A B X < 0 else 0 < orient A B X

/-- The order of the vertices of `t` given by the edge. -/
lemma AtEdge.perm {t : Idx β A₀ a₀} {l : Fin 3} {A B : ℝ²} (h : AtEdge t l A B) :
    ∃ e : Equiv.Perm (Fin 3), ![A, B, T β A₀ a₀ t l] = T β A₀ a₀ t ∘ e := by
  rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · have h1 : ∀ l : Fin 3, ∃ e : Equiv.Perm (Fin 3), e 0 = l + 1 ∧ e 1 = l + 2 ∧ e 2 = l := by
      decide
    obtain ⟨e, e0, e1, e2⟩ := h1 l
    refine ⟨e, funext fun i ↦ ?_⟩
    fin_cases i
    · change T β A₀ a₀ t (l + 1) = T β A₀ a₀ t (e 0)
      rw [e0]
    · change T β A₀ a₀ t (l + 2) = T β A₀ a₀ t (e 1)
      rw [e1]
    · change T β A₀ a₀ t l = T β A₀ a₀ t (e 2)
      rw [e2]
  · have h1 : ∀ l : Fin 3, ∃ e : Equiv.Perm (Fin 3), e 0 = l + 2 ∧ e 1 = l + 1 ∧ e 2 = l := by
      decide
    obtain ⟨e, e0, e1, e2⟩ := h1 l
    refine ⟨e, funext fun i ↦ ?_⟩
    fin_cases i
    · change T β A₀ a₀ t (l + 2) = T β A₀ a₀ t (e 0)
      rw [e0]
    · change T β A₀ a₀ t (l + 1) = T β A₀ a₀ t (e 1)
      rw [e1]
    · change T β A₀ a₀ t l = T β A₀ a₀ t (e 2)
      rw [e2]

/-- The coordinates of the vertices. -/
theorem AtEdge.coord {t : Idx β A₀ a₀} {l : Fin 3} {A B : ℝ²} (h : AtEdge t l A B) {σ : Bool}
    (hσ : OnSideOf σ A B (T β A₀ a₀ t l)) (i : Fin 3) : ![A, B, T β A₀ a₀ t l] i =
      spos A B σ (tv (ctg A B (T β A₀ a₀ t l)) (ctg B (T β A₀ a₀ t l) A) i) := by
  obtain ⟨h1, h2, h3, h4⟩ := edgeFrame_spec h.facts.1
  have r1 : refl !₂[1, 0] = !₂[1, 0] := by ext i; fin_cases i <;> simp [refl]
  have r2 : refl !₂[-1, 0] = !₂[-1, 0] := by ext i; fin_cases i <;> simp [refl]
  rw [spos, sideL_apply]
  fin_cases i
  · change A = epos A B (if σ then !₂[1, 0] else refl !₂[1, 0])
    rwa [r1, ite_self]
  · change B = epos A B (if σ then !₂[-1, 0] else refl !₂[-1, 0])
    rwa [r2, ite_self]
  · cases σ
    · exact h4 _ (by simpa [OnSideOf] using hσ)
    · exact h3 _ (by simpa [OnSideOf] using hσ)

/-! ### The circumcenter -/

open Classical in
/-- The circumcenter of the triangle. -/
noncomputable def cc (P : Fin 3 → ℝ²) : ℝ² := if h : ∃ c, IsCC P c then h.choose else 0

/-- The circumcenter in the coordinates of any edge. -/
theorem cc_eq {t : Idx β A₀ a₀} {l : Fin 3} {A B : ℝ²} (h : AtEdge t l A B) {σ : Bool}
    (hσ : OnSideOf σ A B (T β A₀ a₀ t l)) :
    cc (T β A₀ a₀ t) = spos A B σ !₂[0, cotAt (T β A₀ a₀ t) l] := by
  obtain ⟨hAB, h0, hα, hβ, hr⟩ := h.facts
  have hs := ctg_sum h0
  rw [hr] at hs
  obtain ⟨-, -, c0, c1, c2⟩ := cc_coord (cots_pos _ hα) (cots_pos _ hβ) hs
  have hc := h.coord hσ
  obtain ⟨e, he⟩ := h.perm
  set c := spos A B σ !₂[0, cotAt (T β A₀ a₀ t) l] with hcd
  have hn : ∀ i, ‖c - ![A, B, T β A₀ a₀ t l] i‖ =
      edgeH A B * √(1 + cotAt (T β A₀ a₀ t) l ^ 2) := fun i ↦ by
    rw [hc i, hcd, spos_eq, spos_eq, norm_pos_sub (edgeH_pos hAB)]
    congr 1
    fin_cases i
    exacts [c0, c1, c2]
  have hcc : IsCC (T β A₀ a₀ t) c := by
    have h1 : ∀ i, ‖c - T β A₀ a₀ t i‖ = edgeH A B * √(1 + cotAt (T β A₀ a₀ t) l ^ 2) := fun i ↦ by
      have h2 := hn (e.symm i)
      rwa [he, Function.comp_apply, Equiv.apply_symm_apply] at h2
    exact fun i ↦ by rw [h1, h1]
  have hex : ∃ c, IsCC (T β A₀ a₀ t) c := ⟨c, hcc⟩
  rw [cc, dite_eq_left hex]
  exact hex.choose_spec.unique (indep_of_orient (orient_T t)) hcc

/-! ### The size of the star -/

lemma exists_star : ∃ K : ℝ, 1 ≤ K ∧ ∀ α ∈ cots, ∀ β ∈ cots, ∀ i, ‖tv α β i - !₂[1, 0]‖ ≤ K := by
  have h1 : ((fun p : (ℝ × ℝ) × Fin 3 ↦ ‖tv p.1.1 p.1.2 p.2 - !₂[1, 0]‖) ''
      ((cots ×ˢ cots) ×ˢ univ)).Finite := ((cots_finite.prod cots_finite).prod finite_univ).image _
  obtain ⟨K, hK⟩ := h1.bddAbove
  exact ⟨max 1 K, le_max_left _ _,
    fun α hα β hβ i ↦ (hK ⟨((α, β), i), ⟨⟨hα, hβ⟩, mem_univ _⟩, rfl⟩).trans (le_max_right _ _)⟩

/-- The radius of the star of an edge, in units of half its length. -/
noncomputable def starK : ℝ := exists_star.choose

lemma one_le_starK : 1 ≤ starK := exists_star.choose_spec.1

section Pair

variable {δ Cδ : ℝ} {F : ℝ² → ℝ} {V : ℝ² → ℝ²} {R : Region}

/-- The frame at an endpoint of an edge. -/
noncomputable def eframe (F : ℝ² → ℝ) (V : ℝ² → ℝ²) (β : ℝ² → ℝ) (A B : ℝ²) : GFrame :=
  cframe F V starK A (edgeH A B) (β A)

/-- The error in the normalized values at the vertices. -/
noncomputable def err (δ a₀ : ℝ) : ℝ := 1000 * starK ^ 2 * (δ + a₀)

lemma vertex_pos (hA : 0 < R.A) (ha : 0 < a₀) (hβ : ∀ z w, |R.β z - R.β w| ≤ R.A * ‖z - w‖)
    (t : Idx R.β R.A a₀) (i : Fin 3) : 0 < R.β (T R.β R.A a₀ t i) := by
  have h1 : T R.β R.A a₀ t i ∈ ⋃ t, tri (T R.β R.A a₀ t) :=
    mem_iUnion.2 ⟨t, subset_convexHull ℝ _ (mem_range_self i)⟩
  rwa [iUnion_T hA ha hβ] at h1

/-- **The size of the triangles** at an edge. -/
theorem edge_size (h : Admissible δ Cδ F V R) (ha : 0 < a₀)
    (ha' : a₀ * (2 * starK) ≤ 1) {t : Idx R.β R.A a₀} {l : Fin 3} {A B : ℝ²} (hE : AtEdge t l A B) :
    0 < R.β A ∧ A ∈ R.Ω ∧ 2 * (edgeH A B * R.A) ≤ a₀ * R.β A ∧ starK * edgeH A B * R.A ≤ R.β A / 4 ∧
      ∀ i, T R.β R.A a₀ t i ∈ closedBall A (starK * edgeH A B) := by
  have hA := h.A_pos
  have hK := one_le_starK
  obtain ⟨hAB, h0, hα, hβ, -⟩ := hE.facts
  have hl := edgeH_pos hAB
  obtain ⟨k, hk⟩ : ∃ k, A = T R.β R.A a₀ t k := by
    rcases hE with ⟨h1, -⟩ | ⟨h1, -⟩
    exacts [⟨_, h1⟩, ⟨_, h1⟩]
  obtain ⟨k', hk'⟩ : ∃ k, B = T R.β R.A a₀ t k := by
    rcases hE with ⟨-, h1⟩ | ⟨-, h1⟩
    exacts [⟨_, h1⟩, ⟨_, h1⟩]
  have hβA : 0 < R.β A := hk ▸ vertex_pos hA ha h.β_lip t k
  have hAΩ : A ∈ R.Ω := by
    by_contra hcon
    rw [h.β_zero A hcon] at hβA
    exact lt_irrefl _ hβA
  -- the length of the edge
  have hsize : 2 * (edgeH A B * R.A) ≤ a₀ * R.β A := by
    have h1 := (size_T hA.le ha.le h.β_lip t (z := A)
      (hk ▸ subset_convexHull ℝ _ (mem_range_self k))).1
    have h2 : ‖A - B‖ ≤ 2 * (2 : ℝ) ^ t.1.1.1 := by
      rw [hk, hk']
      exact norm_sub_le_of_mem (piece_mem _ _ _) (piece_mem _ _ _)
    have h3 : edgeH A B ≤ (2 : ℝ) ^ t.1.1.1 := by
      rw [edgeH]
      linarith
    have h4 : edgeH A B * R.A ≤ (2 : ℝ) ^ t.1.1.1 * R.A := by gcongr
    linarith
  have hKl : starK * edgeH A B * R.A ≤ R.β A / 4 := by
    have h1 : starK * (2 * (edgeH A B * R.A)) ≤ starK * (a₀ * R.β A) := by gcongr
    have h2 : a₀ * (2 * starK) * R.β A ≤ 1 * R.β A := by gcongr
    linarith
  -- the vertices are in the star
  obtain ⟨e, he⟩ := hE.perm
  obtain ⟨σ, hσ⟩ : ∃ σ, OnSideOf σ A B (T R.β R.A a₀ t l) := by
    rcases lt_or_gt_of_ne h0 with h1 | h1
    exacts [⟨true, h1⟩, ⟨false, h1⟩]
  have hball : ∀ i, T R.β R.A a₀ t i ∈ closedBall A (starK * edgeH A B) := by
    intro i
    have h1 := hE.coord hσ (e.symm i)
    have h2 := hE.coord hσ 0
    rw [he, Function.comp_apply, Equiv.apply_symm_apply] at h1
    change A = _ at h2
    have h3 : ‖T R.β R.A a₀ t i - A‖ = ‖spos A B σ (tv (ctg A B (T R.β R.A a₀ t l))
        (ctg B (T R.β R.A a₀ t l) A) (e.symm i)) - spos A B σ (tv (ctg A B (T R.β R.A a₀ t l))
        (ctg B (T R.β R.A a₀ t l) A) 0)‖ := by rw [← h1, ← h2]
    rw [mem_closedBall, dist_eq_norm, h3, spos_eq, spos_eq, norm_pos_sub hl, mul_comm]
    exact mul_le_mul_of_nonneg_right (exists_star.choose_spec.2 _ hα _ hβ _) hl.le
  exact ⟨hβA, hAΩ, hsize, hKl, hball⟩

/-- **The normalized pair is close to the reference** in the star of an edge. -/
theorem star_near (h : Admissible δ Cδ F V R) (hδ : 0 ≤ δ) (ha : 0 < a₀)
    (ha' : a₀ * (2 * starK) ≤ 1) {t : Idx R.β R.A a₀} {l : Fin 3} {A B : ℝ²} (hE : AtEdge t l A B)
    {z : ℝ²} (hz : z ∈ closedBall A (starK * edgeH A B)) :
      |(eframe F V R.β A B).S z (F z)| ≤ err δ a₀ ∧
      ‖(eframe F V R.β A B).T z (F z) (V z) - (edgeH A B)⁻¹ • z‖ ≤ err δ a₀ := by
  have hA := h.A_pos
  have hK := one_le_starK
  have hl := edgeH_pos hE.facts.1
  obtain ⟨hβA, hAΩ, hsize, hKl, -⟩ := edge_size h ha ha' hE
  obtain ⟨h1, h2⟩ := h.frame_near hδ hAΩ (by linarith) hl hKl _ hz
  have h3 : 1000 * starK * (δ + starK * edgeH A B * R.A / R.β A) ≤ err δ a₀ := by
    have h4 : starK * edgeH A B * R.A / R.β A ≤ starK * a₀ := by
      rw [div_le_iff₀ hβA]
      have : starK * (2 * (edgeH A B * R.A)) ≤ starK * (a₀ * R.β A) := by gcongr
      have h5 : 0 ≤ starK * (edgeH A B * R.A) := by positivity
      linarith
    rw [err]
    calc _ ≤ 1000 * starK * (starK * δ + starK * a₀) := by
          gcongr
          exact le_mul_of_one_le_left hδ hK
      _ = _ := by ring
  exact ⟨h1.trans h3, h2.trans h3⟩

/-- **The values at the vertices**, in the frame at an edge. -/
theorem vertex_near (h : Admissible δ Cδ F V R) (hδ : 0 ≤ δ) (ha : 0 < a₀)
    (ha' : a₀ * (2 * starK) ≤ 1) {t : Idx R.β R.A a₀} {l : Fin 3} {A B : ℝ²} (hE : AtEdge t l A B)
    (i : Fin 3) : 0 < R.β A ∧
      |(eframe F V R.β A B).S (T R.β R.A a₀ t i) (F (T R.β R.A a₀ t i))| ≤ err δ a₀ ∧
      ‖(eframe F V R.β A B).T (T R.β R.A a₀ t i) (F (T R.β R.A a₀ t i)) (V (T R.β R.A a₀ t i)) -
        (edgeH A B)⁻¹ • T R.β R.A a₀ t i‖ ≤ err δ a₀ := by
  obtain ⟨h1, -, -, -, h2⟩ := edge_size h ha ha' hE
  exact ⟨h1, star_near h hδ ha ha' hE (h2 i)⟩

/-! ### The values at the centers -/

/-- `(G, Z)` is the value at the circumcenter of `t`. -/
def IsCen (F : ℝ² → ℝ) (V : ℝ² → ℝ²) (t : Idx β A₀ a₀) (G : ℝ) (Z : ℝ²) : Prop :=
  IsCenter (T β A₀ a₀ t) (F ∘ T β A₀ a₀ t) (V ∘ T β A₀ a₀ t) (cc (T β A₀ a₀ t)) G Z

lemma IsCen.unique {t : Idx β A₀ a₀} {G G' : ℝ} {Z Z' : ℝ²} (h : IsCen F V t G Z)
    (h' : IsCen F V t G' Z') : G = G' ∧ Z = Z' :=
  IsCenter.unique (indep_of_orient (orient_T t)) (sum_lam (orient_T t) _).1
    (sum_lam (orient_T t) _).2 h h'

/-- **The centers.** The value exists, and it is close to the reference in the frame at any edge. -/
theorem exists_centers : ∃ K η : ℝ, 0 < K ∧ 0 < η ∧ ∀ (δ Cδ a₀ : ℝ) (F : ℝ² → ℝ) (V : ℝ² → ℝ²)
    (R : Region), Admissible δ Cδ F V R → 0 ≤ δ → 0 < a₀ → a₀ * (2 * starK) ≤ 1 →
    err δ a₀ < η → ∀ t : Idx R.β R.A a₀, ∃ (G : ℝ) (Z : ℝ²), IsCen F V t G Z ∧
      ∀ (l : Fin 3) (A B : ℝ²) (σ : Bool), AtEdge t l A B → OnSideOf σ A B (T R.β R.A a₀ t l) →
        |(eframe F V R.β A B).S (cc (T R.β R.A a₀ t)) G - √(1 + cotAt (T R.β R.A a₀ t) l ^ 2)| ≤
          K * err δ a₀ ∧
        ‖(eframe F V R.β A B).T (cc (T R.β R.A a₀ t)) G Z - (edgeM A B + edgeL A B
          (sideL σ !₂[0, cotAt (T R.β R.A a₀ t) l]))‖ ≤ K * err δ a₀ := by
  obtain ⟨K, η, hK, hη, H⟩ := unit_center cots_finite cots_pos
  refine ⟨K, η, hK, hη, fun δ Cδ a₀ F V R h hδ ha ha' herr t ↦ ?_⟩
  -- the statement for one edge
  have key : ∀ (l : Fin 3) (A B : ℝ²) (σ : Bool),
      AtEdge t l A B → OnSideOf σ A B (T R.β R.A a₀ t l) → ∃ (G : ℝ) (Z : ℝ²), IsCen F V t G Z ∧
      |(eframe F V R.β A B).S (cc (T R.β R.A a₀ t)) G - √(1 + cotAt (T R.β R.A a₀ t) l ^ 2)| ≤
      K * err δ a₀ ∧ ‖(eframe F V R.β A B).T (cc (T R.β R.A a₀ t)) G Z -
      (edgeM A B + edgeL A B (sideL σ !₂[0, cotAt (T R.β R.A a₀ t) l]))‖ ≤ K * err δ a₀ := by
    intro l A B σ hE hσ
    obtain ⟨hAB, h0, hα, hβ, hr⟩ := hE.facts
    have hs := ctg_sum h0
    rw [hr] at hs
    have hl := edgeH_pos hAB
    have hD := (vertex_near h hδ ha ha' hE 0).1
    set a := eframe F V R.β A B with ha0
    have al : a.l = edgeH A B := rfl
    have aD : a.D = R.β A := rfl
    have al0 : 0 < a.l := hl
    have aD0 : 0 < a.D := hD
    set q := ![A, B, T R.β R.A a₀ t l] with hq
    obtain ⟨e, he⟩ := hE.perm
    set L := (sideL σ).trans (edgeL A B) with hL
    have hqi : ∀ i, a.l⁻¹ • q i = edgeM A B +
        L (tv (ctg A B (T R.β R.A a₀ t l)) (ctg B (T R.β R.A a₀ t l) A) i) := fun i ↦ by
      have h1 : q i = _ := hE.coord hσ i
      rw [h1, spos_eq, al, inv_smul_pos hl.ne']
    have hci : a.l⁻¹ • cc (T R.β R.A a₀ t) = edgeM A B + L !₂[0, cotAt (T R.β R.A a₀ t) l] := by
      rw [cc_eq hE hσ, spos_eq, al, inv_smul_pos hl.ne']
    have hqe : ∀ i, q i = T R.β R.A a₀ t (e i) := fun i ↦ congrFun he i
    obtain ⟨G, Z, h1, h2, h3⟩ := H _ hα _ hβ _ ⟨_, _, _, t, l, rfl⟩ hs (edgeM A B) L
      (fun i ↦ a.S (q i) (F (q i))) (fun i ↦ a.T (q i) (F (q i)) (V (q i))) (err δ a₀) herr
      (fun i ↦ by rw [hqe]; exact (vertex_near h hδ ha ha' hE (e i)).2.1)
      (fun i ↦ by
        rw [← hqi, hqe]
        exact (vertex_near h hδ ha ha' hE (e i)).2.2)
    set c := cc (T R.β R.A a₀ t) with hc
    refine ⟨a.S' c G, a.T' c G Z, ?_, ?_, ?_⟩
    · rw [IsCen, ← isCenter_perm e, ← a.isCenter_iff al0 aD0, a.S_S' al0.ne' aD0.ne',
        a.T_T' al0.ne' aD0.ne', ← hc, hci]
      have e1 : (fun i ↦ a.l⁻¹ • (T R.β R.A a₀ t ∘ e) i) = fun i ↦ edgeM A B +
          L (tv (ctg A B (T R.β R.A a₀ t l)) (ctg B (T R.β R.A a₀ t l) A) i) := by
        rw [← he]
        exact funext hqi
      rw [e1]
      have e2 : ∀ i, (T R.β R.A a₀ t ∘ e) i = q i := fun i ↦ (hqe i).symm
      simp only [e2, Function.comp_apply, ← hqe]
      exact h1
    · rwa [a.S_S' al0.ne' aD0.ne']
    · rw [a.T_T' al0.ne' aD0.ne']
      exact h3
  have hE0 : AtEdge t 0 (T R.β R.A a₀ t (0 + 1)) (T R.β R.A a₀ t (0 + 2)) := .inl ⟨rfl, rfl⟩
  obtain ⟨σ, hσ⟩ : ∃ σ, OnSideOf σ (T R.β R.A a₀ t (0 + 1)) (T R.β R.A a₀ t (0 + 2))
      (T R.β R.A a₀ t 0) := by
    rcases lt_or_gt_of_ne hE0.facts.2.1 with h1 | h1
    exacts [⟨true, h1⟩, ⟨false, h1⟩]
  obtain ⟨G, Z, h1, -, -⟩ := key 0 _ _ σ hE0 hσ
  refine ⟨G, Z, h1, fun l A B σ hE hσ ↦ ?_⟩
  obtain ⟨G', Z', h1', h2, h3⟩ := key l A B σ hE hσ
  obtain ⟨rfl, rfl⟩ := h1.unique h1'
  exact ⟨h2, h3⟩

end Pair

end Dyadic

end Confinement
