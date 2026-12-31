/-
Copyright (c) 2026 Sergio Conti, Francesco Maggi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sergio Conti, Francesco Maggi
-/
import Confinement.Mesh.Frame

/-!
# The triangles around a site

[CM], Section 4.5, the cyclic order. Each triangle at a site `s` defines a sector, spanned by the
vectors `a`, `b` from `s` to the two other vertices. There are finitely many of them, and `ρ` maps a
sector to the next one, which has the side `b` in common. If different sectors have disjoint
interiors, then `ρ` has one orbit only: the union of the sectors in an orbit, without `0`, is open
and closed in the plane without `0`, hence everything.
-/

open Set Topology
open scoped RealInnerProductSpace

namespace Confinement

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)

/-- The determinant. -/
def cr (a b : ℝ²) : ℝ := a 0 * b 1 - a 1 * b 0

lemma cr_eq (a b : ℝ²) : cr a b = ⟪GFrame.J a, b⟫ := by
  rw [GFrame.inner_two]
  change _ = -a 1 * b 0 + a 0 * b 1
  rw [cr]
  ring

lemma cr_swap (a b : ℝ²) : cr a b = -cr b a := by
  rw [cr, cr]
  ring

lemma cr_smul (a b : ℝ²) (c : ℝ) : cr a (c • b) = c * cr a b := by
  simp only [cr, PiLp.smul_apply, smul_eq_mul]
  ring

lemma cr_smul_left (a b : ℝ²) (c : ℝ) : cr (c • a) b = c * cr a b := by
  simp only [cr, PiLp.smul_apply, smul_eq_mul]
  ring

lemma cr_add (a b b' : ℝ²) : cr a (b + b') = cr a b + cr a b' := by
  simp only [cr, PiLp.add_apply]
  ring

lemma cr_add_left (a a' b : ℝ²) : cr (a + a') b = cr a b + cr a' b := by
  simp only [cr, PiLp.add_apply]
  ring

lemma cr_self (a : ℝ²) : cr a a = 0 := by
  rw [cr]
  ring

@[fun_prop] lemma continuous_cr {X : Type*} [TopologicalSpace X] {f g : X → ℝ²} (hf : Continuous f)
    (hg : Continuous g) : Continuous fun x ↦ cr (f x) (g x) := by
  unfold cr
  fun_prop

/-- A vector in the basis `a`, `b`. -/
lemma cr_basis (a b x : ℝ²) : cr a b • x = cr x b • a + cr a x • b := by
  ext i
  simp only [cr, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  revert i
  refine Fin.forall_fin_two.2 ⟨?_, ?_⟩ <;> ring

/-- The closed sector. -/
def cone (a b : ℝ²) : Set ℝ² := {x | 0 ≤ cr a x ∧ 0 ≤ cr x b}

/-- Its interior. -/
def ocone (a b : ℝ²) : Set ℝ² := {x | 0 < cr a x ∧ 0 < cr x b}

lemma isOpen_cr (a : ℝ²) : IsOpen {x | 0 < cr a x} :=
  isOpen_lt continuous_const (continuous_cr continuous_const continuous_id)

lemma isOpen_cr' (b : ℝ²) : IsOpen {x | 0 < cr x b} :=
  isOpen_lt continuous_const (continuous_cr continuous_id continuous_const)

lemma isClosed_cone (a b : ℝ²) : IsClosed (cone a b) :=
  (isClosed_le continuous_const (continuous_cr continuous_const continuous_id)).inter
    (isClosed_le continuous_const (continuous_cr continuous_id continuous_const))

lemma isOpen_ocone (a b : ℝ²) : IsOpen (ocone a b) :=
  (isOpen_cr a).inter (isOpen_cr' b)

lemma add_mem_ocone {a b x : ℝ²} (hab : 0 < cr a b) (hx : x ∈ cone a b) {ε : ℝ} (hε : 0 < ε) :
    x + ε • (a + b) ∈ ocone a b := by
  have h1 : 0 < ε * cr a b := mul_pos hε hab
  constructor
  · rw [cr_add, cr_smul, cr_add, cr_self, zero_add]
    linarith [hx.1]
  · rw [cr_add_left, cr_smul_left, cr_add_left, cr_self, add_zero]
    linarith [hx.2]

section

variable {D : Type*} [Finite D] {ρ : Equiv.Perm D} {a b : D → ℝ²}

omit [Finite D] in
/-- The union of the sectors is a neighborhood of each of its points except `0`. -/
lemma cone_nhds (h1 : ∀ h, 0 < cr (a h) (b h)) (h2 : ∀ h, a (ρ h) = b h) {O : Set D}
    (hO : ∀ h, h ∈ O ↔ ρ h ∈ O) {h : D} (hh : h ∈ O) {x : ℝ²} (hx : x ∈ cone (a h) (b h))
    (h0 : x ≠ 0) : (⋃ g ∈ O, cone (a g) (b g)) ∈ 𝓝 x := by
  have hb := cr_basis (a h) (b h) x
  rcases hx.1.eq_or_lt with e1 | e1
  · -- on the first side
    obtain ⟨g, hg⟩ : ∃ g, g = ρ.symm h := ⟨_, rfl⟩
    have hρ : ρ g = h := by rw [hg, Equiv.apply_symm_apply]
    have hgO : g ∈ O := (hO g).2 (hρ ▸ hh)
    have hag : b g = a h := by rw [← h2, hρ]
    rw [← e1, zero_smul, add_zero] at hb
    have e2 : 0 < cr x (b h) := lt_of_le_of_ne hx.2 fun e ↦ by
      rw [← e, zero_smul] at hb
      exact h0 ((smul_eq_zero.1 hb).resolve_left (h1 h).ne')
    have e3 : 0 < cr (a g) x := by
      have h3 : cr (a h) (b h) * cr (a g) x = cr x (b h) * cr (a g) (a h) := by
        rw [← cr_smul, hb, cr_smul]
      have h4 := h1 g
      rw [hag] at h4
      have h5 : 0 < cr (a h) (b h) * cr (a g) x := h3 ▸ mul_pos e2 h4
      exact (mul_pos_iff_of_pos_left (h1 h)).1 h5
    have n1 : {y : ℝ² | 0 < cr y (b h) ∧ 0 < cr (a g) y} ∈ 𝓝 x :=
      ((isOpen_cr' (b h)).inter (isOpen_cr (a g))).mem_nhds
        ⟨e2, e3⟩
    filter_upwards [n1] with y hy
    rcases le_total 0 (cr (a h) y) with h3 | h3
    · exact mem_biUnion hh ⟨h3, hy.1.le⟩
    · refine mem_biUnion hgO ⟨hy.2.le, ?_⟩
      rw [hag, cr_swap]
      linarith
  rcases hx.2.eq_or_lt with e2 | e2
  · -- on the second side
    have hgO : ρ h ∈ O := (hO h).1 hh
    rw [← e2, zero_smul, zero_add] at hb
    have e3 : 0 < cr x (b (ρ h)) := by
      have h3 : cr (a h) (b h) * cr x (b (ρ h)) = cr (a h) x * cr (b h) (b (ρ h)) := by
        rw [← cr_smul_left, hb, cr_smul_left]
      have h4 := h1 (ρ h)
      rw [h2] at h4
      have h5 : 0 < cr (a h) (b h) * cr x (b (ρ h)) := h3 ▸ mul_pos e1 h4
      exact (mul_pos_iff_of_pos_left (h1 h)).1 h5
    have n1 : {y : ℝ² | 0 < cr (a h) y ∧ 0 < cr y (b (ρ h))} ∈ 𝓝 x :=
      ((isOpen_cr (a h)).inter (isOpen_cr' (b (ρ h)))).mem_nhds
        ⟨e1, e3⟩
    filter_upwards [n1] with y hy
    rcases le_total 0 (cr y (b h)) with h3 | h3
    · exact mem_biUnion hh ⟨hy.1.le, h3⟩
    · refine mem_biUnion hgO ⟨?_, hy.2.le⟩
      rw [h2, cr_swap]
      linarith
  · filter_upwards [(isOpen_ocone (a h) (b h)).mem_nhds ⟨e1, e2⟩] with y hy
    exact mem_biUnion hh ⟨hy.1.le, hy.2.le⟩

/-- **The cyclic order.** -/
theorem one_orbit (h1 : ∀ h, 0 < cr (a h) (b h)) (h2 : ∀ h, a (ρ h) = b h)
    (h3 : ∀ h h' x, x ∈ ocone (a h) (b h) → x ∈ ocone (a h') (b h') → h = h') (h h' : D) :
    ∃ k : ℕ, (ρ ^ k) h = h' := by
  obtain ⟨O, hO⟩ : ∃ O : Set D, O = {g | ρ.SameCycle h g} := ⟨_, rfl⟩
  have hOρ : ∀ g, g ∈ O ↔ ρ g ∈ O := fun g ↦ by
    rw [hO]
    exact Equiv.Perm.sameCycle_apply_right.symm
  have hh : h ∈ O := by
    rw [hO]
    exact Equiv.Perm.SameCycle.refl _ _
  obtain ⟨C, hC⟩ : ∃ C, C = ⋃ g ∈ O, cone (a g) (b g) := ⟨_, rfl⟩
  have hcl : IsClosed C := by
    rw [hC]
    exact (toFinite O).isClosed_biUnion fun g _ ↦ isClosed_cone _ _
  have hn : ∀ x ∈ C, x ≠ 0 → C ∈ 𝓝 x := fun x hx h0 ↦ by
    rw [hC] at hx ⊢
    obtain ⟨g, hg, hxg⟩ := mem_iUnion₂.1 hx
    exact cone_nhds h1 h2 hOρ hg hxg h0
  have hopen : IsOpen (C \ {0}) := by
    refine isOpen_iff_mem_nhds.2 fun x hx ↦ ?_
    exact Filter.inter_mem (hn x hx.1 hx.2) (isOpen_compl_singleton.mem_nhds hx.2)
  have hconn : IsPreconnected ({0}ᶜ : Set ℝ²) := by
    refine (isConnected_compl_singleton_of_one_lt_rank ?_ 0).isPreconnected
    rw [← Module.finrank_eq_rank, finrank_euclideanSpace, Fintype.card_fin]
    exact_mod_cast one_lt_two
  have hne : ∀ g, a g + b g ≠ 0 := fun g e ↦ by
    have h4 : cr (a g) (a g + b g) = cr (a g) (b g) := by rw [cr_add, cr_self, zero_add]
    rw [e, cr] at h4
    have := h1 g
    rw [← h4] at this
    simp at this
  have hin : ∀ g, a g + b g ∈ ocone (a g) (b g) := fun g ↦ by
    have := add_mem_ocone (x := 0) (h1 g) ⟨by simp [cr], by simp [cr]⟩ one_pos
    rwa [zero_add, one_smul] at this
  have hall : ({0}ᶜ : Set ℝ²) ⊆ C \ {0} := by
    refine hconn.subset_left_of_subset_union hopen hcl.isOpen_compl ?_ (fun x hx ↦ ?_)
      ⟨a h + b h, hne h, ?_, hne h⟩
    · exact disjoint_left.2 fun x hx hx' ↦ hx' hx.1
    · by_cases hxC : x ∈ C
      · exact .inl ⟨hxC, hx⟩
      · exact .inr hxC
    · rw [hC]
      exact mem_biUnion hh ⟨(hin h).1.le, (hin h).2.le⟩
  -- a direction in the sector of `h'` belongs to a sector of the orbit
  have hx := (hall (hne h')).1
  rw [hC] at hx
  obtain ⟨g, hg, hxg⟩ := mem_iUnion₂.1 hx
  have hc : ContinuousAt (fun ε : ℝ ↦ (a h' + b h') + ε • (a g + b g)) 0 := by fun_prop
  have hev : ∀ᶠ ε in 𝓝 (0 : ℝ), (a h' + b h') + ε • (a g + b g) ∈ ocone (a h') (b h') := by
    refine hc.eventually ((isOpen_ocone _ _).mem_nhds ?_)
    beta_reduce
    rw [zero_smul, add_zero]
    exact hin h'
  obtain ⟨ε, hε, hε0⟩ := ((hev.filter_mono nhdsWithin_le_nhds).and self_mem_nhdsWithin :
    ∀ᶠ ε in 𝓝[>] (0 : ℝ), _ ∧ ε ∈ Ioi (0 : ℝ)).exists
  have e := h3 g h' _ (add_mem_ocone (h1 g) hxg hε0) hε
  rw [hO] at hg
  obtain ⟨k, -, hk⟩ := Equiv.Perm.SameCycle.exists_pow_eq' hg
  exact ⟨k, hk.trans e⟩

end

end Confinement
