/-
Copyright (c) 2026 Sergio Conti, Francesco Maggi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sergio Conti, Francesco Maggi
-/
import Confinement.Mesh.Nodes

/-!
# The length unit at a vertex

[CM], Section 4.3. At each vertex of the triangulation the first sites have the same distance on all
sides. As unit for this distance we use half the length of the shortest edge at the vertex. The
ratio with the length of any other edge at the same vertex belongs to a finite set, which does not
depend on the triangulation.
-/

open Set Metric
open scoped RealInnerProductSpace

namespace Confinement

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)

namespace Dyadic

variable {β : ℝ² → ℝ} {A₀ a₀ : ℝ}

/-- Half of the lengths of the edges, in units of the side of the square. -/
def lens : Set ℝ := {f | ∃ q ∈ mesh0 ++ mesh1 ++ mesh2 ++ mesh3, ∃ i j : Fin 3,
  f = ‖q.real i - q.real j‖ / 32}

lemma lens_finite : lens.Finite := by
  have h1 : (⋃ q ∈ {q | q ∈ mesh0 ++ mesh1 ++ mesh2 ++ mesh3},
      range fun p : Fin 3 × Fin 3 ↦ ‖q.real p.1 - q.real p.2‖ / 32).Finite :=
    (List.finite_toSet _).biUnion fun q _ ↦ finite_range _
  refine h1.subset ?_
  rintro _ ⟨q, hq, i, j, rfl⟩
  exact mem_iUnion₂.2 ⟨q, hq, (i, j), rfl⟩

lemma norm_place_sub {s : ℝ} (hs : 0 < s) (n : Fin 2 → ℤ) (f : Fin 2 → Bool) (x y : ℝ²) :
    ‖place s n f x - place s n f y‖ = s / 16 * ‖x - y‖ := by
  have h := inner_place (s := s) (n := n) (f := f) y x x
  rw [real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, ← mul_pow] at h
  exact (pow_left_inj₀ (norm_nonneg _) (by positivity) two_ne_zero).1 h

/-- The length of an edge is a power of two times a number in a finite set. -/
lemma edgeH_eq (p : Ed β A₀ a₀) : ∃ f ∈ lens, edgeH (eA p) (eB p) = (2 : ℝ) ^ p.1.1.1.1 * f := by
  obtain ⟨q, hq, h⟩ := shape_T p.1
  have key : ∀ i j, ‖T β A₀ a₀ p.1 i - T β A₀ a₀ p.1 j‖ / 2 =
      (2 : ℝ) ^ p.1.1.1.1 * (‖q.real i - q.real j‖ / 32) := fun i j ↦ by
    rw [h, Function.comp_apply, Function.comp_apply, norm_place_sub (by positivity)]
    ring
  rcases atEdge p with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rw [h1, h2, edgeH, key]
  exacts [⟨_, ⟨q, hq, _, _, rfl⟩, rfl⟩, ⟨_, ⟨q, hq, _, _, rfl⟩, rfl⟩]

lemma edgeH_e_pos (p : Ed β A₀ a₀) : 0 < edgeH (eA p) (eB p) := edgeH_pos (atEdge p).facts.1

/-- The ratios of the lengths of two edges with a common endpoint. -/
def rats : Set ℝ :=
  {r | 0 < r ∧ ∃ k ∈ Icc (-2 : ℤ) 2, ∃ f ∈ lens, ∃ g ∈ lens, r = (2 : ℝ) ^ k * f / g}

lemma rats_finite : rats.Finite := by
  have h1 : ((fun v : ℤ × ℝ × ℝ ↦ (2 : ℝ) ^ v.1 * v.2.1 / v.2.2) '' (Icc (-2 : ℤ) 2 ×ˢ
      lens ×ˢ lens)).Finite := ((finite_Icc _ _).prod (lens_finite.prod lens_finite)).image _
  refine h1.subset ?_
  rintro r ⟨-, k, hk, f, hf, g, hg, rfl⟩
  exact ⟨(k, f, g), ⟨hk, hf, hg⟩, rfl⟩

/-- `x` is an endpoint of the edge `p`. -/
def EndOf (x : ℝ²) (p : Ed β A₀ a₀) : Prop := x = eA p ∨ x = eB p

lemma EndOf.mem {x : ℝ²} {p : Ed β A₀ a₀} (h : EndOf x p) : x ∈ tri (T β A₀ a₀ p.1) := by
  have h1 : ∃ k, x = T β A₀ a₀ p.1 k := by
    rcases h with h | h <;> rcases atEdge p with ⟨a, b⟩ | ⟨a, b⟩
    exacts [⟨_, h.trans a⟩, ⟨_, h.trans a⟩, ⟨_, h.trans b⟩, ⟨_, h.trans b⟩]
  obtain ⟨k, rfl⟩ := h1
  exact subset_convexHull ℝ _ (mem_range_self k)

variable (β A₀ a₀) in
/-- Half the length of the shortest edge at the vertex `x`. -/
noncomputable def vl (x : ℝ²) : ℝ :=
  sInf {h | ∃ p : Ed β A₀ a₀, EndOf x p ∧ h = edgeH (eA p) (eB p)}

section

variable (hA : 0 < A₀) (ha : 0 < a₀) (ha' : a₀ < 1 / 2) (hβ : ∀ z w, |β z - β w| ≤ A₀ * ‖z - w‖)

include hA ha ha' hβ

lemma ratio_mem {x : ℝ²} {p q : Ed β A₀ a₀} (hp : EndOf x p) (hq : EndOf x q) :
    edgeH (eA q) (eB q) / edgeH (eA p) (eB p) ∈ rats := by
  have hle : ∀ p q : Ed β A₀ a₀, EndOf x p → EndOf x q → p.1.1.1.1 ≤ q.1.1.1.1 + 2 :=
    fun p q hp hq ↦ by
    have h1 := (size_T hA.le ha.le hβ p.1 hp.mem).1
    have h2 := (size_T hA.le ha.le hβ q.1 hq.mem).2
    have h3 : 0 < (2 : ℝ) ^ q.1.1.1.1 := by positivity
    have h4 : (2 : ℝ) ^ p.1.1.1.1 * A₀ < 4 * 2 ^ q.1.1.1.1 * A₀ := by
      have : a₀ * ((2 : ℝ) ^ q.1.1.1.1 * A₀) < 1 / 2 * ((2 : ℝ) ^ q.1.1.1.1 * A₀) := by gcongr
      linarith
    have h5 : (2 : ℝ) ^ p.1.1.1.1 < 2 ^ (q.1.1.1.1 + 2) := by
      rw [zpow_add₀ two_ne_zero, show (2 : ℝ) ^ (2 : ℤ) = 4 by norm_num]
      linarith [lt_of_mul_lt_mul_right h4 hA.le]
    exact ((zpow_lt_zpow_iff_right₀ one_lt_two).1 h5).le
  refine ⟨div_pos (edgeH_e_pos q) (edgeH_e_pos p), ?_⟩
  obtain ⟨f, hf, ef⟩ := edgeH_eq q
  obtain ⟨g, hg, eg⟩ := edgeH_eq p
  have h1 := hle p q hp hq
  have h2 := hle q p hq hp
  refine ⟨q.1.1.1.1 - p.1.1.1.1, ⟨by omega, by omega⟩, f, hf, g, hg, ?_⟩
  have h3 : 0 < (2 : ℝ) ^ p.1.1.1.1 := by positivity
  rw [ef, eg, zpow_sub₀ two_ne_zero]
  field_simp

/-- **The unit at a vertex.** -/
theorem vl_spec {x : ℝ²} {p : Ed β A₀ a₀} (hp : EndOf x p) :
    0 < vl β A₀ a₀ x ∧ vl β A₀ a₀ x / edgeH (eA p) (eB p) ∈ rats := by
  have hl := edgeH_e_pos p
  have hfin : {h | ∃ p : Ed β A₀ a₀, EndOf x p ∧ h = edgeH (eA p) (eB p)}.Finite := by
    refine (rats_finite.image fun r ↦ r * edgeH (eA p) (eB p)).subset ?_
    rintro _ ⟨q, hq, rfl⟩
    exact ⟨_, ratio_mem hA ha ha' hβ hp hq, div_mul_cancel₀ _ hl.ne'⟩
  have hne : {h | ∃ p : Ed β A₀ a₀, EndOf x p ∧ h = edgeH (eA p) (eB p)}.Nonempty := ⟨_, p, hp, rfl⟩
  obtain ⟨q, hq, e⟩ := hne.csInf_mem hfin
  rw [vl, e]
  exact ⟨edgeH_e_pos q, ratio_mem hA ha ha' hβ hp hq⟩

end

end Dyadic

end Confinement
