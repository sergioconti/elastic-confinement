/-
Copyright (c) 2026 Sergio Conti, Francesco Maggi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sergio Conti, Francesco Maggi
-/
import Confinement.Mesh.Creases
import Confinement.Mesh.Lengths
import Confinement.Mesh.PairPeriodic
import Confinement.Mesh.SiteBase

/-!
# The sites

[CM], Section 4.3. The sites on the sides of all affine triangles. In the coordinates of the edge
the affine triangle is close to a reference triangle, which belongs to a finite set. So the relative
positions from `exists_sites_finite` satisfy the conditions (a) and (b), with a margin which scales
with the triangle. The key of a side depends only on the crease, therefore the sites of the two
triangles at a crease coincide. The order of the sites can be different in the two triangles.
-/

open Set Metric
open scoped RealInnerProductSpace

namespace Confinement

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)

/-! ### Similarities -/

lemma sp_pos (h : ℝ) (m : ℝ²) (L : ℝ² ≃ₗᵢ[ℝ] ℝ²) (P : Fin 3 → ℝ²) (t : Fin 3 → ℕ → ℝ) (l : Fin 3)
    (i : ℕ) : sp (pos h m L ∘ P) t l i = pos h m L (sp P t l i) := by
  simp only [sp, Function.comp_apply, pos, map_add, map_smul, map_sub]
  module

/-- Conditions (a) and (b) after a similarity. -/
lemma SiteOK.pos {c h : ℝ} (hh : 0 < h) (m : ℝ²) (L : ℝ² ≃ₗᵢ[ℝ] ℝ²) {N : ℕ} {P : Fin 3 → ℝ²}
    {t : Fin 3 → ℕ → ℝ} (H : SiteOK c N P t) : SiteOK (h ^ 2 * c) N (pos h m L ∘ P) t := by
  refine ⟨fun l k i j hf ↦ ?_, fun j hj z hz ↦ ?_⟩
  · rw [sp_pos, sp_pos, sp_pos, pos_sub, pos_sub, real_inner_smul_left, real_inner_smul_right,
      L.inner_map_map, ← mul_assoc, ← pow_two]
    exact mul_le_mul_of_nonneg_left (H.disk l k i j hf) (sq_nonneg h)
  · obtain ⟨w, w0, w1, rfl⟩ := mem_tri.1 hz
    have e : ∑ i, w i • (Confinement.pos h m L ∘ P) i = Confinement.pos h m L (∑ i, w i • P i) :=
      pos_sum h m L w1 P
    obtain ⟨a, ha⟩ := H.four j hj (∑ i, w i • P i) (mem_tri.2 ⟨w, w0, w1, rfl⟩)
    have hd : ∀ y y', dist (Confinement.pos h m L y) (Confinement.pos h m L y') = h * dist y y' :=
      fun y y' ↦ by
      rw [dist_eq_norm, norm_pos_sub hh, dist_eq_norm]
    refine ⟨a, ?_⟩
    rw [e, st, st, sp_pos, sp_pos, hd, hd, mul_pow, mul_pow, ← mul_sub, abs_mul,
      abs_of_nonneg (sq_nonneg h)]
    exact mul_le_mul_of_nonneg_left ha (sq_nonneg h)

namespace Dyadic

/-! ### The reference triangles -/

/-- The types of the sides. The sides between an endpoint and a node have two different types, for
the two nodes of an edge. -/
def sty (σ : Bool) : Option Bool → Fin 3 → Fin 5
  | some _ => ![0, 1, if σ then 2 else 3]
  | none => ![4, 3, 2]

/-- The orientation of a side. The side from a node to an endpoint is reversed in the triangle with
two nodes. -/
def sfl : Option Bool → Fin 3 → Bool
  | some _ => fun _ ↦ false
  | none => ![false, true, false]

lemma sty_injective (σ : Bool) (o : Option Bool) : Function.Injective (sty σ o) := by
  rcases o with _ | s <;> cases σ <;> simp only [sty] <;> decide

/-- The units at the vertices of the reference triangle. -/
noncomputable def rU (ρ : Bool → ℝ) (e : ℝ) (σ : Bool) (o : Option Bool) : Fin 3 → ℝ :=
  face (fun _ ↦ e) (fun _ ↦ 1) (uR ρ) σ o

variable {β : ℝ² → ℝ} {A₀ a₀ : ℝ}

lemma endOf_ep (s : Bool) (p : Ed β A₀ a₀) : EndOf (ep s p) p := by
  rw [ep]
  split_ifs
  exacts [.inl rfl, .inr rfl]

/-- The unit at the endpoint, divided by half the length of the edge. -/
noncomputable def eρ (q : Fc β A₀ a₀) : ℝ :=
  vl β A₀ a₀ (ep (en q) q.1) / edgeH (eA q.1) (eB q.1)

/-- The keys of the sides of the affine triangle `q`. -/
noncomputable def qkey (q : Fc β A₀ a₀) : Fin 3 → Key × Bool :=
  keyOf (uf q) (rU (rh q.1) (eρ q) (side q.1) q.2) (sty (side q.1) q.2) (sfl q.2)

/-- The relative positions of the sites on the sides of `q`. -/
noncomputable def qt (N : ℕ) (x : Key × ℕ → ℝ) (q : Fc β A₀ a₀) (l : Fin 3) (i : ℕ) : ℝ :=
  pr N x (qkey q l) i

lemma norm_uM (w w' : Bool → ℝ) (σ : Bool) : ‖uM w σ - uM w' σ‖ = |w σ - w' σ| := by
  have e : uM w σ - uM w' σ = !₂[0, bs σ * (w σ - w' σ)] := by
    ext i
    fin_cases i
    · simp [uM]
    · simp [uM]
      ring
  rw [e, EuclideanSpace.norm_eq, Fin.sum_univ_two]
  simp [Real.sqrt_sq_eq_abs, bs_abs]

/-- **[CM], Section 4.3, the sites.** There are relative positions, which depend only on the keys,
such that (a) and (b) hold with a uniform margin in all affine triangles of all triangulations, if
the nodes are close to those of the reference pair. -/
theorem exists_sites : ∃ (N : ℕ) (x : Key × ℕ → ℝ) (c η : ℝ), 1 ≤ N ∧ 0 < c ∧ 0 < η ∧
    ∀ (β : ℝ² → ℝ) (A₀ a₀ : ℝ), 0 < A₀ → 0 < a₀ → a₀ < 1 / 2 → (∀ z w, |β z - β w| ≤ A₀ * ‖z - w‖) →
    ∀ (Y : Coord β A₀ a₀) (q : Fc β A₀ a₀), (∀ σ, |Y.wh q.1 σ - uW (rh q.1) σ| < η) →
      (∀ l, ∀ i ≤ N, qt N x q l i < qt N x q l (i + 1)) ∧
      SiteOK (edgeH (eA q.1) (eB q.1) ^ 2 * c) N (Y.S q) (qt N x q) := by
  obtain ⟨I, hI⟩ : ∃ I : Set ((Bool → ℝ) × ℝ × Bool × Option Bool),
      I = (univ.pi fun _ ↦ cots) ×ˢ rats ×ˢ univ := ⟨_, rfl⟩
  have hfin : I.Finite :=
    hI ▸ (Set.Finite.pi fun _ ↦ cots_finite).prod (rats_finite.prod finite_univ)
  have : Finite I := hfin
  have hm : ∀ v : I, (∀ σ, 0 < v.1.1 σ) ∧ 0 < v.1.2.1 := fun v ↦ by
    have h : v.1 ∈ (univ.pi fun _ ↦ cots) ×ˢ rats ×ˢ univ := hI ▸ v.2
    exact ⟨fun σ ↦ cots_pos _ (h.1 σ (mem_univ _)), h.2.1.1⟩
  obtain ⟨N, x, c, η, hN, hc, hη, H⟩ := exists_sites_finite
    (fun v : I ↦ face uE (uM (uW v.1.1)) (uC v.1.1) v.1.2.2.1 v.1.2.2.2)
    (fun v ↦ rU v.1.1 v.1.2.1 v.1.2.2.1 v.1.2.2.2)
    (fun v ↦ orient_ne_of_indep (indep_face
      (fun σ ↦ ⟨uW_pos (hm v).1 σ, uW_lt (hm v).1 σ⟩) _ _))
    (fun v l ↦ face_rel (r := fun x (_ : ℝ) ↦ 0 < x) (e' := 0) (m' := 0) (c' := 0)
      (fun _ ↦ (hm v).2) (fun _ ↦ one_pos)
      (fun σ ↦ zero_lt_one.trans (one_lt_uR (hm v).1 σ)) _ _ l)
    (fun v ↦ sty v.1.2.2.1 v.1.2.2.2) (fun v ↦ sfl v.1.2.2.2) fun v ↦ sty_injective _ _
  refine ⟨N, x, c, η, hN, hc, hη, fun β A₀ a₀ hA ha ha' hβ Y q hY ↦ ?_⟩
  have hmem : (rh q.1, eρ q, side q.1, q.2) ∈ I := by
    rw [hI]
    exact ⟨fun σ _ ↦ eC_mem _, (vl_spec hA ha ha' hβ (endOf_ep _ _)).2, mem_univ _⟩
  obtain ⟨h1, h2⟩ := H ⟨_, hmem⟩
  refine ⟨h1, ?_⟩
  have h3 := h2 (face uE (uM (Y.wh q.1)) (uC (rh q.1)) (side q.1) q.2) fun k ↦
    face_rel (r := fun x y : ℝ² ↦ dist x y < η) (fun s ↦ (dist_self _).trans_lt hη)
      (fun σ ↦ by
        rw [dist_eq_norm, norm_uM]
        exact hY σ) (fun s ↦ (dist_self _).trans_lt hη) _ _ k
  have h4 := h3.pos (edgeH_e_pos q.1) (edgeM (eA q.1) (eB q.1)) (edgeL (eA q.1) (eB q.1))
  rw [show Y.S q = _ ∘ _ from funext (Y.S_coord hA ha ha' hβ q)]
  exact h4

/-! ### The keys of the sides -/

/-- The key of a side as a function of its two endpoints. -/
noncomputable def skey : Vert β A₀ a₀ → Vert β A₀ a₀ → Key × Bool
  | .inr (.inl p), .inr (.inr _) => ((0, 1 / (rh p (side p) - uW (rh p) (side p)),
      uR (rh p) (side p) / (rh p (side p) - uW (rh p) (side p))), false)
  | .inr (.inr t), .inl x => ((1, 1, vl β A₀ a₀ x / ‖cc (T β A₀ a₀ t) - x‖), false)
  | .inl x, .inr (.inl p) => ((if side p then 2 else 3, vl β A₀ a₀ x / edgeH (eA p) (eB p) /
      √(1 + uW (rh p) (side p) ^ 2), 1 / √(1 + uW (rh p) (side p) ^ 2)), false)
  | .inr (.inl p), .inl x => ((if side p then 2 else 3, vl β A₀ a₀ x / edgeH (eA p) (eB p) /
      √(1 + uW (rh p) (side p) ^ 2), 1 / √(1 + uW (rh p) (side p) ^ 2)), true)
  | .inr (.inl p), .inr (.inl _) => ((4, 1 / (uW (rh p) true + uW (rh p) false),
      1 / (uW (rh p) true + uW (rh p) false)), false)
  | _, _ => ((0, 0, 0), false)

section

variable (hA : 0 < A₀) (ha : 0 < a₀) (ha' : a₀ < 1 / 2) (hβ : ∀ z w, |β z - β w| ≤ A₀ * ‖z - w‖)

include hA ha ha' hβ

omit hA ha ha' hβ in
/-- The lengths of the sides of the reference triangles. -/
lemma ref_len {ρ : Bool → ℝ} (hρ : ∀ σ, 0 < ρ σ) (s σ : Bool) :
    ‖uC ρ σ - uM (uW ρ) σ‖ = ρ σ - uW ρ σ ∧ ‖uE s - uC ρ σ‖ = uR ρ σ ∧
    ‖uM (uW ρ) σ - uE s‖ = √(1 + uW ρ σ ^ 2) ∧
    ‖uM (uW ρ) false - uM (uW ρ) true‖ = uW ρ true + uW ρ false := by
  have h1 := uW_lt hρ σ
  have h2 := uW_pos hρ true
  have h3 := uW_pos hρ false
  refine ⟨?_, ?_, ?_, ?_⟩
  · refine (norm_uM ρ (uW ρ) σ).trans ?_
    rw [abs_of_pos (by linarith)]
  · rw [EuclideanSpace.norm_eq, uR, Fin.sum_univ_two, Real.norm_eq_abs, Real.norm_eq_abs, sq_abs,
      sq_abs]
    simp only [uE, uC, PiLp.sub_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one]
    congr 1
    linear_combination bs_sq s + ρ σ ^ 2 * bs_sq σ
  · rw [EuclideanSpace.norm_eq, Fin.sum_univ_two, Real.norm_eq_abs, Real.norm_eq_abs, sq_abs,
      sq_abs]
    simp only [uE, uM, PiLp.sub_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one]
    congr 1
    linear_combination bs_sq s + uW ρ σ ^ 2 * bs_sq σ
  · have e : uM (uW ρ) false - uM (uW ρ) true = !₂[0, -(uW ρ true + uW ρ false)] := by
      ext i
      fin_cases i
      · simp [uM]
      · simp [uM, bs]
        ring
    rw [e, EuclideanSpace.norm_eq, Fin.sum_univ_two]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, norm_zero,
      norm_neg]
    rw [zero_pow two_ne_zero, zero_add, Real.sqrt_sq (norm_nonneg _), Real.norm_of_nonneg]
    linarith

omit hA ha ha' hβ in
/-- The distance between the center and an endpoint. -/
lemma dist_center (p : Ed β A₀ a₀) (s : Bool) : ‖cc (T β A₀ a₀ p.1) - ep s p‖ =
    edgeH (eA p) (eB p) * uR (rh p) (side p) := by
  rw [ep_coord, cc_coord_e rfl rfl, ← rh_side p, norm_sub_rev,
    ← (ref_len (rh_pos p) s (side p)).2.1]
  exact norm_pos_sub (edgeH_e_pos p) _ _ _ _

/-- **The key depends only on the endpoints of the side.** -/
theorem qkey_eq (q : Fc β A₀ a₀) (l : Fin 3) : qkey q l = skey (vid q (l + 1)) (vid q (l + 2)) := by
  obtain ⟨p, _ | s⟩ := q
  · have hsd : ∀ σ, side (sd σ p) = σ ∧ rh (sd σ p) = rh p ∧
        edgeH (eA (sd σ p)) (eB (sd σ p)) = edgeH (eA p) (eB p) := fun σ ↦
      ⟨side_sd hA ha ha' hβ σ p, funext fun τ ↦ by rw [rh, rh, sd_sd hA ha ha' hβ],
        by rw [(sd_ends hA ha ha' hβ σ p).1, (sd_ends hA ha ha' hβ σ p).2]⟩
    obtain ⟨t1, t2, t3⟩ := hsd true
    obtain ⟨f1, f2, f3⟩ := hsd false
    revert l
    refine forall_three ?_ ?_ ?_
    · have h := (ref_len (rh_pos p) (side p) true).2.2.2
      change ((4, 1 / ‖uM (uW (rh p)) false - uM (uW (rh p)) true‖,
        1 / ‖uM (uW (rh p)) false - uM (uW (rh p)) true‖), false) = skey (.inr (.inl (sd true p)))
          (.inr (.inl (sd false p)))
      rw [h, skey, t2]
    · have h := (ref_len (rh_pos p) (side p) false).2.2.1
      rw [norm_sub_rev] at h
      change ((3, eρ (p, none) / ‖uE (side p) - uM (uW (rh p)) false‖,
        1 / ‖uE (side p) - uM (uW (rh p)) false‖), true) = skey (.inr (.inl (sd false p)))
          (.inl (ep (side p) p))
      rw [h, skey, f1, f2, f3]
      rfl
    · have h := (ref_len (rh_pos p) (side p) true).2.2.1
      change ((2, eρ (p, none) / ‖uM (uW (rh p)) true - uE (side p)‖,
        1 / ‖uM (uW (rh p)) true - uE (side p)‖), false) = skey (.inl (ep (side p) p))
          (.inr (.inl (sd true p)))
      rw [h, skey, t1, t2, t3]
      rfl
  · obtain ⟨h1, h2, h3, -⟩ := ref_len (rh_pos p) s (side p)
    rw [vid_some]
    revert l
    refine forall_three ?_ ?_ ?_
    · change ((0, 1 / ‖uC (rh p) (side p) - uM (uW (rh p)) (side p)‖,
        uR (rh p) (side p) / ‖uC (rh p) (side p) - uM (uW (rh p)) (side p)‖), false) =
          skey (.inr (.inl p)) (.inr (.inr p.1))
      rw [h1, skey]
    · have hR := one_lt_uR (rh_pos p) (side p)
      change ((1, uR (rh p) (side p) / ‖uE s - uC (rh p) (side p)‖,
        eρ (p, some s) / ‖uE s - uC (rh p) (side p)‖), false) =
          skey (.inr (.inr p.1)) (.inl (ep s p))
      rw [h2, skey, dist_center, div_self (by linarith), eρ, div_div]
      rfl
    · change ((if side p then 2 else 3, eρ (p, some s) / ‖uM (uW (rh p)) (side p) - uE s‖,
        1 / ‖uM (uW (rh p)) (side p) - uE s‖), false) = skey (.inl (ep s p)) (.inr (.inl p))
      rw [h3, skey]
      rfl

omit hA ha ha' hβ in
lemma fin_three (l : Fin 3) : l = 0 ∨ l = 1 ∨ l = 2 := by
  revert l
  decide

/-- Only the sides between an endpoint and a node can have different orientations in two affine
triangles. -/
lemma key_swap {q q' : Fc β A₀ a₀} {l m : Fin 3} (h1 : vid q (l + 1) = vid q' (m + 2))
    (h2 : vid q (l + 2) = vid q' (m + 1)) : qkey q l = ((qkey q' m).1, !(qkey q' m).2) := by
  have key : ∀ x p, (vid q (l + 1) = .inl x ∧ vid q (l + 2) = .inr (.inl p) ∨
      vid q (l + 1) = .inr (.inl p) ∧ vid q (l + 2) = .inl x) →
        qkey q l = ((qkey q' m).1, !(qkey q' m).2) := fun x p h ↦ by
    rw [qkey_eq hA ha ha' hβ, qkey_eq hA ha ha' hβ, ← h1, ← h2]
    rcases h with ⟨e1, e2⟩ | ⟨e1, e2⟩ <;> rw [e1, e2] <;> rfl
  -- the vertices of `q'` in the order of the side
  have hq' : ∀ (p : Ed β A₀ a₀) (u : Ed β A₀ a₀ ⊕ Idx β A₀ a₀), vid q' (m + 2) = .inr (.inl p) →
      vid q' (m + 1) = .inr u → q'.2 = none ∧ p = sd false q'.1 ∧ u = .inl (sd true q'.1) := by
    obtain ⟨p', _ | s'⟩ := q'
    · rw [vid_none]
      clear h1 h2 key
      intro p u a b
      rcases fin_three m with rfl | rfl | rfl <;> cases a <;> cases b
      exact ⟨rfl, rfl, rfl⟩
    · rw [vid_some]
      clear h1 h2 key
      intro p u a b
      rcases fin_three m with rfl | rfl | rfl <;> cases a
      cases b
  have hq2 : ∀ (t : Idx β A₀ a₀) (x : ℝ²), vid q' (m + 2) = .inr (.inr t) →
      vid q' (m + 1) = .inl x → False := by
    obtain ⟨p', _ | s'⟩ := q'
    · rw [vid_none]
      clear h1 h2 key hq'
      intro t x a b
      rcases fin_three m with rfl | rfl | rfl <;> cases a
    · rw [vid_some]
      clear h1 h2 key hq'
      intro t x a b
      rcases fin_three m with rfl | rfl | rfl <;> cases a
      cases b
  obtain ⟨p, _ | s⟩ := q
  · rw [vid_none] at h1 h2 key
    rcases fin_three l with rfl | rfl | rfl
    · obtain ⟨-, e1, e2⟩ := hq' _ _ h1.symm h2.symm
      exact absurd (eq_of_sd hA ha ha' hβ e1).1 (by decide)
    · exact key _ _ (.inr ⟨rfl, rfl⟩)
    · exact key _ _ (.inl ⟨rfl, rfl⟩)
  · rw [vid_some] at h1 h2 key
    rcases fin_three l with rfl | rfl | rfl
    · obtain ⟨-, -, e⟩ := hq' _ _ h1.symm h2.symm
      cases e
    · exact (hq2 _ _ h1.symm h2.symm).elim
    · exact key _ _ (.inl ⟨rfl, rfl⟩)

/-- **The sites on a common side coincide**, up to the order. -/
theorem sites_common (Y : Coord β A₀ a₀) {q q' : Fc β A₀ a₀} {l m : Fin 3} (N : ℕ)
    (x : Key × ℕ → ℝ) (h : SameEdge (Y.S q) (Y.S q') l m) {i : ℕ} (hi : i ≤ N) : ∃ j ≤ N,
    (sp (Y.S q) (qt N x q) l i = sp (Y.S q') (qt N x q') m j ∧
      sp (Y.S q) (qt N x q) l (i + 1) = sp (Y.S q') (qt N x q') m (j + 1)) ∨
    (sp (Y.S q) (qt N x q) l i = sp (Y.S q') (qt N x q') m (j + 1) ∧
      sp (Y.S q) (qt N x q) l (i + 1) = sp (Y.S q') (qt N x q') m j) := by
  rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · have hk : qkey q l = qkey q' m := by
      rw [qkey_eq hA ha ha' hβ, qkey_eq hA ha ha' hβ, Y.vid_eq hA ha ha' hβ h1,
        Y.vid_eq hA ha ha' hβ h2]
    have key : ∀ i, sp (Y.S q) (qt N x q) l i = sp (Y.S q') (qt N x q') m i := fun i ↦ by
      rw [sp, sp, h1, h2, qt, qt, hk]
    exact ⟨i, hi, .inl ⟨key _, key _⟩⟩
  · have hk := key_swap hA ha ha' hβ (Y.vid_eq hA ha ha' hβ h1) (Y.vid_eq hA ha ha' hβ h2)
    have key : ∀ i ≤ N + 1,
        sp (Y.S q) (qt N x q) l i = sp (Y.S q') (qt N x q') m (N + 1 - i) := fun i hi ↦ by
      have e : qt N x q l i = 1 - qt N x q' m (N + 1 - i) := by
        rw [qt, qt, hk]
        exact pr_flip x _ _ hi
      rw [sp, sp, h1, h2, e]
      module
    refine ⟨N - i, by omega, .inr ⟨?_, ?_⟩⟩
    · rw [key i (by omega), show N + 1 - i = N - i + 1 by omega]
    · rw [key (i + 1) (by omega), show N + 1 - (i + 1) = N - i by omega]

/-! ### Translations -/

omit hA ha ha' hβ in
lemma vl_add {v : ℝ²} (hs : ∀ t : Idx β A₀ a₀, ∃ t', Shift v t t') (hs' :
    ∀ t : Idx β A₀ a₀, ∃ t', Shift (-v) t t') (x : ℝ²) : vl β A₀ a₀ (x + v) = vl β A₀ a₀ x := by
  have hsub : ∀ (v : ℝ²), (∀ t : Idx β A₀ a₀, ∃ t', Shift v t t') → ∀ (x : ℝ²) h,
      (∃ p : Ed β A₀ a₀, EndOf x p ∧ h = edgeH (eA p) (eB p)) →
        ∃ p : Ed β A₀ a₀, EndOf (x + v) p ∧ h = edgeH (eA p) (eB p) := by
    rintro v hs x h ⟨⟨t, l⟩, hx, rfl⟩
    obtain ⟨t', ht⟩ := hs t
    obtain ⟨h1, h2, -⟩ := ht.ends l
    refine ⟨(t', l), ?_, ?_⟩
    · rcases hx with hx | hx
      exacts [.inl (by rw [h1, hx]), .inr (by rw [h2, hx])]
    · rw [h1, h2, edgeH, edgeH, add_sub_add_right_eq_sub]
  rw [vl, vl]
  congr 1
  ext h
  refine ⟨fun hh ↦ ?_, hsub v hs x h⟩
  have h1 := hsub (-v) hs' _ h hh
  rwa [add_neg_cancel_right] at h1

/-- **The relative positions are invariant under translations.** -/
theorem qkey_shift {v : ℝ²} (hs : ∀ t : Idx β A₀ a₀, ∃ t', Shift v t t')
    (hs' : ∀ t : Idx β A₀ a₀, ∃ t', Shift (-v) t t') {t t' : Idx β A₀ a₀} (h : Shift v t t')
    (l : Fin 3) (o : Option Bool) : qkey ((t', l), o) = qkey ((t, l), o) := by
  obtain ⟨h1, h2, -, h3, -⟩ := h.ends l
  have h4 := h.rh_eq hA ha ha' hβ hs l
  have h5 : en (((t', l), o) : Fc β A₀ a₀) = en (((t, l), o) : Fc β A₀ a₀) := by
    rw [en, en]
    exact congrArg o.getD h3
  have hρ : eρ (((t', l), o) : Fc β A₀ a₀) = eρ (((t, l), o) : Fc β A₀ a₀) := by
    rw [eρ, eρ, h5, h.ep_eq, vl_add hs hs', h1, h2, edgeH_add]
  rw [qkey, qkey, hρ, uf, uf, h3, h4]

end

end Dyadic

end Confinement
