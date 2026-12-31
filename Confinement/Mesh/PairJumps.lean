/-
Copyright (c) 2026 Sergio Conti, Francesco Maggi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sergio Conti, Francesco Maggi
-/
import Confinement.Mesh.PairBounds
import Confinement.Mesh.RefJumps

/-!
# The jumps of the gradient of the piecewise affine pair

[CM], Section 4.2. At each crease the jump of `∇G` is at least `β`.
-/

open Set Metric Topology
open scoped RealInnerProductSpace

namespace Confinement

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)

lemma norm_J (z : ℝ²) : ‖GFrame.J z‖ = ‖z‖ := by
  have h : ‖GFrame.J z‖ ^ 2 = ‖z‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, Fin.sum_univ_two]
    simp [GFrame.J]
    ring
  exact (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1 h

lemma J_smul (c : ℝ) (z : ℝ²) : GFrame.J (c • z) = c • GFrame.J z := GFrame.Jl.map_smul c z

namespace Dyadic

variable {β : ℝ² → ℝ} {A₀ a₀ : ℝ} {F : ℝ² → ℝ} {V : ℝ² → ℝ²}

/-- The types of creases between two affine triangles: between a node and a center, between a node
and an endpoint, between two nodes, and between an endpoint and a center. -/
inductive Crease : Fc β A₀ a₀ → Fc β A₀ a₀ → Prop
  | node_center (p : Ed β A₀ a₀) (s : Bool) : Crease (p, some s) (p, some !s)
  | node_endpoint (p : Ed β A₀ a₀) (s : Bool) : Crease (p, some s) (sd s p, none)
  | endpoint_node (p : Ed β A₀ a₀) (s : Bool) : Crease (sd s p, none) (p, some s)
  | node_node (p : Ed β A₀ a₀) : Crease (p, none) (opp p, none)
  | endpoint_center (t : Idx β A₀ a₀) (l l' : Fin 3) (s s' : Bool) (hl : l ≠ l')
      (hk : kE (((t, l), s) : Ed β A₀ a₀ × Bool) = kE (((t, l'), s') : Ed β A₀ a₀ × Bool)) :
      Crease ((t, l), some s) ((t, l'), some s')

/-- The linear part of the scalar on an affine triangle, in the original coordinates. -/
noncomputable def lin (F : ℝ² → ℝ) (V : ℝ² → ℝ²) (q : Fc β A₀ a₀) (g : ℝ² →L[ℝ] ℝ) :
    ℝ² →L[ℝ] ℝ := (eframe F V β (eA q.1) (eB q.1)).gOf (edgeL (eA q.1) (eB q.1)) g

lemma lin_apply (q : Fc β A₀ a₀) (g : ℝ² →L[ℝ] ℝ) (d : ℝ²) :
    lin F V q g d = β (eA q.1) * g ((edgeL (eA q.1) (eB q.1)).symm d) + ⟪dvec F (eA q.1), d⟫ := rfl

lemma rh_pos (p : Ed β A₀ a₀) (σ : Bool) : 0 < rh p σ := eC_pos _

/-- The gradient of the reference pair on the triangles with a center. -/
lemma Parts.outer {W : Values F V β A₀ a₀} {p : Ed β A₀ a₀} {s : Bool} {K ε : ℝ}
    {g₀ g : ℝ² →L[ℝ] ℝ} {A : ℝ² →L[ℝ] ℝ²} (h : Parts W (p, some s) K ε g₀ g A) (v : ℝ²) :
    g₀ v = bs s * v 0 + bs (side p) * ub (rh p) (side p) * v 1 :=
  ref_outer (rh_pos p) ((h.ref 1).trans (sub_zero _)) ((h.ref 2).trans (sub_zero _)) v

/-- The gradient of the reference pair on the triangles with two nodes. -/
lemma Parts.middle {W : Values F V β A₀ a₀} {p : Ed β A₀ a₀} {K ε : ℝ}
    {g₀ g : ℝ² →L[ℝ] ℝ} {A : ℝ² →L[ℝ] ℝ²} (h : Parts W (p, none) K ε g₀ g A) (v : ℝ²) :
    g₀ v = -bs (side p) * v 0 :=
  ref_middle (rh_pos p) ((h.ref 1).trans (sub_zero _)) ((h.ref 2).trans (sub_zero _)) v

/-- A jump in one frame. The derivative along the edge jumps by `2` for the reference pair. -/
lemma jump_same {q q' : Fc β A₀ a₀} (hA : eA q'.1 = eA q.1) (hB : eB q'.1 = eB q.1)
    (hD : 0 < β (eA q.1)) {g h g₀ h₀ : ℝ² →L[ℝ] ℝ} {ε : ℝ} (hg : ‖g - g₀‖ ≤ ε) (hh : ‖h - h₀‖ ≤ ε)
    (hε : 4 * ε ≤ 1) (s : Bool) (hg₀ : g₀ !₂[1, 0] = bs s) (hh₀ : h₀ !₂[1, 0] = -bs s) :
    β (eA q.1) ≤ ‖lin F V q g - lin F V q' h‖ := by
  set L := edgeL (eA q.1) (eB q.1) with hL
  obtain ⟨u, hu⟩ : ∃ u : ℝ², u = !₂[1, 0] := ⟨_, rfl⟩
  have hu1 : ‖u‖ = 1 := by simp [hu, EuclideanSpace.norm_eq, Fin.sum_univ_two]
  rw [← hu] at hg₀ hh₀
  have h1 := (lin F V q g - lin F V q' h).le_opNorm (L u)
  rw [L.norm_map, hu1, mul_one] at h1
  refine le_trans ?_ h1
  have e : (lin F V q g - lin F V q' h) (L u) = β (eA q.1) * (g u - h u) := by
    change lin F V q g (L u) - lin F V q' h (L u) = _
    rw [lin_apply, lin_apply, hA, hB]
    change β (eA q.1) * g (L.symm (L u)) + _ - (β (eA q.1) * h (L.symm (L u)) + _) = _
    rw [L.symm_apply_apply]
    ring
  rw [e, norm_mul, Real.norm_of_nonneg hD.le]
  refine le_mul_of_one_le_right hD.le ?_
  have h2 := (g - g₀).le_of_opNorm_le hg u
  have h3 := (h - h₀).le_of_opNorm_le hh u
  rw [hu1, mul_one] at h2 h3
  change |g u - g₀ u| ≤ ε at h2
  change |h u - h₀ u| ≤ ε at h3
  rw [Real.norm_eq_abs]
  have h4 := abs_add_three (g u - h u) (g₀ u - g u) (h u - h₀ u)
  rw [show g u - h u + (g₀ u - g u) + (h u - h₀ u) = 2 * bs s by rw [hg₀, hh₀]; ring,
    abs_sub_comm (g₀ u) (g u), abs_mul, bs_abs, abs_of_pos two_pos] at h4
  linarith

section

variable {δ Cδ : ℝ} {R : Region}

/-- The frames at two edges of one triangle are close to each other. -/
lemma frame_change (h : Good δ Cδ a₀ F V R) (t : Idx R.β R.A a₀) (l l' : Fin 3) :
    |R.β (eA ((t, l') : Ed R.β R.A a₀)) - R.β (eA ((t, l) : Ed R.β R.A a₀))| ≤
      starK * a₀ * R.β (eA ((t, l) : Ed R.β R.A a₀)) ∧
    ∀ d, |⟪dvec F (eA ((t, l) : Ed R.β R.A a₀)), d⟫ - ⟪dvec F (eA ((t, l') : Ed R.β R.A a₀)), d⟫| ≤
      4 * (starK * a₀) * R.β (eA ((t, l) : Ed R.β R.A a₀)) * ‖d‖ := by
  have hE := atEdge ((t, l) : Ed R.β R.A a₀)
  obtain ⟨hD, hΩ, h1, -, hball⟩ := edge_size h.adm h.a_pos h.a_le' hE
  have hA := h.adm.A_pos
  have hsK := one_le_starK
  have hy : eA ((t, l') : Ed R.β R.A a₀) ∈ closedBall (eA ((t, l) : Ed R.β R.A a₀))
      (starK * a₀ * (R.β (eA ((t, l) : Ed R.β R.A a₀)) / R.A)) := by
    rw [eA_eq ((t, l') : Ed R.β R.A a₀)]
    refine closedBall_subset_closedBall ?_ (hball (kA (t, l')))
    have hl := edgeH_pos hE.facts.1
    have h2 : edgeH (eA ((t, l) : Ed R.β R.A a₀)) (eB (t, l)) ≤
        a₀ * R.β (eA ((t, l) : Ed R.β R.A a₀)) / R.A := by
      rw [le_div_iff₀ hA]
      have := mul_pos hl hA
      linarith
    calc _ ≤ starK * (a₀ * R.β (eA ((t, l) : Ed R.β R.A a₀)) / R.A) := by gcongr
      _ = _ := by ring
  have ht : starK * a₀ < 1 := by
    have := h.a_le
    have := mul_pos (zero_lt_one.trans_le hsK) h.a_pos
    linarith
  refine ⟨h.adm.near hy, fun d ↦ ?_⟩
  have h3 := h.adm.fderiv_near hΩ ht hy
  rw [inner_grad, inner_grad, abs_sub_comm]
  exact (fderiv ℝ F (eA (t, l')) - fderiv ℝ F (eA (t, l))).le_of_opNorm_le h3 d

/-- The derivative orthogonal to the crease between an endpoint and a center. The sign is the
orientation of the endpoint, the center and the midpoint of the edge. -/
lemma parts_transv {W : Values F V β A₀ a₀} {p : Ed β A₀ a₀} {s : Bool}
    {K ε : ℝ} {g₀ g : ℝ² →L[ℝ] ℝ} {A : ℝ² →L[ℝ] ℝ²} (hq : Parts W (p, some s) K ε g₀ g A) {n : ℝ²}
    (hn : n = ‖cc (T β A₀ a₀ p.1) - ep s p‖⁻¹ • GFrame.J (cc (T β A₀ a₀ p.1) - ep s p)) :
    ‖n‖ = 1 ∧ ∃ τ b : ℝ, τ * τ = 1 ∧ 1 < b ∧
      0 < τ * orient (ep s p) (cc (T β A₀ a₀ p.1)) (mid p) ∧
      g₀ ((edgeL (eA p) (eB p)).symm n) = -τ * b := by
  have hAB := (atEdge p).facts.1
  have hl := edgeH_pos hAB
  have hρ := rh_pos p (side p)
  obtain ⟨b1, b2⟩ := ub_spec (rh_pos p) (side p)
  have hR := one_lt_uR (rh_pos p) (side p)
  have hR2 := uR_sq (rh p) (side p)
  have hc : cc (T β A₀ a₀ p.1) = epos (eA p) (eB p) (uC (rh p) (side p)) := by
    rw [cc_coord_e rfl rfl, uC, rh_side]
  rw [ep_coord, hc] at hn
  rw [ep_coord, hc, mid]
  obtain ⟨ℓ, hℓ⟩ : ∃ ℓ, ℓ = edgeH (eA p) (eB p) := ⟨_, rfl⟩
  rw [← hℓ] at hl
  obtain ⟨v, hv⟩ : ∃ v, v = uC (rh p) (side p) - uE s := ⟨_, rfl⟩
  have v0 : v 0 = -bs s := by simp [hv, uC, uE]
  have v1 : v 1 = bs (side p) * rh p (side p) := by simp [hv, uC, uE]
  have hw : epos (eA p) (eB p) (uC (rh p) (side p)) - epos (eA p) (eB p) (uE s) =
      ℓ • edgeL (eA p) (eB p) v := by
    rw [hv, hℓ]
    exact pos_sub _ _ _ _ _
  have hvn : ‖v‖ = uR (rh p) (side p) := by
    refine (pow_left_inj₀ (norm_nonneg _) (by linarith) two_ne_zero).1 ?_
    rw [hR2, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, v0, v1, Real.norm_eq_abs,
      Real.norm_eq_abs, sq_abs, sq_abs]
    linear_combination bs_sq s + rh p (side p) ^ 2 * bs_sq (side p)
  rw [hw, norm_smul, LinearIsometryEquiv.norm_map, hvn, Real.norm_of_nonneg hl.le] at hn
  have hw0 : 0 < ℓ * uR (rh p) (side p) := by positivity
  refine ⟨?_, bs s * bs (side p), ub (rh p) (side p),
    by linear_combination bs (side p) * bs (side p) * bs_sq s + bs_sq (side p), b1, ?_, ?_⟩
  · rw [hn, norm_smul, norm_J, norm_smul, LinearIsometryEquiv.norm_map, hvn, norm_inv,
      Real.norm_of_nonneg hw0.le, Real.norm_of_nonneg hl.le, inv_mul_cancel₀ hw0.ne']
  · rw [(orient_epos hAB _ _ _).1, ← hℓ]
    have e : bs s * bs (side p) * (ℓ ^ 2 * orient (uE s) (uC (rh p) (side p)) !₂[0, 0]) =
        ℓ ^ 2 * rh p (side p) := by
      simp only [orient, uE, uC, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
      linear_combination ℓ ^ 2 * rh p (side p) *
        (bs (side p) * bs (side p) * bs_sq s + bs_sq (side p))
    rw [e]
    positivity
  · have e : (edgeL (eA p) (eB p)).symm n = (uR (rh p) (side p))⁻¹ • GFrame.J v := by
      rw [hn, J_smul, ← (orient_epos hAB v v v).2, smul_smul, map_smul,
        LinearIsometryEquiv.symm_apply_apply]
      congr 1
      field_simp
    have e0 : (GFrame.J v) 0 = -v 1 := rfl
    have e1 : (GFrame.J v) 1 = v 0 := rfl
    rw [e, map_smul, hq.outer, e0, e1, v0, v1, smul_eq_mul, inv_mul_eq_iff_eq_mul₀ (by positivity)]
    linear_combination -bs s * bs (side p) * b2

/-- The jump between an endpoint and a center. The derivatives of the reference pair in the
direction of the interior normal are smaller than `-1` on both sides. -/
lemma jump_endpoint_center (hG : Good δ Cδ a₀ F V R) {W : Values F V R.β R.A a₀} {K ε : ℝ}
    (hε1 : 4 * ε ≤ 1) (ha1 : 2 * (starK * (K + 4)) * a₀ ≤ 1)
    {t : Idx R.β R.A a₀} {l l' : Fin 3} {s s' : Bool} (hl : l ≠ l')
    (hk : kE (((t, l), s) : Ed R.β R.A a₀ × Bool) = kE (((t, l'), s') : Ed R.β R.A a₀ × Bool))
    {g₀ g h₀ h : ℝ² →L[ℝ] ℝ} {A A' : ℝ² →L[ℝ] ℝ²} (hq : Parts W ((t, l), some s) K ε g₀ g A)
    (hq' : Parts W ((t, l'), some s') K ε h₀ h A') :
    R.β (eA ((t, l) : Ed R.β R.A a₀)) ≤
      ‖lin F V ((t, l), some s) g - lin F V ((t, l'), some s') h‖ := by
  have hsK := one_le_starK
  have ha := hG.a_pos
  have hε0 : 0 ≤ ε := (norm_nonneg _).trans hq.near
  have hD : 0 < R.β (eA ((t, l) : Ed R.β R.A a₀)) :=
    (edge_size hG.adm ha hG.a_le' (atEdge (t, l))).1
  have e0 : ep s' ((t, l') : Ed R.β R.A a₀) = ep s (t, l) :=
    (qu_zero ((t, l'), s')).trans ((congrArg (T R.β R.A a₀ t) hk.symm).trans
      (qu_zero ((t, l), s)).symm)
  obtain ⟨n, hn⟩ : ∃ n, n = ‖cc (T R.β R.A a₀ t) - ep s ((t, l) : Ed R.β R.A a₀)‖⁻¹ •
      GFrame.J (cc (T R.β R.A a₀ t) - ep s ((t, l) : Ed R.β R.A a₀)) := ⟨_, rfl⟩
  obtain ⟨n1, τ, b, t1, hb, t2, t3⟩ := parts_transv hq hn
  obtain ⟨-, τ', b', t1', hb', t2', t3'⟩ := parts_transv hq' (n := n) (by rw [e0]; exact hn)
  rw [e0] at t2'
  -- the signs are opposite
  have ho : orient (ep s (t, l)) (cc (T R.β R.A a₀ t)) (mid ((t, l) : Ed R.β R.A a₀)) *
      orient (ep s (t, l)) (cc (T R.β R.A a₀ t)) (mid ((t, l') : Ed R.β R.A a₀)) < 0 := by
    have h1 := (star_mid t).opposite hl (kE_ne (((t, l), s) : Ed R.β R.A a₀ × Bool))
      (hk ▸ kE_ne (((t, l'), s') : Ed R.β R.A a₀ × Bool))
    rwa [show T R.β R.A a₀ t (kE (((t, l), s) : Ed R.β R.A a₀ × Bool)) = ep s (t, l) from
      (qu_zero ((t, l), s)).symm] at h1
  have hττ : τ' = -τ := by
    have h1 : (τ' - τ) * (τ' + τ) = 0 := by linear_combination t1' - t1
    rcases mul_eq_zero.1 h1 with h2 | h2
    · rw [show τ' = τ by linarith] at t2'
      have h4 := mul_pos t2 t2'
      rw [mul_mul_mul_comm, t1, one_mul] at h4
      exact absurd ho (not_lt.2 h4.le)
    · linarith
  rw [hττ] at t3'
  -- the actual pair
  obtain ⟨f1, f2⟩ := frame_change hG t l l'
  have f2 := f2 n
  rw [n1, mul_one] at f2
  have b1 := (g - g₀).le_of_opNorm_le hq.near ((edgeL (eA (t, l)) (eB (t, l))).symm n)
  have b2 := (h - h₀).le_of_opNorm_le hq'.near ((edgeL (eA (t, l')) (eB (t, l'))).symm n)
  have b3 := h.le_of_opNorm_le hq'.norm_g ((edgeL (eA (t, l')) (eB (t, l'))).symm n)
  rw [LinearIsometryEquiv.norm_map, n1, mul_one, Real.norm_eq_abs] at b1 b2 b3
  change |g _ - g₀ _| ≤ ε at b1
  change |h _ - h₀ _| ≤ ε at b2
  rw [t3] at b1
  rw [t3'] at b2
  have h1 := (lin F V ((t, l), some s) g - lin F V ((t, l'), some s') h).le_opNorm n
  rw [n1, mul_one] at h1
  refine le_trans ?_ h1
  change _ ≤ ‖lin F V ((t, l), some s) g n - lin F V ((t, l'), some s') h n‖
  rw [lin_apply, lin_apply, Real.norm_eq_abs]
  dsimp only
  generalize g ((edgeL (eA (t, l)) (eB (t, l))).symm n) = x at *
  generalize h ((edgeL (eA (t, l')) (eB (t, l'))).symm n) = y at *
  generalize ⟪dvec F (eA (t, l)), n⟫ = u at *
  generalize ⟪dvec F (eA (t, l')), n⟫ = u' at *
  generalize R.β (eA (t, l)) = D at *
  generalize R.β (eA (t, l')) = D' at *
  have hxy : 2 - 2 * ε ≤ |x - y| := by
    have h2 := abs_add_three (x - y) (-τ * b - x) (y - - -τ * b')
    rw [show x - y + (-τ * b - x) + (y - - -τ * b') = -(τ * (b + b')) by ring, abs_neg, abs_mul,
      abs_sub_comm (-τ * b) x] at h2
    have h3 : |τ| = 1 := by
      rcases mul_self_eq_one_iff.1 t1 with h4 | h4 <;> rw [h4] <;> norm_num
    rw [h3, one_mul, abs_of_pos (by linarith)] at h2
    linarith
  have h5 : D * (2 - 2 * ε) ≤ |D * (x - y)| := by
    rw [abs_mul, abs_of_pos hD]
    gcongr
  have h6 : |(D' - D) * y| ≤ starK * a₀ * D * K := by
    rw [abs_mul]
    gcongr
  have h7 := abs_add_three (D * x + u - (D' * y + u')) ((D' - D) * y) (-(u - u'))
  rw [show D * x + u - (D' * y + u') + (D' - D) * y + -(u - u') = D * (x - y) by ring, abs_neg]
    at h7
  have h8 : 2 * (starK * (K + 4)) * a₀ * D ≤ 1 * D := by gcongr
  have h9 : 4 * ε * D ≤ 1 * D := by gcongr
  linarith

/-- **The jumps.** At each crease the jump of the gradient of `G` is at least `β`. -/
theorem exists_jump (K : ℝ) (hK : 0 < K) : ∃ η : ℝ, 0 < η ∧ ∀ (δ Cδ a₀ : ℝ) (F : ℝ² → ℝ)
    (V : ℝ² → ℝ²) (R : Region), Good δ Cδ a₀ F V R → a₀ ≤ η → ∀ (W : Values F V R.β R.A a₀) (ε : ℝ),
    ε ≤ η → ∀ q q', Crease q q' → ∀ (g₀ g h₀ h : ℝ² →L[ℝ] ℝ) (A A' : ℝ² →L[ℝ] ℝ²),
    Parts W q K ε g₀ g A → Parts W q' K ε h₀ h A' →
    R.β (eA q.1) ≤ ‖lin F V q g - lin F V q' h‖ := by
  have hsK := one_le_starK
  refine ⟨min (1 / 4) (1 / (2 * (starK * (K + 4)))), by positivity,
    fun δ Cδ a₀ F V R hG haη W ε hε q q' hqq g₀ g h₀ h A A' hq hq' ↦ ?_⟩
  have hA := hG.adm.A_pos
  have ha := hG.a_pos
  have ha' := hG.a_lt
  have hβ := hG.adm.β_lip
  have hε1 : 4 * ε ≤ 1 := by linarith [hε.trans (min_le_left _ _)]
  have ha1 : 2 * (starK * (K + 4)) * a₀ ≤ 1 := by
    have := haη.trans (min_le_right _ _)
    rwa [le_div_iff₀ (by positivity), mul_comm] at this
  have hD : ∀ p : Ed R.β R.A a₀, 0 < R.β (eA p) :=
    fun p ↦ (edge_size hG.adm ha hG.a_le' (atEdge p)).1
  have hs := side_sd hA ha ha' hβ
  have he := sd_ends hA ha ha' hβ
  cases hqq with
  | node_center p s =>
    refine jump_same (q := (p, some s)) (q' := (p, some !s)) rfl rfl (hD p)
      hq.near hq'.near hε1 s ?_ ?_
    · rw [hq.outer]
      simp
    · rw [hq'.outer]
      simp [bs_not]
  | node_endpoint p s =>
    refine jump_same (q := (p, some s)) (q' := (sd s p, none)) (he s p).1 (he s p).2 (hD p)
      hq.near hq'.near hε1 s ?_ ?_
    · rw [hq.outer]
      simp
    · rw [hq'.middle, hs]
      simp
  | endpoint_node p s =>
    refine jump_same (q := (sd s p, none)) (q' := (p, some s)) (he s p).1.symm
      (he s p).2.symm (hD _)
      hq.near hq'.near hε1 (!s) ?_ ?_
    · rw [hq.middle, hs]
      simp [bs_not]
    · rw [hq'.outer]
      simp [bs_not]
  | node_node p =>
    obtain ⟨e1, e2⟩ := (opp_spec hA ha ha' hβ p).ends
    refine jump_same (q := (p, none)) (q' := (opp p, none)) e1 e2 (hD p)
      hq.near hq'.near hε1 (!side p) ?_ ?_
    · rw [hq.middle]
      simp [bs_not]
    · rw [hq'.middle, side_opp hA ha ha' hβ]
      simp [bs_not]
  | endpoint_center t l l' s s' hl hk =>
    exact jump_endpoint_center hG hε1 ha1 hl hk hq hq'

end

end Dyadic

end Confinement
