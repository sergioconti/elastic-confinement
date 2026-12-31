/-
Copyright (c) 2026 Sergio Conti, Francesco Maggi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sergio Conti, Francesco Maggi
-/
import Confinement.Strips.RowRef

/-!
# The correction of the pair in the cap

[CM], Section 6.2, the transport of the strips to the cap. `Adj.g` and `Adj.u` are the differences
between the strip of Lemma 6.2 and the unperturbed one, in edge units, and `Adj.p` is the gradient
of `g`. For `|y| < w r` they are of order `λ S μ r`. If `(G, V)` is a pair and `(F, Z)` the
unperturbed strip, then the corrected pair `(G + g, V + u + 2 (G - F) p)` has the defect of `(G, V)`
plus `2 (G - F) ∇²g` (`Adj.transport`).
-/

open Set MeasureTheory Filter Topology
open scoped NNReal

namespace Confinement

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)

/-! ### General facts -/

lemma Lp.scale {E : Type*} [NormedAddCommGroup E] {K w : ℝ} (hw : 0 < w) {f : ℝ² → E} {q : ℝ²}
    (h : Lp K f (w⁻¹ • q)) : Lp (K / w) (fun z ↦ f (w⁻¹ • z)) q := by
  have hc : ContinuousAt (fun z : ℝ² ↦ w⁻¹ • z) q := by fun_prop
  filter_upwards [hc.eventually h] with z hz
  refine hz.trans (le_of_eq ?_)
  rw [← smul_sub, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.2 hw)]
  field_simp

lemma hasFDerivAt_scale {w : ℝ} {f : ℝ² → ℝ} {L : ℝ² →L[ℝ] ℝ} {q : ℝ²}
    (h : HasFDerivAt f L (w⁻¹ • q)) : HasFDerivAt (fun z ↦ f (w⁻¹ • z)) (w⁻¹ • L) q := by
  have hs : HasFDerivAt (fun z : ℝ² ↦ w⁻¹ • z) (w⁻¹ • ContinuousLinearMap.id ℝ ℝ²) q :=
    (hasFDerivAt_id q).const_smul w⁻¹
  refine (h.comp q hs).congr_fderiv ?_
  ext v
  simp

/-- Functions which are Lipschitz at each point of a convex open set are differentiable almost
everywhere there. -/
lemma ae_diff_of_lp {S : Set ℝ²} (hS : IsOpen S) (hc : Convex ℝ S) {K : ℝ} {f : ℝ² → ℝ}
    (h : ∀ q ∈ S, Lp K f q) : ∀ᵐ q, q ∈ S → DifferentiableAt ℝ f q := by
  have hL : LipschitzOnWith K.toNNReal f S := LipschitzOnWith.of_dist_le_mul fun q hq q' hq' ↦ by
    rw [dist_eq_norm, dist_eq_norm]
    refine (lp_segment fun z hz ↦ h z (hc.segment_subset hq' hq hz)).trans ?_
    gcongr
    exact Real.le_coe_toNNReal K
  filter_upwards [hL.ae_differentiableWithinAt_of_mem (μ := volume)] with q hq hqS
  exact (hq hqS).differentiableAt (hS.mem_nhds hqS)

lemma fderiv_le_of_lp {K : ℝ} (hK : 0 ≤ K) {f : ℝ² → ℝ} {q : ℝ²}
    (h : Lp K f q) : ‖fderiv ℝ f q‖ ≤ K := by
  by_cases hd : DifferentiableAt ℝ f q
  · exact hd.hasFDerivAt.le_of_lip' hK h
  · rw [fderiv_zero_of_not_differentiableAt hd, norm_zero]
    exact hK

lemma lp_smul_co {K : ℝ} {f : ℝ² → ℝ} {q : ℝ²} (h : Lp K f q)
    (j : Fin 2) : Lp K (fun z ↦ f z • (co j : ℝ² →L[ℝ] ℝ)) q := by
  have hj : ‖(co j : ℝ² →L[ℝ] ℝ)‖ ≤ 1 :=
    ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v ↦ by
    rw [one_mul]
    exact abs_coord_le v j
  filter_upwards [h] with z hz
  rw [show f z • (co j : ℝ² →L[ℝ] ℝ) - f q • co j = (f z - f q) • co j from (sub_smul _ _ _).symm,
    norm_smul]
  calc _ ≤ ‖f z - f q‖ * 1 := by gcongr
    _ ≤ _ := by rwa [mul_one]

lemma coord_le' (d : ℝ²) (j : Fin 2) : |d j| ≤ ‖d‖ := abs_coord_le d j

/-- A small change of the pair changes the defect by a small amount. -/
lemma qs_perturb {G G' : ℝ² → ℝ} {V V' : Fin 2 → ℝ² → ℝ} {q : ℝ²} {η K : ℝ} (hη : 0 ≤ η)
    (hK : 0 ≤ K) (hG : DifferentiableAt ℝ G q) (hG' : DifferentiableAt ℝ G' q)
    (hV : ∀ j, DifferentiableAt ℝ (V j) q) (hV' : ∀ j, DifferentiableAt ℝ (V' j) q) (h0 : Lp K G q)
    (h1 : Lp η (fun z ↦ G' z - G z) q) (h2 : ∀ j, Lp η (fun z ↦ V' j z - V j z) q) (d : ℝ²) :
    |qs G' V' q d - qs G V q d| ≤ (2 + 2 * K + η) * η * ‖d‖ ^ 2 := by
  have k0 := (fderiv ℝ G q).le_of_opNorm_le (fderiv_le_of_lp hK h0) d
  have k1 := (fderiv ℝ (fun z ↦ G' z - G z) q).le_of_opNorm_le (fderiv_le_of_lp hη h1) d
  have k2 :=
    fun j ↦ (fderiv ℝ (fun z ↦ V' j z - V j z) q).le_of_opNorm_le (fderiv_le_of_lp hη (h2 j)) d
  have e1 : fderiv ℝ (fun z ↦ G' z - G z) q d = fderiv ℝ G' q d - fderiv ℝ G q d := by
    rw [fderiv_fun_sub hG' hG, sub_apply]
  have e2 : ∀ j, fderiv ℝ (fun z ↦ V' j z - V j z) q d = fderiv ℝ (V' j) q d - fderiv ℝ (V j) q d :=
    fun j ↦ by
    rw [fderiv_fun_sub (hV' j) (hV j), sub_apply]
  rw [e1] at k1
  simp only [e2] at k2
  rw [Real.norm_eq_abs] at k0 k1
  have a0 := k2 0
  have a1 := k2 1
  rw [Real.norm_eq_abs] at a0 a1
  have hN := norm_nonneg d
  have e : qs G' V' q d - qs G V q d = (fderiv ℝ (V' 0) q d - fderiv ℝ (V 0) q d) * d 0 +
      (fderiv ℝ (V' 1) q d - fderiv ℝ (V 1) q d) * d 1 - (fderiv ℝ G' q d - fderiv ℝ G q d) *
      (2 * fderiv ℝ G q d + (fderiv ℝ G' q d - fderiv ℝ G q d)) := by
    rw [qs, qs]
    ring
  rw [e]
  refine (abs_sub _ _).trans ((add_le_add (abs_add_le _ _) le_rfl).trans ?_)
  rw [abs_mul, abs_mul, abs_mul]
  have b0 := mul_le_mul a0 (coord_le' d 0) (abs_nonneg _) (by positivity)
  have b1 := mul_le_mul a1 (coord_le' d 1) (abs_nonneg _) (by positivity)
  have b2 :
      |2 * fderiv ℝ G q d + (fderiv ℝ G' q d - fderiv ℝ G q d)| ≤ 2 * (K * ‖d‖) + η * ‖d‖ := by
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_two]
    linarith
  have b3 := mul_le_mul k1 b2 (abs_nonneg _) (by positivity)
  refine (add_le_add (add_le_add b0 b1) b3).trans (le_of_eq ?_)
  ring

namespace Adj

open Six Sd

/-- **The defect of the corrected pair**, [CM], Section 6.2. The pairs `(F, Z)` and `(F', Z')` are
exact. -/
theorem transport {G F F' : ℝ² → ℝ} {V Z Z' p : Fin 2 → ℝ² → ℝ}
    {q d : ℝ²} (hG : DifferentiableAt ℝ G q) (hF : DifferentiableAt ℝ F q)
    (hV : ∀ j, DifferentiableAt ℝ (V j) q) (hZ : ∀ j, DifferentiableAt ℝ (Z j) q)
    (hZ' : ∀ j, DifferentiableAt ℝ (Z' j) q) (hp : ∀ j, DifferentiableAt ℝ (p j) q)
    (h : HasFDerivAt (fun z ↦ F' z - F z) (p 0 q • co 0 + p 1 q • co 1) q)
    (e : qs F Z q d = 0) (e' : qs F' Z' q d = 0) :
    qs (fun z ↦ G z + (F' z - F z)) (fun j z ↦ V j z + (Z' j z - Z j z) + 2 * (G z - F z) * p j z) q
    d = qs G V q d + 2 * (G q - F q) * (fderiv ℝ (p 0) q d * d 0 + fderiv ℝ (p 1) q d * d 1) := by
  have hF' : HasFDerivAt F' (fderiv ℝ F q + (p 0 q • co 0 + p 1 q • co 1)) q :=
    (hF.hasFDerivAt.add h).congr_of_eventuallyEq (.of_forall fun z ↦ by simp)
  have k1 := (hG.hasFDerivAt.add h).fderiv
  have k2 : ∀ j, fderiv ℝ (fun z ↦ V j z + (Z' j z - Z j z) + 2 * (G z - F z) * p j z) q = _ :=
    fun j ↦ (((hV j).hasFDerivAt.add ((hZ' j).hasFDerivAt.sub (hZ j).hasFDerivAt)).add
      (((hG.hasFDerivAt.sub hF.hasFDerivAt).const_mul 2).mul (hp j).hasFDerivAt)).fderiv
  have k1' : fderiv ℝ (fun z ↦ G z + (F' z - F z)) q = _ := k1
  rw [qs] at e e' ⊢
  rw [hF'.fderiv] at e'
  rw [k1', k2, k2, qs]
  simp only [add_apply, sub_apply, Pi.sub_apply, smul_apply, smul_eq_mul,
    show ∀ j, co j d = d j from fun _ ↦ rfl] at e' ⊢
  linear_combination e' - e

variable (n : ℕ) (d ν σ w l : ℝ) (P : Par)

/-- The correction of the scalar. -/
noncomputable def g (q : ℝ²) : ℝ := Edge.G n d ν σ w l P q - Edge.G n d ν σ w l 0 q

/-- Its gradient. -/
noncomputable def p (j : Fin 2) (q : ℝ²) : ℝ :=
  σ * l * if j = 0 then j₀ n P (w⁻¹ • q) else j₁ n P (w⁻¹ • q)

/-- The correction of the vector, without the term with `G`. -/
noncomputable def u (j : Fin 2) (q : ℝ²) : ℝ := Edge.Z n d ν σ w l P j q - Edge.Z n d ν σ w l 0 j q

/-- The constant in the bounds. -/
def M (n : ℕ) : ℝ := 40 * (2 * n + 2) ^ 4

variable {n d ν σ w l P} {S μ r : ℝ}

lemma M_ge (n : ℕ) : 640 ≤ M n ∧ (4 * n + 3 : ℝ) ≤ M n ∧ 2 * (2 * n + 2 : ℝ) ^ 2 ≤ M n ∧
    3 * (2 * n + 2 : ℝ) ≤ M n := by
  have hn : (0 : ℝ) ≤ n := n.cast_nonneg
  obtain ⟨x, hx⟩ : ∃ x : ℝ, x = 2 * n + 2 := ⟨_, rfl⟩
  have hx2 : 2 ≤ x := by linarith
  have h2 : 2 * x ≤ x ^ 2 := by nlinarith
  have h4 : 4 * x ^ 2 ≤ x ^ 4 := by nlinarith [sq_nonneg x]
  rw [M, ← hx]
  refine ⟨by nlinarith, by nlinarith, by nlinarith, by nlinarith⟩

lemma g_eq (q : ℝ²) : g n d ν σ w l P q = σ * (w * l) * (Fh n P (w⁻¹ • q) - Fh n 0 (w⁻¹ • q)) := by
  rw [g, Edge.G, Edge.G, Edge.F, Edge.F, Fh, Fh]
  ring

lemma u_eq (j : Fin 2) (q : ℝ²) : u n d ν σ w l P j q = w * l ^ 2 * (Wh n P j (w⁻¹ • q) -
    Wh n 0 j (w⁻¹ • q)) + if j = 0 then 0 else 2 * ν * d * g n d ν σ w l P q := by
  rw [u, Edge.Z, Edge.Z, Edge.W, Edge.W, g, Edge.G, Edge.G, Wh, Wh]
  split_ifs <;> ring

lemma mem_sc (hw : 0 < w) {q : ℝ²} (hq : |q 1| < w * r) : |(w⁻¹ • q) 1| < r := by
  rw [Edge.sc, abs_div, abs_of_pos hw, div_lt_iff₀ hw]
  linarith

lemma hasG (hw : 0 < w) (H : Hy S μ r P) {q : ℝ²} (hq : |q 1| < w * r) :
    HasFDerivAt (g n d ν σ w l P) (p n σ w l P 0 q • co 0 + p n σ w l P 1 q • co 1) q := by
  obtain ⟨h1, h2⟩ := hasF (n := n) H (mem_sc hw hq)
  have h3 := (hasFDerivAt_scale (h2.sub h1)).const_mul (σ * (w * l))
  refine (h3.congr_fderiv ?_).congr_of_eventuallyEq (.of_forall fun z ↦ g_eq z)
  rw [p, p, ite_eq_left rfl, ite_eq_right one_ne_zero]
  ext v
  simp
  field_simp
  ring

lemma p_le (hw : 0 < w) (hl : 0 < l) (hσ : |σ| = 1) (H : Hy S μ r P) {q : ℝ²}
    (hq : |q 1| < w * r) (j : Fin 2) : |p n σ w l P j q| ≤ M n * l * (S * μ * r) ∧
    Lp (M n * l * (S * μ * r) / w) (p n σ w l P j) q := by
  obtain ⟨m0, m1, m2, m3⟩ := M_ge n
  obtain ⟨s0, s1, s2⟩ := H.Sμ
  have s3 := s0.trans s1
  have hq' := mem_sc hw hq
  obtain ⟨a1, a2⟩ := j_le (n := n) H hq'
  obtain ⟨b1, b2⟩ := j_lp (n := n) H hq'
  have key : ∀ {f : ℝ² → ℝ}, |f (w⁻¹ • q)| ≤ M n * (S * μ * r) →
      Lp (M n * (S * μ * r)) f (w⁻¹ • q) → |σ * l * f (w⁻¹ • q)| ≤ M n * l * (S * μ * r) ∧
      Lp (M n * l * (S * μ * r) / w) (fun z ↦ σ * l * f (w⁻¹ • z)) q := fun {f} h1 h2 ↦ by
    have hσl : |σ * l| = l := by rw [abs_mul, hσ, one_mul, abs_of_pos hl]
    refine ⟨?_, ((h2.scale hw).cmul (σ * l)).mono (le_of_eq ?_)⟩
    · rw [abs_mul, hσl]
      calc _ ≤ l * (M n * (S * μ * r)) := by gcongr
        _ = _ := by ring
    · rw [hσl]
      ring
  revert j
  refine Fin.forall_fin_two.2 ⟨?_, ?_⟩
  · exact key (f := j₀ n P) (a1.trans (by gcongr)) (b1.mono (by gcongr; linarith))
  · exact key (f := j₁ n P) (a2.trans (by gcongr)) (b2.mono (by gcongr))

lemma norm_co (a b : ℝ) : ‖(a • co 0 + b • co 1 : ℝ² →L[ℝ] ℝ)‖ ≤ |a| + |b| := norm_two_le a b

lemma g_lp (hw : 0 < w) (hl : 0 < l) (hσ : |σ| = 1) (H : Hy S μ r P) {q : ℝ²} (hq : |q 1| < w * r)
    {η : ℝ} (hη : 0 < η) (hS : S * μ * r ≤ η) : Lp (3 * M n * l * η) (g n d ν σ w l P) q := by
  have hM := (M_ge n).1
  have h0 := (p_le (n := n) hw hl hσ H hq 0).1
  have h1 := (p_le (n := n) hw hl hσ H hq 1).1
  have h2 : M n * l * (S * μ * r) ≤ M n * l * η := by gcongr
  refine (lp_of_hasFDerivAt (hasG hw H hq) (δ := M n * l * η) (by positivity)
      ((norm_co _ _).trans (add_le_add (h0.trans h2) (h1.trans h2)))).mono (le_of_eq (by ring))

lemma u_lp (hw : 0 < w) (hl : 0 < l) (hl1 : l ≤ 1) (hσ : |σ| = 1) (hν : |ν| = 1) {D : ℝ}
    (hd : |d| ≤ D) (H : Hy S μ r P) {q : ℝ²} (hq : |q 1| < w * r) {η : ℝ} (hη : 0 < η)
    (hS : S * μ * r ≤ η) (j : Fin 2) : Lp ((3 + 6 * D) * M n * l * η) (u n d ν σ w l P j) q := by
  have hD : 0 ≤ D := (abs_nonneg _).trans hd
  have hM := (M_ge n).1
  have hq' := mem_sc hw hq
  obtain ⟨⟨c1, c2⟩, c3, c4⟩ := w_le (n := n) H hq'
  obtain ⟨z1, z2, z3, z4⟩ := w_zero (n := n) H hq'
  have h2 : 40 * (2 * (n : ℝ) + 2) ^ 4 * (S * μ * r) ≤ M n * η := by rw [M]; gcongr
  have hW : ∀ j, Lp (3 * M n * l * η)
      (fun z ↦ w * l ^ 2 * (Wh n P j (w⁻¹ • z) - Wh n 0 j (w⁻¹ • z))) q := fun j ↦ by
    have h3 : Lp (3 * M n * η) (fun z ↦ Wh n P j z - Wh n 0 j z) (w⁻¹ • q) := by
      refine (lp_of_hasFDerivAt ((hasW (n := n) H hq' j).sub (hasW (n := n) H.zero hq' j))
          (δ := M n * η) (by positivity) (K := M n * η + M n * η) ?_).mono (le_of_eq (by ring))
      rw [show ∀ a b a' b' : ℝ, (a • co 0 + b • co 1 : ℝ² →L[ℝ] ℝ) - (a' • co 0 + b' • co 1) =
        (a - a') • co 0 + (b - b') • co 1 from fun a b a' b' ↦ by module]
      refine (norm_co _ _).trans (add_le_add ?_ ?_)
      · revert j
        exact Fin.forall_fin_two.2
          ⟨by rw [z1]; exact c1.trans h2, by rw [z3, sub_zero]; exact c3.trans h2⟩
      · revert j
        exact Fin.forall_fin_two.2
          ⟨by rw [z2, sub_zero]; exact c2.trans h2, by rw [z4, sub_zero]; exact c4.trans h2⟩
    refine ((h3.scale hw).cmul (w * l ^ 2)).mono ?_
    rw [abs_of_pos (by positivity)]
    calc _ = 3 * M n * η * l * l := by field_simp
      _ ≤ 3 * M n * η * l * 1 := by gcongr
      _ = _ := by ring
  have hg := (g_lp (n := n) (d := d) (ν := ν) hw hl hσ H hq hη hS).cmul (2 * ν * d)
  have hνd : |2 * ν * d| ≤ 2 * D := by
    rw [abs_mul, abs_mul, abs_two, hν]
    linarith
  have h0 : 0 ≤ 3 * M n * l * η := by positivity
  revert j
  refine Fin.forall_fin_two.2 ⟨?_, ?_⟩
  · refine ((hW 0).mono ?_).congr (.of_forall fun z ↦ by rw [u_eq, ite_eq_left rfl, add_zero])
    have : 0 ≤ 6 * D * M n * l * η := by positivity
    linarith
  · refine (((hW 1).add hg).mono ?_).congr
      (.of_forall fun z ↦ by rw [u_eq, ite_eq_right one_ne_zero])
    have := mul_le_mul_of_nonneg_right hνd h0
    linarith

/-- The unperturbed scalar is Lipschitz. -/
lemma ref_lp (hw : 0 < w) (hl : 0 < l) (hl1 : l ≤ 1) (hσ : |σ| = 1) (hν : |ν| = 1)
    {D : ℝ} (hd : |d| ≤ D) (H : Hy S μ r P) {q : ℝ²} (hq : |q 1| < w * r) :
    DifferentiableAt ℝ (Edge.G n d ν σ w l 0) q ∧ Lp (D + M n + 1) (Edge.G n d ν σ w l 0) q := by
  have h1 := (hasFDerivAt_scale (hasF (n := n) H (mem_sc hw hq)).1).const_mul (σ * (w * l))
  have h2 : HasFDerivAt (Edge.G n d ν σ w l 0) _ q :=
    ((hasFDerivAt_co 1 q).const_mul (ν * d)).add h1
  refine ⟨h2.differentiableAt, lp_of_hasFDerivAt h2 one_pos ?_⟩
  have h3 := pc_le (n := n) ((w⁻¹ • q) 0)
  have h4 := (M_ge n).2.2.1
  have e : (ν * d) • co 1 + (σ * (w * l)) • w⁻¹ • (pc n ((w⁻¹ • q) 0) • co 0 + (0 : ℝ) • co 1) =
      ((σ * l * pc n ((w⁻¹ • q) 0)) • co 0 + (ν * d) • co 1 : ℝ² →L[ℝ] ℝ) := by
    ext v
    simp
    field_simp
    ring
  rw [e]
  refine (norm_co _ _).trans ?_
  rw [abs_mul, abs_mul, abs_mul, hσ, hν, one_mul, one_mul, abs_of_pos hl]
  have : l * |pc n ((w⁻¹ • q) 0)| ≤ 1 * M n :=
    mul_le_mul hl1 (h3.trans h4) (abs_nonneg _) zero_le_one
  linarith

end Adj

end Confinement
