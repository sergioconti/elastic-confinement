/-
Copyright (c) 2026 Sergio Conti, Francesco Maggi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sergio Conti, Francesco Maggi
-/
import Confinement.Mesh.Node
import Mathlib.Analysis.Calculus.ImplicitFunction.ProdDomain

/-!
# Centers and nodes for the actual data

[CM], Section 4.2. The values at the centers and at the nodes are nondegenerate solutions of the
link equations for the reference pair. So for values close to the reference there is a unique
solution nearby, and its distance to the reference is at most a constant times the error of the
values. Uniqueness implies that the nodes do not depend on the side from which the edge is
considered.
-/

open Filter Topology Metric
open scoped RealInnerProductSpace

namespace Confinement

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)

lemma isInvertible_of_injective {U W : Type*} [NormedAddCommGroup U] [NormedSpace ℝ U]
    [FiniteDimensional ℝ U] [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
    (hd : Module.finrank ℝ U = Module.finrank ℝ W) (T : U →L[ℝ] W) (hT : Function.Injective T) :
    T.IsInvertible :=
  ⟨(LinearEquiv.ofInjectiveOfFinrankEq (T : U →ₗ[ℝ] W) hT hd).toContinuousLinearEquiv, by
    ext x
    exact LinearMap.congr_fun (LinearEquiv.coe_ofInjectiveOfFinrankEq (T : U →ₗ[ℝ] W) hT hd) x⟩

lemma injective_inr {P U W : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    [NormedAddCommGroup U] [NormedSpace ℝ U] [NormedAddCommGroup W] [NormedSpace ℝ W]
    {f : P × U → W} {p₀ : P} {u₀ : U} {f' : P × U →L[ℝ] W} (hf : HasFDerivAt f f' (p₀, u₀))
    (hk : ∀ u', HasDerivAt (fun s : ℝ ↦ f (p₀, u₀ + s • u')) 0 0 → u' = 0) :
    Function.Injective (f' ∘L .inr ℝ P U) := by
  rw [injective_iff_map_eq_zero]
  intro u' hu
  apply hk u'
  have h1 : HasDerivAt (fun s : ℝ ↦ u₀ + s • u') u' 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const u').const_add u₀
  have h2 : HasDerivAt (fun s : ℝ ↦ (p₀, u₀ + s • u')) ((0 : P), u') 0 :=
    (hasDerivAt_const (0 : ℝ) p₀).prodMk h1
  have h4 : f' ((0 : P), u') = 0 := by simpa using hu
  have h5 : (p₀, u₀) = (p₀, u₀ + (0 : ℝ) • u') := by rw [zero_smul, add_zero]
  have h3 := HasFDerivAt.comp_hasDerivAt_of_eq (0 : ℝ) hf h2 h5
  rw [h4] at h3
  exact h3

/-- **Nondegenerate solutions are stable.** `f (p₀, u₀) = 0`, there are as many equations as
unknowns `u`, and the homogeneous linearized problem has only the trivial solution. -/
theorem exists_solve {P U W : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] [CompleteSpace P]
    [NormedAddCommGroup U] [NormedSpace ℝ U] [FiniteDimensional ℝ U] [NormedAddCommGroup W]
    [NormedSpace ℝ W] [FiniteDimensional ℝ W] (hd : Module.finrank ℝ U = Module.finrank ℝ W)
    {f : P × U → W} {p₀ : P} {u₀ : U} (hf : ContDiffAt ℝ 1 f (p₀, u₀)) (h0 : f (p₀, u₀) = 0)
    (hk : ∀ u', HasDerivAt (fun s : ℝ ↦ f (p₀, u₀ + s • u')) 0 0 → u' = 0) :
    ∃ K r η : ℝ, 0 < K ∧ 0 < r ∧ 0 < η ∧ ∀ p, ‖p - p₀‖ < η → ∃ u, f (p, u) = 0 ∧
      ‖u - u₀‖ ≤ K * ‖p - p₀‖ ∧ ‖u - u₀‖ < r ∧
      ∀ u', ‖u' - u₀‖ < r → f (p, u') = 0 → u' = u := by
  have : CompleteSpace U := FiniteDimensional.completeSpace ℝ U
  have : CompleteSpace W := FiniteDimensional.completeSpace ℝ W
  obtain ⟨f', hs⟩ : ∃ f', HasStrictFDerivAt f f' (p₀, u₀) :=
    ⟨_, hf.hasStrictFDerivAt_fderiv one_ne_zero⟩
  have hinj := injective_inr hs.hasFDerivAt hk
  have hinv := isInvertible_of_injective hd _ hinj
  obtain ⟨ψ, h1, h2, ψ', h3⟩ : ∃ ψ : P → U,
      (∀ᶠ v in 𝓝 (p₀, u₀), f v = f (p₀, u₀) ↔ ψ v.1 = v.2) ∧
      (∀ᶠ x in 𝓝 p₀, f (x, ψ x) = f (p₀, u₀)) ∧ ∃ ψ' : P →L[ℝ] U, HasStrictFDerivAt ψ ψ' p₀ :=
    ⟨hs.implicitFunctionOfProdDomain hinv,
      hs.eventually_apply_eq_iff_implicitFunctionOfProdDomain hinv,
      hs.eventually_apply_implicitFunctionOfProdDomain hinv,
      _, hs.hasStrictFDerivAt_implicitFunctionOfProdDomain hinv⟩
  have hψ0 : ψ p₀ = u₀ := h1.self_of_nhds.1 rfl
  obtain ⟨K, hK, hKb⟩ := h3.hasFDerivAt.isBigO_sub.exists_pos
  obtain ⟨r, hr, hu⟩ := Metric.eventually_nhds_iff.1 h1
  obtain ⟨η, hη, he⟩ := Metric.eventually_nhds_iff.1 (h2.and hKb.bound)
  refine ⟨K, r, min (min η r) (r / K), hK, hr, by positivity, fun p hp ↦ ?_⟩
  obtain ⟨hp1, hp3⟩ := lt_min_iff.1 hp
  obtain ⟨hp1, hp2⟩ := lt_min_iff.1 hp1
  obtain ⟨e1, e2⟩ := he (y := p) (by rwa [dist_eq_norm])
  rw [hψ0] at e2
  refine ⟨ψ p, e1.trans h0, e2, e2.trans_lt ?_, fun u' hu' h ↦ ?_⟩
  · rwa [lt_div_iff₀ hK, mul_comm] at hp3
  · refine ((hu (y := (p, u')) ?_).1 (h.trans h0.symm)).symm
    rw [Prod.dist_eq, dist_eq_norm, dist_eq_norm]
    exact max_lt hp2 hu'

/-! ### The center -/

/-- The center `c` of a triangle with vertices `q i`. For values close to the reference `(0, q i)`
there is a unique value `(G, Z)` close to `(R, c)` which is linked to the three vertices. -/
theorem exists_center {q : Fin 3 → ℝ²} {c : ℝ²} {R : ℝ} (hR : 0 < R) (hc : ∀ i, ‖c - q i‖ = R)
    (hq : LinearIndependent ℝ ![q 1 - q 0, q 2 - q 0]) :
    ∃ K r η : ℝ, 0 < K ∧ 0 < r ∧ 0 < η ∧ ∀ (F : Fin 3 → ℝ) (V : Fin 3 → ℝ²) (ε : ℝ), ε < η →
      (∀ i, |F i| ≤ ε) → (∀ i, ‖V i - q i‖ ≤ ε) → ∃ (G : ℝ) (Z : ℝ²),
        (∀ i, Linked (q i) (F i) (V i) c G Z) ∧ |G - R| ≤ K * ε ∧ ‖Z - c‖ ≤ K * ε ∧
        ∀ (G' : ℝ) (Z' : ℝ²), |G' - R| < r → ‖Z' - c‖ < r →
          (∀ i, Linked (q i) (F i) (V i) c G' Z') → G' = G ∧ Z' = Z := by
  set f : ((Fin 3 → ℝ) × (Fin 3 → ℝ²)) × (ℝ × ℝ²) → Fin 3 → ℝ := fun z i ↦
    ⟪z.2.2 - z.1.2 i, c - q i⟫ - (z.2.1 - z.1.1 i) ^ 2 with hf
  have hiff : ∀ F V G Z, f ((F, V), (G, Z)) = 0 ↔ ∀ i, Linked (q i) (F i) (V i) c G Z :=
    fun F V G Z ↦ by simp only [funext_iff, hf, Linked, Pi.zero_apply, sub_eq_zero]
  obtain ⟨K, r, η, hK, hr, hη, H⟩ := exists_solve (f := f) (p₀ := (0, q)) (u₀ := (R, c))
    (by simp) (ContDiff.contDiffAt (contDiff_pi.2 fun i ↦ ContDiff.sub
      (ContDiff.inner ℝ (by fun_prop) contDiff_const) (by fun_prop)))
    ((hiff _ _ _ _).2 fun i ↦ linked_center (hc i)) (by
      rintro ⟨G', Z'⟩ h
      have hi : ∀ i, ⟪Z', q i - c⟫ = -(2 * R * G') := fun i ↦ by
        have h1 := hasDerivAt_pi.1 h i
        have h2 : HasDerivAt (fun s : ℝ ↦ ⟪c - q i, c - q i⟫ + s * ⟪Z', c - q i⟫ -
            (R + s * G') ^ 2) (1 * ⟪Z', c - q i⟫ - 2 * (R + 0 * G') ^ (2 - 1) * (1 * G')) 0 :=
          (((hasDerivAt_id 0).mul_const _).const_add _).sub
            ((((hasDerivAt_id 0).mul_const _).const_add _).pow 2)
        have h3 := h1.unique (h2.congr_of_eventuallyEq (.of_forall fun s ↦ by
          simp only [hf, Prod.mk_add_mk, Prod.smul_mk, Pi.zero_apply, smul_eq_mul, sub_zero]
          rw [add_sub_right_comm, inner_add_left, real_inner_smul_left]))
        rw [← neg_sub c, inner_neg_right]
        simp only [Pi.zero_apply] at h3
        norm_num at h3
        linarith
      have := center_nondegenerate (q₁ := q 0 - c) (q₂ := q 1 - c) (q₃ := q 2 - c) hR.ne'
        (by simpa using hq) (hi 0) (hi 1) (hi 2)
      rw [this.1, this.2]
      rfl)
  refine ⟨K, r, η, hK, hr, hη, fun F V ε hε hF hV ↦ ?_⟩
  have hε0 : 0 ≤ ε := (abs_nonneg _).trans (hF 0)
  have hp : ‖(F, V) - ((0 : Fin 3 → ℝ), q)‖ ≤ ε := by
    rw [Prod.mk_sub_mk, sub_zero, Prod.norm_mk]
    exact max_le ((pi_norm_le_iff_of_nonneg hε0).2 hF) ((pi_norm_le_iff_of_nonneg hε0).2 hV)
  obtain ⟨⟨G, Z⟩, h1, h2, -, h3⟩ := H (F, V) (hp.trans_lt hε)
  have h4 := h2.trans (mul_le_mul_of_nonneg_left hp hK.le)
  rw [Prod.mk_sub_mk, Prod.norm_mk, max_le_iff] at h4
  refine ⟨G, Z, (hiff _ _ _ _).1 h1, h4.1, h4.2, fun G' Z' hG hZ h ↦ ?_⟩
  have h5 := h3 (G', Z') (by rw [Prod.mk_sub_mk, Prod.norm_mk]; exact max_lt hG hZ)
    ((hiff _ _ _ _).2 h)
  exact ⟨congrArg Prod.fst h5, congrArg Prod.snd h5⟩

/-! ### The nodes -/

/-- The index of the seven links. -/
abbrev LinkIx := (Bool × Bool) ⊕ Bool ⊕ Unit

/-- The seven equations in coordinates: `F`, `V` are the values at the four neighbors, and the
unknowns are the distances `w` of the nodes from the edge, their height, and the vectors. -/
noncomputable def linkEq (ρ : Bool → ℝ) (z : ((Bool ⊕ Bool → ℝ) × (Bool ⊕ Bool → ℝ²)) ×
    ((Bool → ℝ) × ℝ × (Bool → ℝ²))) : LinkIx → ℝ
  | .inl (σ, s) => (z.2.2.2 σ 0 - z.1.2 (.inl s) 0) * -bs s + (z.2.2.2 σ 1 - z.1.2 (.inl s) 1) *
      (bs σ * z.2.1 σ) - (z.2.2.1 - z.1.1 (.inl s)) ^ 2
  | .inr (.inl σ) => (z.2.2.2 σ 1 - z.1.2 (.inr σ) 1) * (bs σ * z.2.1 σ - bs σ * ρ σ) -
      (z.2.2.1 - z.1.1 (.inr σ)) ^ 2
  | .inr (.inr _) => (z.2.2.2 true 1 - z.2.2.2 false 1) * (z.2.1 true + z.2.1 false)

lemma linkEq_iff {ρ : Bool → ℝ} {F : Bool ⊕ Bool → ℝ} {V : Bool ⊕ Bool → ℝ²} {w : Bool → ℝ} {G : ℝ}
    {Z : Bool → ℝ²} : linkEq ρ ((F, V), (w, G, Z)) = 0 ↔
      NodeLinks (nb ρ) F V (uM w) (fun _ ↦ G) Z := by
  constructor
  · intro h
    refine ⟨fun σ s ↦ linked_two.2 ?_, fun σ ↦ linked_two.2 ?_, linked_two.2 ?_⟩
    · have := congrFun h (.inl (σ, s))
      simp only [linkEq, Pi.zero_apply] at this
      simp only [nb, uE, uM, Sum.elim_inl, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_fin_one]
      linear_combination this
    · have := congrFun h (.inr (.inl σ))
      simp only [linkEq, Pi.zero_apply] at this
      simp only [nb, uC, uM, Sum.elim_inr, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_fin_one]
      linear_combination this
    · have := congrFun h (.inr (.inr ()))
      simp only [linkEq, Pi.zero_apply] at this
      simp only [uM, bs, ite_true, Bool.false_eq_true, ite_false, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val_fin_one]
      linear_combination this
  · intro h
    ext i
    rcases i with ⟨σ, s⟩ | σ | _
    · have := linked_two.1 (h.ends σ s)
      simp only [nb, uE, uM, Sum.elim_inl, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_fin_one] at this
      simp only [linkEq, Pi.zero_apply]
      linear_combination this
    · have := linked_two.1 (h.center σ)
      simp only [nb, uC, uM, Sum.elim_inr, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_fin_one] at this
      simp only [linkEq, Pi.zero_apply]
      linear_combination this
    · have := linked_two.1 h.mid
      simp only [uM, bs, ite_true, Bool.false_eq_true, ite_false, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val_fin_one] at this
      simp only [linkEq, Pi.zero_apply]
      linear_combination this

/-- The values `w`, `G`, `Z` at the nodes are close to those of the reference pair. -/
structure NodeNear (ρ w : Bool → ℝ) (G : ℝ) (Z : Bool → ℝ²) (ε : ℝ) : Prop where
  w_near : ∀ σ, |w σ - uW ρ σ| ≤ ε
  G_near : |G - 1| ≤ ε
  Z_near : ∀ σ, ‖Z σ‖ ≤ ε

lemma NodeNear.mono {ρ w : Bool → ℝ} {G : ℝ} {Z : Bool → ℝ²} {ε ε' : ℝ} (h : NodeNear ρ w G Z ε)
    (hε : ε ≤ ε') : NodeNear ρ w G Z ε' :=
  ⟨fun σ ↦ (h.1 σ).trans hε, h.2.trans hε, fun σ ↦ (h.3 σ).trans hε⟩

/-- **The nodes**, in the coordinates of the edge. For values at the four neighbors close to the
reference there are unique points `(0, ±w)` close to the reference and unique values there, with the
same height at both nodes, such that the seven links hold. -/
theorem exists_node_near {ρ : Bool → ℝ} (hρ : ∀ σ, 0 < ρ σ) : ∃ K r η : ℝ, 0 < K ∧ 0 < r ∧ 0 < η ∧
    ∀ (F : Bool ⊕ Bool → ℝ) (V : Bool ⊕ Bool → ℝ²) (ε : ℝ), ε < η →
      (∀ i, |F i - nbG ρ i| ≤ ε) → (∀ i, ‖V i - nb ρ i‖ ≤ ε) →
      ∃ (w : Bool → ℝ) (G : ℝ) (Z : Bool → ℝ²), NodeLinks (nb ρ) F V (uM w) (fun _ ↦ G) Z ∧
        NodeNear ρ w G Z (K * ε) ∧ ∀ (w' : Bool → ℝ) (G' : ℝ) (Z' : Bool → ℝ²),
          NodeNear ρ w' G' Z' r → NodeLinks (nb ρ) F V (uM w') (fun _ ↦ G') Z' →
          w' = w ∧ G' = G ∧ Z' = Z := by
  obtain ⟨K, r, η, hK, hr, hη, H⟩ := exists_solve (f := linkEq ρ) (p₀ := (nbG ρ, nb ρ))
    (u₀ := (uW ρ, 1, 0)) (by simp [Module.finrank_pi_fintype])
    (ContDiff.contDiffAt (by
      rw [contDiff_pi]
      rintro (⟨σ, s⟩ | σ | _) <;> simp only [linkEq] <;> fun_prop))
    (linkEq_iff.2 (node_linked hρ)) (by
      rintro ⟨w', G', Z'⟩ h
      have l : ∀ u v : ℝ, HasDerivAt (fun s : ℝ ↦ u + s * v) (1 * v) 0 := fun u v ↦
        ((hasDerivAt_id 0).mul_const _).const_add _
      obtain ⟨h1, h2, h3⟩ := node_nondegenerate (w := uW ρ) (w' := w') (G' := G') (Z' := Z') hρ
        (uW_pos hρ) (fun σ s ↦ by
          have h1 := hasDerivAt_pi.1 h (.inl (σ, s))
          have h2 := (((l (-bs s) (Z' σ 0)).mul_const (-bs s)).add
            ((l 0 (Z' σ 1)).mul ((l (uW ρ σ) (w' σ)).const_mul (bs σ)))).sub ((l 1 G').pow 2)
          have h3 := h1.unique (h2.congr_of_eventuallyEq (.of_forall fun s ↦ by
            simp only [linkEq, nb, nbG, uE, Prod.mk_add_mk, Prod.smul_mk, Pi.add_apply,
              Pi.sub_apply, Pi.mul_apply, Pi.pow_apply, Pi.smul_apply, PiLp.add_apply,
              PiLp.smul_apply, Pi.zero_apply, PiLp.zero_apply, smul_eq_mul, Sum.elim_inl,
              Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
            ring))
          simp only [Pi.zero_apply] at h3
          norm_num at h3
          linarith) (fun σ ↦ by
          have h1 := hasDerivAt_pi.1 h (.inr (.inl σ))
          have h2 := ((l (-(bs σ * ρ σ)) (Z' σ 1)).mul
            (((l (uW ρ σ) (w' σ)).const_mul (bs σ)).sub_const (bs σ * ρ σ))).sub
            ((l (1 - uR ρ σ) G').pow 2)
          have h3 := h1.unique (h2.congr_of_eventuallyEq (.of_forall fun s ↦ by
            simp only [linkEq, nb, nbG, uC, Prod.mk_add_mk, Prod.smul_mk, Pi.add_apply,
              Pi.sub_apply, Pi.mul_apply, Pi.pow_apply, Pi.smul_apply, PiLp.add_apply,
              PiLp.smul_apply, Pi.zero_apply, PiLp.zero_apply, smul_eq_mul, Sum.elim_inr,
              Matrix.cons_val_one, Matrix.cons_val_fin_one]
            ring))
          simp only [Pi.zero_apply] at h3
          norm_num at h3
          linear_combination -h3 + ρ σ * w' σ * bs_sq σ) (by
          have h1 := hasDerivAt_pi.1 h (.inr (.inr ()))
          have h2 := (l 0 (Z' true 1 - Z' false 1)).mul (l (uW ρ true + uW ρ false)
            (w' true + w' false))
          have h3 := h1.unique (h2.congr_of_eventuallyEq (.of_forall fun s ↦ by
            simp only [linkEq, Prod.mk_add_mk, Prod.smul_mk, Pi.add_apply,
              Pi.mul_apply, Pi.smul_apply, PiLp.add_apply,
              PiLp.smul_apply, Pi.zero_apply, PiLp.zero_apply, smul_eq_mul]
            ring))
          simp only [Pi.zero_apply] at h3
          linarith)
      rw [h1, h2, h3]
      rfl)
  refine ⟨K, r / 2, η, hK, by positivity, hη, fun F V ε hε hF hV ↦ ?_⟩
  have hε0 : 0 ≤ ε := (abs_nonneg _).trans (hF (.inl true))
  have hp : ‖(F, V) - (nbG ρ, nb ρ)‖ ≤ ε := by
    rw [Prod.mk_sub_mk, Prod.norm_mk]
    exact max_le ((pi_norm_le_iff_of_nonneg hε0).2 hF) ((pi_norm_le_iff_of_nonneg hε0).2 hV)
  have hn : ∀ (w : Bool → ℝ) (G : ℝ) (Z : Bool → ℝ²) (ε : ℝ), 0 ≤ ε →
      (‖(w, G, Z) - (uW ρ, 1, 0)‖ ≤ ε ↔ NodeNear ρ w G Z ε) := fun w G Z ε hε ↦ by
    rw [Prod.mk_sub_mk, Prod.mk_sub_mk, Prod.norm_mk, Prod.norm_mk, max_le_iff, max_le_iff,
      pi_norm_le_iff_of_nonneg hε, sub_zero, pi_norm_le_iff_of_nonneg hε]
    exact ⟨fun h ↦ ⟨h.1, h.2.1, h.2.2⟩, fun h ↦ ⟨h.1, h.2, h.3⟩⟩
  obtain ⟨⟨w, G, Z⟩, h1, h2, -, h3⟩ := H (F, V) (hp.trans_lt hε)
  have h4 := h2.trans (mul_le_mul_of_nonneg_left hp hK.le)
  refine ⟨w, G, Z, linkEq_iff.1 h1, (hn _ _ _ _ (by positivity)).1 h4, fun w' G' Z' hN h ↦ ?_⟩
  have h5 := h3 (w', G', Z')
    (((hn _ _ _ _ (by positivity)).2 hN).trans_lt (by linarith)) (linkEq_iff.2 h)
  exact ⟨congrArg Prod.fst h5, congrArg (fun z ↦ z.2.1) h5, congrArg (fun z ↦ z.2.2) h5⟩

/-- Links do not depend on the coordinates. -/
theorem linked_map (R : ℝ² ≃ₗᵢ[ℝ] ℝ²) (m : ℝ²) {q Z q' Z' : ℝ²} {G G' : ℝ} :
    Linked (m + R q) G (m + R Z) (m + R q') G' (m + R Z') ↔ Linked q G Z q' G' Z' := by
  rw [Linked, Linked, add_sub_add_left_eq_sub, add_sub_add_left_eq_sub, ← map_sub, ← map_sub,
    R.inner_map_map]

/-- Links are preserved if lengths are multiplied by `l`, the scalar by `l D` and the vector by
`l D²`. So it suffices to consider triangles of unit size and slope. -/
theorem linked_scale {l D : ℝ} (hl : l ≠ 0) (hD : D ≠ 0) {q Z q' Z' : ℝ²} {G G' : ℝ} :
    Linked (l • q) (l * D * G) ((l * D ^ 2) • Z) (l • q') (l * D * G') ((l * D ^ 2) • Z') ↔
      Linked q G Z q' G' Z' := by
  rw [Linked, Linked, ← smul_sub, ← smul_sub, real_inner_smul_left, real_inner_smul_right,
    ← mul_sub, mul_pow, show l * D ^ 2 * (l * ⟪Z' - Z, q' - q⟫) =
      (l * D) ^ 2 * ⟪Z' - Z, q' - q⟫ by ring]
  exact mul_right_inj' (by positivity)

lemma NodeLinks.map (R : ℝ² ≃ₗᵢ[ℝ] ℝ²) (m : ℝ²) {q V : Bool ⊕ Bool → ℝ²} {F : Bool ⊕ Bool → ℝ}
    {M Z : Bool → ℝ²} {G : Bool → ℝ} : NodeLinks (fun i ↦ m + R (q i)) F (fun i ↦ m + R (V i))
      (fun σ ↦ m + R (M σ)) G (fun σ ↦ m + R (Z σ)) ↔ NodeLinks q F V M G Z :=
  ⟨fun h ↦ ⟨fun σ s ↦ (linked_map R m).1 (h.1 σ s), fun σ ↦ (linked_map R m).1 (h.2 σ),
    (linked_map R m).1 h.3⟩, fun h ↦ ⟨fun σ s ↦ (linked_map R m).2 (h.1 σ s),
    fun σ ↦ (linked_map R m).2 (h.2 σ), (linked_map R m).2 h.3⟩⟩

/-- What is required from the nodes: the links hold and the values are close to the reference, in
the coordinates of the edge. The edge has the midpoint `m` and the endpoints `m + L (uE s)`; `F`,
`V` are the values of the neighbors. -/
structure IsNode (ρ : Bool → ℝ) (m : ℝ²) (L : ℝ² ≃ₗᵢ[ℝ] ℝ²) (F : Bool ⊕ Bool → ℝ)
    (V : Bool ⊕ Bool → ℝ²) (ε : ℝ) (w : Bool → ℝ) (G : ℝ) (Z : Bool → ℝ²) : Prop where
  links : NodeLinks (fun i ↦ m + L (nb ρ i)) F V (fun σ ↦ m + L (uM w σ)) (fun _ ↦ G) Z
  near : NodeNear ρ w G (fun σ ↦ Z σ - m) ε

/-- **The nodes at an edge**, in any position. They are in the interior of the segments between the
midpoint and the centers. -/
theorem exists_node_pos {ρ : Bool → ℝ} (hρ : ∀ σ, 0 < ρ σ) : ∃ K η : ℝ, 0 < K ∧ 0 < η ∧
    ∀ (m : ℝ²) (L : ℝ² ≃ₗᵢ[ℝ] ℝ²) (F : Bool ⊕ Bool → ℝ) (V : Bool ⊕ Bool → ℝ²) (ε : ℝ), ε < η →
      (∀ i, |F i - nbG ρ i| ≤ ε) → (∀ i, ‖V i - (m + L (nb ρ i))‖ ≤ ε) →
      ∃ (w : Bool → ℝ) (G : ℝ) (Z : Bool → ℝ²), (∀ σ, 0 < w σ ∧ w σ < ρ σ) ∧
        IsNode ρ m L F V (K * ε) w G Z ∧ ∀ (w' : Bool → ℝ) (G' : ℝ) (Z' : Bool → ℝ²),
          IsNode ρ m L F V η w' G' Z' → w' = w ∧ G' = G ∧ Z' = Z := by
  obtain ⟨K, r, η, hK, hr, hη, H⟩ := exists_node_near hρ
  obtain ⟨d, hd, hd'⟩ : ∃ d : ℝ, 0 < d ∧ ∀ σ, d ≤ uW ρ σ ∧ d ≤ ρ σ - uW ρ σ := by
    have h1 := uW_pos hρ
    have h2 := fun σ ↦ sub_pos.2 (uW_lt hρ σ)
    refine ⟨min (min (uW ρ true) (uW ρ false)) (min (ρ true - uW ρ true) (ρ false - uW ρ false)),
      lt_min (lt_min (h1 _) (h1 _)) (lt_min (h2 _) (h2 _)), fun σ ↦ ?_⟩
    cases σ
    exacts [⟨(min_le_left _ _).trans (min_le_right _ _),
      (min_le_right _ _).trans (min_le_right _ _)⟩,
      ⟨(min_le_left _ _).trans (min_le_left _ _), (min_le_right _ _).trans (min_le_left _ _)⟩]
  refine ⟨K, min r (min η (d / K)), hK, by positivity, fun m L F V ε hε hF hV ↦ ?_⟩
  obtain ⟨-, hε⟩ := lt_min_iff.1 hε
  obtain ⟨hε1, hε2⟩ := lt_min_iff.1 hε
  rw [lt_div_iff₀ hK, mul_comm] at hε2
  -- `W ↦ m + L W` maps the coordinates of the edge to the plane
  have hback : ∀ W, m + L (L.symm (W - m)) = W := fun W ↦ by
    rw [L.apply_symm_apply, add_sub_cancel]
  have hdist : ∀ W w, ‖L.symm (W - m) - w‖ = ‖W - (m + L w)‖ := fun W w ↦ by
    rw [← L.norm_map, map_sub, L.apply_symm_apply, sub_sub]
  obtain ⟨w, G, Z, l, n, u⟩ := H F (fun i ↦ L.symm (V i - m)) ε hε1 hF
    fun i ↦ (hdist _ _).trans_le (hV i)
  refine ⟨w, G, fun σ ↦ m + L (Z σ), fun σ ↦ ?_, ⟨?_, n.1, n.2, fun σ ↦ ?_⟩,
    fun w' G' Z' h ↦ ?_⟩
  · obtain ⟨d1, d2⟩ := abs_le.1 (n.w_near σ)
    obtain ⟨d3, d4⟩ := hd' σ
    exact ⟨by linarith, by linarith⟩
  · have := (NodeLinks.map L m).2 l
    simp only [hback] at this
    exact this
  · rw [add_sub_cancel_left, L.norm_map]
    exact n.Z_near σ
  · obtain ⟨e1, e2, e3⟩ := u w' G' (fun σ ↦ L.symm (Z' σ - m))
      ⟨fun σ ↦ (h.2.1 σ).trans (min_le_left _ _), h.2.2.trans (min_le_left _ _), fun σ ↦ by
        rw [L.symm.norm_map]
        exact (h.2.3 σ).trans (min_le_left _ _)⟩ (by
        rw [← NodeLinks.map L m]
        simp only [hback]
        exact h.1)
    exact ⟨e1, e2, funext fun σ ↦ by rw [← e3, hback]⟩

/-! ### The affine pairs -/

/-- The gradient of an affine function on a triangle depends continuously on the sides `a`, `b` of
the triangle and on the differences `s`, `t` of the values. -/
theorem exists_gradient {a₀ b₀ : ℝ²} (h : LinearIndependent ℝ ![a₀, b₀]) (γ₀ : ℝ²) :
    ∃ K η : ℝ, 0 < K ∧ 0 < η ∧ ∀ (a b : ℝ²) (s t ε : ℝ), ε < η → ‖a - a₀‖ ≤ ε → ‖b - b₀‖ ≤ ε →
      |s - ⟪γ₀, a₀⟫| ≤ ε → |t - ⟪γ₀, b₀⟫| ≤ ε →
      LinearIndependent ℝ ![a, b] ∧ ∃ γ : ℝ², ⟪γ, a⟫ = s ∧ ⟪γ, b⟫ = t ∧ ‖γ - γ₀‖ ≤ K * ε := by
  set f : ((ℝ² × ℝ²) × (ℝ × ℝ)) × ℝ² → ℝ × ℝ := fun z ↦
    (⟪z.2, z.1.1.1⟫ - z.1.2.1, ⟪z.2, z.1.1.2⟫ - z.1.2.2) with hf
  obtain ⟨K, r, η, hK, -, hη, H⟩ := exists_solve (f := f)
    (p₀ := ((a₀, b₀), (⟪γ₀, a₀⟫, ⟪γ₀, b₀⟫))) (u₀ := γ₀) (by simp)
    (ContDiff.contDiffAt (((ContDiff.inner ℝ (by fun_prop) (by fun_prop)).sub (by fun_prop)).prodMk
      ((ContDiff.inner ℝ (by fun_prop) (by fun_prop)).sub (by fun_prop))))
    (by simp [hf]) (by
      intro u hu
      have h1 : ∀ v, HasDerivAt (fun s : ℝ ↦ ⟪γ₀ + s • u, v⟫ - ⟪γ₀, v⟫) ⟪u, v⟫ 0 := fun v ↦ by
        have h2 : HasDerivAt (fun s : ℝ ↦ s * ⟪u, v⟫) (1 * ⟪u, v⟫) 0 :=
          (hasDerivAt_id 0).mul_const _
        rw [one_mul] at h2
        refine h2.congr_of_eventuallyEq (.of_forall fun s ↦ ?_)
        simp only [inner_add_left, real_inner_smul_left, add_sub_cancel_left]
      have h3 := hu.unique ((h1 a₀).prodMk (h1 b₀))
      have h4 : ⟪u, a₀⟫ = 0 := (congrArg Prod.fst h3).symm
      have h5 : ⟪u, b₀⟫ = 0 := (congrArg Prod.snd h3).symm
      exact (center_nondegenerate (R := 1) (q₁ := 0) (q₂ := a₀) (q₃ := b₀) (G' := 0) one_ne_zero
        (by simpa using h) (by simp) (by simp [h4]) (by simp [h5])).2)
  have ho := (isOpen_setOfPred_linearIndependent (𝕜 := ℝ) (E := ℝ²) (ι := Fin 2)).mem_nhds h
  obtain ⟨η', hη', hli⟩ := Metric.mem_nhds_iff.1 ho
  refine ⟨K, min η η', hK, by positivity, fun a b s t ε hε ha hb hs ht ↦ ⟨?_, ?_⟩⟩
  · refine hli ?_
    rw [mem_ball, dist_eq_norm, pi_norm_lt_iff hη']
    intro i
    fin_cases i
    exacts [ha.trans_lt (hε.trans_le (min_le_right _ _)),
      hb.trans_lt (hε.trans_le (min_le_right _ _))]
  · have hp : ‖((a, b), (s, t)) - ((a₀, b₀), (⟪γ₀, a₀⟫, ⟪γ₀, b₀⟫))‖ ≤ ε :=
      max_le (max_le ha hb) (max_le hs ht)
    obtain ⟨γ, h1, h2, -⟩ := H ((a, b), (s, t)) (hp.trans_lt (hε.trans_le (min_le_left _ _)))
    refine ⟨γ, sub_eq_zero.1 (congrArg Prod.fst h1), sub_eq_zero.1 (congrArg Prod.snd h1),
      h2.trans (mul_le_mul_of_nonneg_left hp hK.le)⟩

/-- **The affine pair on a small triangle.** The reference has the sides `a₀`, `b₀` and the
gradients `g₀`, `A₀`. If the sides and the differences of the values change by at most `ε`, the
gradients change by at most `K ε`. If the vertices are linked the pair is exact. -/
theorem exists_affine {a₀ b₀ : ℝ²} (h : LinearIndependent ℝ ![a₀, b₀]) (g₀ : ℝ² →L[ℝ] ℝ)
    (A₀ : ℝ² →L[ℝ] ℝ²) : ∃ K η : ℝ, 0 < K ∧ 0 < η ∧
    ∀ (a b : ℝ²) (s t : ℝ) (v w : ℝ²) (ε : ℝ), ε < η → ‖a - a₀‖ ≤ ε → ‖b - b₀‖ ≤ ε →
      |s - g₀ a₀| ≤ ε → |t - g₀ b₀| ≤ ε → ‖v - A₀ a₀‖ ≤ ε → ‖w - A₀ b₀‖ ≤ ε →
      LinearIndependent ℝ ![a, b] ∧ ∃ (g : ℝ² →L[ℝ] ℝ) (A : ℝ² →L[ℝ] ℝ²),
        g a = s ∧ g b = t ∧ A a = v ∧ A b = w ∧ ‖g - g₀‖ ≤ K * ε ∧ ‖A - A₀‖ ≤ K * ε ∧
        (⟪v, a⟫ = s ^ 2 → ⟪w, b⟫ = t ^ 2 → ⟪w - v, b - a⟫ = (t - s) ^ 2 →
          ∀ d, ⟪A d, d⟫ = g d ^ 2) := by
  -- every functional is the scalar product with a vector
  have key : ∀ l : ℝ² →L[ℝ] ℝ, ∃ K η : ℝ, 0 < K ∧ 0 < η ∧ ∀ (a b : ℝ²) (s t ε : ℝ), ε < η →
      ‖a - a₀‖ ≤ ε → ‖b - b₀‖ ≤ ε → |s - l a₀| ≤ ε → |t - l b₀| ≤ ε →
      LinearIndependent ℝ ![a, b] ∧ ∃ g : ℝ² →L[ℝ] ℝ, g a = s ∧ g b = t ∧ ‖g - l‖ ≤ K * ε :=
    fun l ↦ by
      set T := InnerProductSpace.toDual ℝ ℝ² with hT
      obtain ⟨K, η, hK, hη, H⟩ := exists_gradient h (T.symm l)
      refine ⟨K, η, hK, hη, fun a b s t ε hε ha hb hs ht ↦ ?_⟩
      have e : ∀ d, ⟪T.symm l, d⟫ = l d := fun d ↦ InnerProductSpace.toDual_symm_apply
      obtain ⟨h1, γ, h2, h3, h4⟩ := H a b s t ε hε ha hb (by rwa [e]) (by rwa [e])
      refine ⟨h1, T γ, h2, h3, ?_⟩
      rwa [show T γ - l = T (γ - T.symm l) by rw [map_sub, T.apply_symm_apply], T.norm_map]
  have hc : ∀ (v : ℝ²) (i : Fin 2), |v i| ≤ ‖v‖ := fun v i ↦ PiLp.norm_apply_le v i
  obtain ⟨K₀, η₀, hK₀, hη₀, P₀⟩ := key g₀
  obtain ⟨K₁, η₁, hK₁, hη₁, P₁⟩ := key ((EuclideanSpace.proj 0 : ℝ² →L[ℝ] ℝ) ∘L A₀)
  obtain ⟨K₂, η₂, hK₂, hη₂, P₂⟩ := key ((EuclideanSpace.proj 1 : ℝ² →L[ℝ] ℝ) ∘L A₀)
  refine ⟨K₀ + K₁ + K₂, min η₀ (min η₁ η₂), by positivity, by positivity,
    fun a b s t v w ε hε ha hb hs ht hv hw ↦ ?_⟩
  obtain ⟨n0, hε'⟩ := lt_min_iff.1 hε
  obtain ⟨n1, n2⟩ := lt_min_iff.1 hε'
  have hε0 : 0 ≤ ε := (norm_nonneg _).trans ha
  obtain ⟨li, g, g1, g2, g3⟩ := P₀ a b s t ε n0 ha hb hs ht
  obtain ⟨-, A₁, a1, a2, a3⟩ :=
    P₁ a b (v 0) (w 0) ε n1 ha hb ((hc _ 0).trans hv) ((hc _ 0).trans hw)
  obtain ⟨-, A₂, b1, b2, b3⟩ :=
    P₂ a b (v 1) (w 1) ε n2 ha hb ((hc _ 1).trans hv) ((hc _ 1).trans hw)
  set A : ℝ² →L[ℝ] ℝ² :=
    A₁.smulRight (EuclideanSpace.single 0 1) + A₂.smulRight (EuclideanSpace.single 1 1) with hA
  have A0 : ∀ d, A d 0 = A₁ d := fun d ↦ by simp [hA]
  have A1 : ∀ d, A d 1 = A₂ d := fun d ↦ by simp [hA]
  have Aa : A a = v := by
    ext i
    fin_cases i
    exacts [(A0 a).trans a1, (A1 a).trans b1]
  have Ab : A b = w := by
    ext i
    fin_cases i
    exacts [(A0 b).trans a2, (A1 b).trans b2]
  have k0 : 0 ≤ K₀ * ε := by positivity
  have k1 : 0 ≤ K₁ * ε := by positivity
  have k2 : 0 ≤ K₂ * ε := by positivity
  refine ⟨li, g, A, g1, g2, Aa, Ab, by linarith, ?_, fun l1 l2 l3 ↦
    exact_of_linked g A li (by rw [Aa, g1, l1]) (by rw [Ab, g2, l2])
      (by rw [map_sub, map_sub, Aa, Ab, g1, g2, l3])⟩
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun d ↦ ?_
  have e0 : |(A d - A₀ d) 0| ≤ K₁ * ε * ‖d‖ := by
    rw [PiLp.sub_apply, A0]
    exact (A₁ - (EuclideanSpace.proj 0 : ℝ² →L[ℝ] ℝ) ∘L A₀).le_of_opNorm_le a3 d
  have e1 : |(A d - A₀ d) 1| ≤ K₂ * ε * ‖d‖ := by
    rw [PiLp.sub_apply, A1]
    exact (A₂ - (EuclideanSpace.proj 1 : ℝ² →L[ℝ] ℝ) ∘L A₀).le_of_opNorm_le b3 d
  have e2 : ‖A d - A₀ d‖ ≤ |(A d - A₀ d) 0| + |(A d - A₀ d) 1| := by
    rw [EuclideanSpace.norm_eq, Fin.sum_univ_two, Real.norm_eq_abs, Real.norm_eq_abs]
    refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
    nlinarith [mul_nonneg (abs_nonneg ((A d - A₀ d) 0)) (abs_nonneg ((A d - A₀ d) 1))]
  have e3 : 0 ≤ K₀ * ε * ‖d‖ := by positivity
  calc ‖(A - A₀) d‖ = ‖A d - A₀ d‖ := rfl
    _ ≤ K₁ * ε * ‖d‖ + K₂ * ε * ‖d‖ := by linarith
    _ ≤ _ := by linarith

end Confinement
