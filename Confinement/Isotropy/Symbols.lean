/-
Copyright (c) 2026 Sergio Conti, Francesco Maggi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sergio Conti, Francesco Maggi
-/
import Mathlib

/-!
# Families of functions with scale invariant estimates

In [CM], Section 5.2, most functions satisfy estimates of the form `|∇ⁿf| ≤ Cₙ w l⁻ⁿ` for all `n`,
with a weight `w` and a scale `l`. We formalize this for families, so that the constants need not be
written down. For an index `i` let `x i` be a point, `l i > 0` the scale and `w i ≥ 0` the weight.
`Sym x l w f` states that `f i` is smooth at `x i` and `|∇ⁿ(f i)(x i)| ≤ Cₙ (w i) (l i)⁻ⁿ`, with
`Cₙ` independent of `i`. The index contains all data, including the point.
-/

open Filter Topology Set
open scoped ContDiff

namespace Confinement

variable {I X E F G : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G]

/-- `|∇ⁿ(f i)(x i)| ≤ Cₙ (w i) (l i)⁻ⁿ`, with constants independent of `i`. -/
structure Sym (x : I → X) (l w : I → ℝ) (f : I → X → E) : Prop where
  smooth : ∀ i, ContDiffAt ℝ ∞ (f i) (x i)
  bound : ∀ n : ℕ, ∃ C, 0 ≤ C ∧ ∀ i, ‖iteratedFDeriv ℝ n (f i) (x i)‖ ≤ C * w i / l i ^ n

lemma ContDiffAt.exists_open {f : X → E} {x : X} (h : ContDiffAt ℝ ∞ f x) (n : ℕ) :
    ∃ s, IsOpen s ∧ x ∈ s ∧ ContDiffOn ℝ n f s := by
  obtain ⟨u, hu, hf⟩ := h.contDiffOn (m := n) (by exact_mod_cast le_top) (by simp)
  obtain ⟨s, hs, hso, hx⟩ := mem_nhds_iff.1 hu
  exact ⟨s, hso, hx, hf.mono hs⟩

namespace Sym

variable {x : I → X} {l w w' : I → ℝ} {f g : I → X → E}

lemma congr (h : Sym x l w f) (hfg : ∀ i, g i =ᶠ[𝓝 (x i)] f i) : Sym x l w g where
  smooth i := (h.smooth i).congr_of_eventuallyEq (hfg i)
  bound n := by
    obtain ⟨C, hC, h⟩ := h.bound n
    refine ⟨C, hC, fun i ↦ ?_⟩
    rw [((hfg i).iteratedFDeriv ℝ n).eq_of_nhds]
    exact h i

/-- A larger weight. -/
lemma mono (h : Sym x l w f) (hl : ∀ i, 0 < l i) {K : ℝ} (hK : 0 ≤ K)
    (hw : ∀ i, w i ≤ K * w' i) : Sym x l w' f where
  smooth := h.smooth
  bound n := by
    obtain ⟨C, hC, h⟩ := h.bound n
    refine ⟨C * K, by positivity, fun i ↦ (h i).trans ?_⟩
    have := hl i
    rw [mul_assoc]
    gcongr
    exact hw i

/-- A smaller scale. -/
lemma scale {l' : I → ℝ} (h : Sym x l w f) (hl' : ∀ i, 0 < l' i) (hw : ∀ i, 0 ≤ w i) {K : ℝ}
    (hK : 0 ≤ K) (hll : ∀ i, l' i ≤ K * l i) (hl : ∀ i, 0 < l i) : Sym x l' w f where
  smooth := h.smooth
  bound n := by
    obtain ⟨C, hC, h⟩ := h.bound n
    refine ⟨C * K ^ n, by positivity, fun i ↦ (h i).trans ?_⟩
    have h1 := hl i
    have h2 := hl' i
    have h3 := hw i
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    calc _ ≤ C * w i * (K * l i) ^ n := by gcongr; exact hll i
      _ = _ := by rw [mul_pow]; ring

lemma const {c : I → E} (hl : ∀ i, 0 < l i) (hw : ∀ i, 0 ≤ w i) {K : ℝ} (hK : 0 ≤ K)
    (hc : ∀ i, ‖c i‖ ≤ K * w i) : Sym x l w fun i _ ↦ c i where
  smooth i := contDiffAt_const
  bound n := by
    refine ⟨K, hK, fun i ↦ ?_⟩
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simpa using hc i
    · rw [iteratedFDeriv_const_of_ne hn.ne']
      have := hl i
      have := hw i
      simp only [Pi.zero_apply, norm_zero]
      positivity

lemma add (hf : Sym x l w f) (hg : Sym x l w g) : Sym x l w fun i y ↦ f i y + g i y where
  smooth i := (hf.smooth i).add (hg.smooth i)
  bound n := by
    obtain ⟨C, hC, hf'⟩ := hf.bound n
    obtain ⟨D, hD, hg'⟩ := hg.bound n
    refine ⟨C + D, by positivity, fun i ↦ ?_⟩
    have h1 := iteratedFDeriv_add_apply (i := n) ((hf.smooth i).of_le (by exact_mod_cast le_top))
      ((hg.smooth i).of_le (by exact_mod_cast le_top))
    have h2 : (fun y ↦ f i y + g i y) = f i + g i := rfl
    rw [h2, h1]
    refine (norm_add_le _ _).trans ((add_le_add (hf' i) (hg' i)).trans (le_of_eq ?_))
    ring

lemma sum {J : Type*} (s : Finset J) {f : J → I → X → E} (hl : ∀ i, 0 < l i)
    (hw : ∀ i, 0 ≤ w i) (hf : ∀ j ∈ s, Sym x l w (f j)) :
    Sym x l w fun i y ↦ ∑ j ∈ s, f j i y := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using const (c := fun _ ↦ (0 : E)) hl hw le_rfl (by simp)
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))

/-- Products. -/
lemma bilin (B : E →L[ℝ] F →L[ℝ] G) {g : I → X → F} (hl : ∀ i, 0 < l i) (hw : ∀ i, 0 ≤ w i)
    (hf : Sym x l w f) (hg : Sym x l w' g) :
    Sym x l (fun i ↦ w i * w' i) fun i y ↦ B (f i y) (g i y) where
  smooth i := B.isBoundedBilinearMap.contDiff.contDiffAt.comp₂ (hf.smooth i) (hg.smooth i)
  bound n := by
    choose C hC hf' using hf.bound
    choose D hD hg' using hg.bound
    refine ⟨‖B‖ * ∑ k ∈ Finset.range (n + 1), (n.choose k : ℝ) * C k * D (n - k),
      mul_nonneg (norm_nonneg _) (Finset.sum_nonneg fun k _ ↦
        mul_nonneg (mul_nonneg (by positivity) (hC _)) (hD _)), fun i ↦ ?_⟩
    obtain ⟨s, hs, hx, hfs⟩ := ContDiffAt.exists_open (hf.smooth i) n
    obtain ⟨t, ht, hxt, hgt⟩ := ContDiffAt.exists_open (hg.smooth i) n
    have hst := hs.inter ht
    have key := B.norm_iteratedFDerivWithin_le_of_bilinear (hfs.mono inter_subset_left)
      (hgt.mono inter_subset_right) hst.uniqueDiffOn ⟨hx, hxt⟩ (n := n) le_rfl
    simp only [iteratedFDerivWithin_of_isOpen _ hst ⟨hx, hxt⟩] at key
    refine key.trans ?_
    have hli := hl i
    have hwi := hw i
    rw [mul_div_assoc, mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg B)
    rw [Finset.sum_mul]
    refine Finset.sum_le_sum fun k hk ↦ ?_
    have hk' : k + (n - k) = n := by have := Finset.mem_range.1 hk; lia
    have h1 : 0 ≤ C k * w i / l i ^ k := (norm_nonneg _).trans (hf' k i)
    calc _ ≤ (n.choose k : ℝ) * (C k * w i / l i ^ k) * (D (n - k) * w' i / l i ^ (n - k)) := by
          gcongr
          exacts [hf' k i, hg' (n - k) i]
      _ = (n.choose k : ℝ) * C k * D (n - k) * (w i * w' i / (l i ^ k * l i ^ (n - k))) := by
          field_simp
      _ = _ := by rw [← pow_add, hk']

lemma mul {f g : I → X → ℝ} (hl : ∀ i, 0 < l i) (hw : ∀ i, 0 ≤ w i) (hf : Sym x l w f)
    (hg : Sym x l w' g) : Sym x l (fun i ↦ w i * w' i) fun i y ↦ f i y * g i y := by
  simpa using bilin (ContinuousLinearMap.mul ℝ ℝ) hl hw hf hg

lemma smul {f : I → X → ℝ} {g : I → X → F} (hl : ∀ i, 0 < l i) (hw : ∀ i, 0 ≤ w i)
    (hf : Sym x l w f) (hg : Sym x l w' g) :
    Sym x l (fun i ↦ w i * w' i) fun i y ↦ f i y • g i y := by
  simpa using bilin (ContinuousLinearMap.lsmul ℝ ℝ) hl hw hf hg

/-- Multiplication by numbers. -/
lemma const_smul {c : I → ℝ} (hl : ∀ i, 0 < l i)
    {K : ℝ} (hK : 0 ≤ K) (hc : ∀ i, |c i| * w i ≤ K * w' i) (hf : Sym x l w f) :
    Sym x l w' fun i y ↦ c i • f i y where
  smooth i := contDiffAt_const.smul (hf.smooth i)
  bound n := by
    obtain ⟨C, hC, h⟩ := hf.bound n
    refine ⟨C * K, by positivity, fun i ↦ ?_⟩
    rw [iteratedFDeriv_const_smul_apply' ((hf.smooth i).of_le (by exact_mod_cast le_top)),
      norm_smul, Real.norm_eq_abs]
    have h1 := hl i
    calc _ ≤ |c i| * (C * w i / l i ^ n) := by gcongr; exact h i
      _ = C * (|c i| * w i) / l i ^ n := by ring
      _ ≤ C * (K * w' i) / l i ^ n :=
          div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (hc i) hC) (by positivity)
      _ = _ := by ring

/-- Linear maps. -/
lemma clm (L : E →L[ℝ] F) (hf : Sym x l w f) :
    Sym x l w fun i y ↦ L (f i y) where
  smooth i := L.contDiff.contDiffAt.comp _ (hf.smooth i)
  bound n := by
    obtain ⟨C, hC, h⟩ := hf.bound n
    refine ⟨‖L‖ * C, by positivity, fun i ↦ ?_⟩
    have h1 := L.iteratedFDeriv_comp_left (hf.smooth i) (i := n) (by exact_mod_cast le_top)
    have h2 : (fun y ↦ L (f i y)) = L ∘ f i := rfl
    rw [h2, h1]
    refine (ContinuousLinearMap.norm_compContinuousMultilinearMap_le _ _).trans ?_
    rw [mul_assoc, mul_div_assoc]
    gcongr
    exact h i

/-- The derivative. -/
lemma fderiv (hf : Sym x l w f) : Sym x l (fun i ↦ w i / l i) fun i ↦ fderiv ℝ (f i) where
  smooth i := (hf.smooth i).fderiv_right (by simp)
  bound n := by
    obtain ⟨C, hC, h⟩ := hf.bound (n + 1)
    refine ⟨C, hC, fun i ↦ ?_⟩
    rw [norm_iteratedFDeriv_fderiv]
    refine (h i).trans (le_of_eq ?_)
    rw [pow_succ']
    field_simp

lemma fderiv_apply (hf : Sym x l w f) (d : X) :
    Sym x l (fun i ↦ w i / l i) fun i y ↦ _root_.fderiv ℝ (f i) y d :=
  clm (ContinuousLinearMap.apply ℝ E d) hf.fderiv

/-- Compositions with a function which is smooth on a neighborhood of the closure of the values. -/
lemma comp {φ : E → F} {U K : Set E} (hU : IsOpen U) (hφ : ContDiffOn ℝ ∞ φ U) (hK : IsCompact K)
    (hKU : K ⊆ U) (hl : ∀ i, 0 < l i) (hf : Sym x l (fun _ ↦ 1) f) (hfK : ∀ i, f i (x i) ∈ K) :
    Sym x l (fun _ ↦ 1) fun i y ↦ φ (f i y) where
  smooth i := (hφ.contDiffAt (hU.mem_nhds (hKU (hfK i)))).comp _ (hf.smooth i)
  bound n := by
    choose C hC hf' using hf.bound
    have h1 : ∀ k : ℕ, ∃ D, ∀ y ∈ K, ‖iteratedFDeriv ℝ k φ y‖ ≤ D := fun k ↦ by
      have : ContinuousOn (iteratedFDeriv ℝ k φ) U :=
        (hφ.continuousOn_iteratedFDerivWithin (m := k) (by exact_mod_cast le_top)
          hU.uniqueDiffOn).congr fun y hy ↦ (iteratedFDerivWithin_of_isOpen k hU hy).symm
      exact hK.exists_bound_of_continuousOn (this.mono hKU)
    choose D hD using h1
    set D' := ∑ k ∈ Finset.range (n + 1), |D k| with hD'
    set C' := 1 + ∑ k ∈ Finset.range (n + 1), C k with hC'
    have hC1 : 1 ≤ C' := le_add_of_nonneg_right (Finset.sum_nonneg fun k _ ↦ hC k)
    refine ⟨n.factorial * D' * C' ^ n, by positivity, fun i ↦ ?_⟩
    obtain ⟨s, hs, hx, hfs⟩ := ContDiffAt.exists_open (hf.smooth i) n
    have hs' : IsOpen (s ∩ f i ⁻¹' U) := hfs.continuousOn.isOpen_inter_preimage hs hU
    have hx' : x i ∈ s ∩ f i ⁻¹' U := ⟨hx, hKU (hfK i)⟩
    have hli := hl i
    have key := norm_iteratedFDerivWithin_comp_le (n := n) (C := D') (D := C' / l i)
      (hφ.of_le (by exact_mod_cast le_top)) (hfs.mono inter_subset_left) le_rfl hU.uniqueDiffOn
      hs'.uniqueDiffOn (fun y hy ↦ hy.2) hx' (fun k hk ↦ ?_) (fun k hk hkn ↦ ?_)
    · rw [iteratedFDerivWithin_of_isOpen _ hs' hx'] at key
      refine key.trans (le_of_eq ?_)
      rw [div_pow]
      ring
    · rw [iteratedFDerivWithin_of_isOpen _ hU (hKU (hfK i))]
      exact (hD k _ (hfK i)).trans ((le_abs_self _).trans (Finset.single_le_sum
        (f := fun k ↦ |D k|) (fun _ _ ↦ abs_nonneg _) (Finset.mem_range.2 (by lia))))
    · rw [iteratedFDerivWithin_of_isOpen _ hs' hx', div_pow]
      refine (hf' k i).trans ?_
      gcongr
      rw [mul_one]
      have h3 : C k ≤ ∑ k ∈ Finset.range (n + 1), C k :=
        Finset.single_le_sum (f := C) (fun k _ ↦ hC k) (Finset.mem_range.2 (by lia))
      calc C k ≤ C' := by rw [hC']; linarith
        _ ≤ C' ^ k := le_self_pow₀ hC1 (by lia)

/-- Restriction to a subfamily, or change of the index. -/
lemma reindex {J : Type*} (hf : Sym x l w f) (σ : J → I) :
    Sym (fun j ↦ x (σ j)) (fun j ↦ l (σ j)) (fun j ↦ w (σ j)) fun j ↦ f (σ j) where
  smooth j := hf.smooth (σ j)
  bound n := by
    obtain ⟨C, hC, h⟩ := hf.bound n
    exact ⟨C, hC, fun j ↦ h (σ j)⟩

lemma le_zero (hf : Sym x l w f) : ∃ C, 0 ≤ C ∧ ∀ i, ‖f i (x i)‖ ≤ C * w i := by
  obtain ⟨C, hC, h⟩ := hf.bound 0
  exact ⟨C, hC, fun i ↦ by simpa using h i⟩

lemma le_one (hf : Sym x l w f) :
    ∃ C, 0 ≤ C ∧ ∀ i, ‖_root_.fderiv ℝ (f i) (x i)‖ ≤ C * w i / l i := by
  obtain ⟨C, hC, h⟩ := hf.bound 1
  exact ⟨C, hC, fun i ↦ by simpa [norm_iteratedFDeriv_one] using h i⟩

end Sym

end Confinement
