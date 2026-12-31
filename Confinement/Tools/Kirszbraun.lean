/-
Copyright (c) 2026 Sergio Conti, Francesco Maggi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sergio Conti, Francesco Maggi
-/
import Confinement.Statement

/-!
# Kirszbraun's theorem

A `K`-Lipschitz map from a subset of a real inner product space `E` to a finite dimensional real
inner product space `F` has an extension to `E` with the same constant.

The main step is the extension to one point. Let `‖yᵢ - yⱼ‖ ≤ ‖xᵢ - xⱼ‖` for finitely many points,
and let `x` be given. We choose `y` as a minimizer of `maxᵢ (‖y - yᵢ‖² - ‖x - xᵢ‖²)`. Let `μ` be the
minimum. Then `y` is in the convex hull of the points `yᵢ` which attain the maximum, since otherwise
one could move `y` towards this hull and decrease the maximum. We write `∑ wᵢ (yᵢ - y) = 0`, expand
the square, and compare with `‖∑ wᵢ (xᵢ - x)‖² ≥ 0`. This gives `μ ≤ 0`.

Infinitely many points are treated by compactness of closed balls, and the extension to the whole
space follows from Zorn's lemma, applied to the graphs of Lipschitz maps.
-/

open Filter Topology
open scoped NNReal RealInnerProductSpace

namespace Confinement

namespace Kirsz

variable {ι E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F]

/-- If `∑ wᵢ uᵢ = 0` is a convex combination, `‖uᵢ - uⱼ‖ ≤ ‖vᵢ - vⱼ‖` and `‖uᵢ‖² = ‖vᵢ‖² + μ`, then
`μ ≤ 0`. -/
lemma excess_nonpos (t : Finset ι) (w : ι → ℝ) (u : ι → F) (v : ι → E) (μ : ℝ)
    (hw : ∀ i ∈ t, 0 ≤ w i) (h1 : ∑ i ∈ t, w i = 1) (h0 : ∑ i ∈ t, w i • u i = 0)
    (huv : ∀ i ∈ t, ∀ j ∈ t, ‖u i - u j‖ ≤ ‖v i - v j‖) (hμ : ∀ i ∈ t, ‖u i‖ ^ 2 = ‖v i‖ ^ 2 + μ) :
    μ ≤ 0 := by
  have hv : 0 ≤ ⟪∑ i ∈ t, w i • v i, ∑ i ∈ t, w i • v i⟫ := real_inner_self_nonneg
  have hu : ⟪∑ i ∈ t, w i • u i, ∑ i ∈ t, w i • u i⟫ = 0 := by rw [h0, inner_zero_left]
  have hs : ∑ i ∈ t, ∑ j ∈ t, w i * (w j * μ) = μ := by
    simp_rw [← Finset.mul_sum, ← Finset.sum_mul, h1, one_mul]
  simp_rw [sum_inner, inner_sum, real_inner_smul_left, real_inner_smul_right] at hv hu
  have key : ∑ i ∈ t, ∑ j ∈ t, (w i * (w j * ⟪v i, v j⟫) + w i * (w j * μ)) ≤
      ∑ i ∈ t, ∑ j ∈ t, w i * (w j * ⟪u i, u j⟫) := by
    refine Finset.sum_le_sum fun i hi ↦ Finset.sum_le_sum fun j hj ↦ ?_
    have h2 := pow_le_pow_left₀ (norm_nonneg _) (huv i hi j hj) 2
    rw [norm_sub_sq_real, norm_sub_sq_real, hμ i hi, hμ j hj] at h2
    have h3 : ⟪v i, v j⟫ + μ ≤ ⟪u i, u j⟫ := by linarith
    have h4 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h3 (hw j hj)) (hw i hi)
    linarith
  simp_rw [Finset.sum_add_distrib] at key
  linarith

/-- If `⟪d, z - y⟫ > 0`, then a small step from `y` in direction `d` decreases the distance to `z`.
-/
lemma eventually_closer (y z d : F) (h : 0 < ⟪d, z - y⟫) :
    ∀ᶠ s : ℝ in 𝓝[>] 0, ‖y + s • d - z‖ ^ 2 < ‖y - z‖ ^ 2 := by
  have h1 : ∀ᶠ s : ℝ in 𝓝 0, s * ‖d‖ ^ 2 < 2 * ⟪d, z - y⟫ := by
    have : Tendsto (fun s : ℝ ↦ s * ‖d‖ ^ 2) (𝓝 0) (𝓝 (0 * ‖d‖ ^ 2)) :=
      (continuous_id.mul continuous_const).tendsto _
    exact this.eventually_lt_const (by linarith)
  filter_upwards [nhdsWithin_le_nhds h1, self_mem_nhdsWithin] with s hs hs0
  have hs0 : 0 < s := hs0
  have h2 : y + s • d - z = s • d - (z - y) := by abel
  rw [h2, norm_sub_sq_real, real_inner_smul_left, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs,
    norm_sub_rev y z]
  nlinarith

/-- A point outside the convex hull of a finite set can be separated from it by a vector. -/
lemma exists_direction [FiniteDimensional ℝ F] {A : Set F} (hA : A.Finite) {y : F}
    (hy : y ∉ convexHull ℝ A) : ∃ d : F, ∀ z ∈ A, 0 < ⟪d, z - y⟫ := by
  obtain ⟨f, u, hf, hu⟩ := geometric_hahn_banach_point_closed (convex_convexHull ℝ A)
    (hA.isClosed_convexHull ℝ) hy
  refine ⟨(InnerProductSpace.toDual ℝ F).symm f, fun z hz ↦ ?_⟩
  rw [InnerProductSpace.toDual_symm_apply, map_sub]
  linarith [hu z (subset_convexHull ℝ A hz)]

/-- A minimizer of `maxᵢ (‖y - yᵢ‖² - rᵢ)` exists, and it is in the convex hull of the points `yᵢ`
which attain the maximum. -/
lemma exists_minimizer [FiniteDimensional ℝ F] [Finite ι] [Nonempty ι] (y : ι → F) (r : ι → ℝ) :
    ∃ (p : F) (μ : ℝ), (∀ i, ‖p - y i‖ ^ 2 - r i ≤ μ) ∧
      p ∈ convexHull ℝ (y '' {i | ‖p - y i‖ ^ 2 - r i = μ}) := by
  have := Fintype.ofFinite ι
  let φ : F → ℝ := fun p ↦ Finset.univ.sup' Finset.univ_nonempty fun i ↦ ‖p - y i‖ ^ 2 - r i
  have hle : ∀ p i, ‖p - y i‖ ^ 2 - r i ≤ φ p := fun p i ↦
    Finset.le_sup' (fun i ↦ ‖p - y i‖ ^ 2 - r i) (Finset.mem_univ i)
  have hc : Continuous φ := Continuous.finset_sup'_apply _ fun i _ ↦ by fun_prop
  have ht : Tendsto φ (cocompact F) atTop := by
    obtain ⟨i⟩ := ‹Nonempty ι›
    refine tendsto_atTop_mono (fun p ↦ hle p i) ?_
    refine tendsto_atTop_add_const_right _ _ ((tendsto_pow_atTop two_ne_zero).comp ?_)
    simpa only [dist_eq_norm] using tendsto_dist_right_cocompact_atTop (y i)
  obtain ⟨p, hp⟩ := hc.exists_forall_le ht
  refine ⟨p, φ p, hle p, ?_⟩
  by_contra hn
  obtain ⟨d, hd⟩ := exists_direction ((Set.toFinite _).image y) hn
  have hev : ∀ i, ∀ᶠ s : ℝ in 𝓝[>] 0, ‖p + s • d - y i‖ ^ 2 - r i < φ p := fun i ↦ by
    rcases (hle p i).eq_or_lt with h | h
    · filter_upwards [eventually_closer p (y i) d (hd _ ⟨i, h, rfl⟩)] with s hs
      linarith
    · have h1 : Continuous fun s : ℝ ↦ ‖p + s • d - y i‖ ^ 2 - r i := by fun_prop
      exact nhdsWithin_le_nhds (h1.continuousAt.eventually_lt_const (by simpa using h))
  obtain ⟨s, hs⟩ := (eventually_all.2 hev).exists
  exact (hp (p + s • d)).not_gt ((Finset.sup'_lt_iff _).2 fun i _ ↦ hs i)

/-- Extension to one point, for finitely many points and constant `1`. -/
lemma onePoint_finite [FiniteDimensional ℝ F] [Finite ι] (x : ι → E) (y : ι → F)
    (h : ∀ i j, ‖y i - y j‖ ≤ ‖x i - x j‖) (q : E) : ∃ p : F, ∀ i, ‖p - y i‖ ≤ ‖q - x i‖ := by
  rcases isEmpty_or_nonempty ι with hι | hι
  · exact ⟨0, fun i ↦ hι.elim i⟩
  obtain ⟨p, μ, hμ, hp⟩ := exists_minimizer y fun i ↦ ‖q - x i‖ ^ 2
  suffices hμ0 : μ ≤ 0 from
    ⟨p, fun i ↦ le_of_sq_le_sq (by linarith [hμ i]) (norm_nonneg _)⟩
  obtain ⟨κ, _, w, z, hw, h1, hz, hs⟩ := mem_convexHull_iff_exists_fintype.1 hp
  choose k hk hkz using hz
  have hk : ∀ i, ‖p - y (k i)‖ ^ 2 - ‖q - x (k i)‖ ^ 2 = μ := hk
  refine excess_nonpos Finset.univ w (fun i ↦ y (k i) - p) (fun i ↦ x (k i) - q) μ
    (fun i _ ↦ hw i) h1 ?_ (fun i _ j _ ↦ ?_) fun i _ ↦ ?_
  · simp_rw [smul_sub, Finset.sum_sub_distrib, ← Finset.sum_smul, h1, one_smul, hkz, hs, sub_self]
  · simpa only [sub_sub_sub_cancel_right] using h (k i) (k j)
  · rw [norm_sub_rev, norm_sub_rev (x (k i))]
    linarith [hk i]

/-- **Extension to one point**, for an arbitrary family of points and constant `1`. -/
lemma onePoint [FiniteDimensional ℝ F] (x : ι → E) (y : ι → F)
    (h : ∀ i j, ‖y i - y j‖ ≤ ‖x i - x j‖) (q : E) : ∃ p : F, ∀ i, ‖p - y i‖ ≤ ‖q - x i‖ := by
  classical
  rcases isEmpty_or_nonempty ι with hι | ⟨⟨a⟩⟩
  · exact ⟨0, fun i ↦ hι.elim i⟩
  obtain ⟨p, -, hp⟩ := (isCompact_closedBall (y a) ‖q - x a‖).inter_iInter_nonempty
    (fun i ↦ Metric.closedBall (y i) ‖q - x i‖) (fun i ↦ Metric.isClosed_closedBall) fun u ↦ by
      obtain ⟨p, hp⟩ := onePoint_finite (fun i : (insert a u : Finset ι) ↦ x i) (fun i ↦ y i)
        (fun i j ↦ h i j) q
      refine ⟨p, mem_closedBall_iff_norm.2 (hp ⟨a, Finset.mem_insert_self a u⟩), ?_⟩
      exact Set.mem_iInter₂.2 fun i hi ↦
        mem_closedBall_iff_norm.2 (hp ⟨i, Finset.mem_insert_of_mem hi⟩)
  exact ⟨p, fun i ↦ mem_closedBall_iff_norm.1 (Set.mem_iInter.1 hp i)⟩

/-- **Kirszbraun's theorem** for a real inner product space `E` and a finite dimensional real inner
product space `F`: a `K`-Lipschitz map from a subset of `E` to `F` has an extension to `E` with the
same constant. -/
theorem extend [FiniteDimensional ℝ F] {K : ℝ≥0} {s : Set E} {f : E → F}
    (hf : LipschitzOnWith K f s) : ∃ g : E → F, LipschitzWith K g ∧ Set.EqOn f g s := by
  let S : Set (Set (E × F)) := {G | ∀ a ∈ G, ∀ b ∈ G, ‖a.2 - b.2‖ ≤ K * ‖a.1 - b.1‖}
  have h0 : (fun x ↦ (x, f x)) '' s ∈ S := by
    rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩
    exact hf.norm_sub_le ha hb
  obtain ⟨G, hsG, hG⟩ := zorn_subset_nonempty S (fun c hc hch _ ↦ by
    refine ⟨⋃₀ c, ?_, fun _ ↦ Set.subset_sUnion_of_mem⟩
    rintro a ⟨A, hA, ha⟩ b ⟨B, hB, hb⟩
    rcases hch.total hA hB with h | h
    · exact hc hB a (h ha) b hb
    · exact hc hA a ha b (h hb)) _ h0
  have hGS : ∀ a ∈ G, ∀ b ∈ G, ‖a.2 - b.2‖ ≤ K * ‖a.1 - b.1‖ := hG.prop
  have hK : ∀ a b : E, ‖(K : ℝ) • a - (K : ℝ) • b‖ = K * ‖a - b‖ := fun a b ↦ by
    rw [← smul_sub, norm_smul, Real.norm_of_nonneg K.coe_nonneg]
  have hall : ∀ q : E, ∃ p : F, (q, p) ∈ G := fun q ↦ by
    obtain ⟨p, hp⟩ := onePoint (fun a : G ↦ (K : ℝ) • a.1.1) (fun a ↦ a.1.2)
      (fun a b ↦ by rw [hK]; exact hGS a a.2 b b.2) ((K : ℝ) • q)
    simp_rw [hK] at hp
    refine ⟨p, hG.le_of_ge (y := insert (q, p) G) ?_ (Set.subset_insert _ _) (Set.mem_insert _ _)⟩
    rintro a (rfl | ha) b (rfl | hb)
    · simp
    · exact hp ⟨b, hb⟩
    · rw [norm_sub_rev, norm_sub_rev a.1]
      exact hp ⟨a, ha⟩
    · exact hGS a ha b hb
  choose g hg using hall
  refine ⟨g, LipschitzWith.of_dist_le_mul fun a b ↦ ?_, fun a ha ↦ ?_⟩
  · simpa only [dist_eq_norm] using hGS _ (hg a) _ (hg b)
  · have h1 := hGS _ (hsG ⟨a, ha, rfl⟩) _ (hg a)
    simp only [sub_self, norm_zero, mul_zero] at h1
    exact sub_eq_zero.1 (norm_le_zero_iff.1 h1)

end Kirsz

/-- **Kirszbraun's theorem** for Euclidean spaces: a `K`-Lipschitz map from a subset of `ℝᵐ` to `ℝⁿ`
has an extension to `ℝᵐ` with the same constant. -/
theorem kirszbraun :
  ∀ (m n : ℕ) (K : ℝ≥0) (s : Set (EuclideanSpace ℝ (Fin m)))
    (f : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n)), LipschitzOnWith K f s →
    ∃ g : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n), LipschitzWith K g ∧ Set.EqOn f g s :=
  fun _ _ _ _ _ hf ↦ Kirsz.extend hf

end Confinement
