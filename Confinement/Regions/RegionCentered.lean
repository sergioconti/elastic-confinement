/-
Copyright (c) 2026 Sergio Conti, Francesco Maggi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sergio Conti, Francesco Maggi
-/
import Confinement.Regions.MeshCentered

/-!
# The gradients in the regions

[CM], Section 3.2, proof of (3.4), in the regions: the pairs of the sites (`site_cen`), of the
strips and tents (`edge_cen`) and of the junctions (`jun_cen`) are bounded in the gauge of the site
`s₁` of a dart in the same triangle. The comparison with the given pair is `Dart.diff_lp`: at a
point `z` the difference has the Lipschitz constants `C β(z)` and `C β(z) (M + β(z))`, where `M` is
a bound for the gradient of `F`.
-/

open Set Metric Filter Topology
open scoped RealInnerProductSpace NNReal

namespace Confinement

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)

open GFrame (J inner_two)

namespace Dyadic.Dart

variable {δ Cδ a₀ κ K B : ℝ} {F : ℝ² → ℝ} {V : ℝ² → ℝ²} {R : Region} {N : ℕ} {x : Key × ℕ → ℝ}
  {Y : Coord R.β R.A a₀} {G : ℝ² → ℝ} {Z : ℝ² → ℝ²} {g : Fc R.β R.A a₀ → ℝ²}
  {A : Fc R.β R.A a₀ → ℝ² →L[ℝ] ℝ²}

/-- The difference of the pair `(f, v)` and the given pair is Lipschitz at `z`, with the constants
in (3.4). -/
def DiffLp (F : ℝ² → ℝ) (V : ℝ² → ℝ²) (R : Region)
    (C Mf : ℝ) (f : ℝ² → ℝ) (v : ℝ² → ℝ²) (z : ℝ²) : Prop :=
  Lp (C * R.β z) (fun y ↦ f y - F y) z ∧ Lp (C * R.β z * (Mf + R.β z)) (fun y ↦ v y - V y) z

section

variable (hG : Good δ Cδ a₀ F V R) (M : MeshOK κ K N x Y)

include hG M in
/-- **The comparison with the given pair.** -/
theorem diff_lp (ha : 4 * cT K * a₀ ≤ 1) {Mf : ℝ} (hM : ∀ x ∈ R.Ω, ‖dvec F x‖ ≤ Mf)
    (e : Dart N x Y) {q : Fc R.β R.A a₀} {z : ℝ²} (hz : z ∈ tri (Y.S q))
    (he : e.s₁ ∈ tri (Y.S q)) {C : ℝ} (hC : 0 ≤ C) {f : ℝ² → ℝ} {v : ℝ² → ℝ²}
    (h : ∀ z', Cen (e.jet K F V).p (e.jet K F V).w (C * R.β e.s₁) f v z z') :
    DiffLp F V R (8 * (C + 20 + 5 * |Cδ|) ^ 2) Mf f v z := by
  have hA := hG.adm.A_pos
  have ha0 := hG.a_pos
  have hK := M.one_le
  have hs := one_le_starK
  have hcT : 4 * K ≤ cT K := by rw [cT]; linarith
  have ha1 : 4 * K * a₀ ≤ 1 := by nlinarith
  obtain ⟨n1, n2, n3⟩ := tri_near hG M ha1 he hz
  obtain ⟨n4, -, n6⟩ := tri_near hG M ha1 hz he
  have hx : e.s₁ ∈ R.Ω := by
    by_contra h0
    exact n1.ne' (hG.adm.β_zero _ h0)
  obtain ⟨t, ht⟩ : ∃ t, t = cT K * a₀ := ⟨_, rfl⟩
  have hc0 : 0 < cT K := by linarith
  have ht0 : 0 < t := by rw [ht]; positivity
  have ht4 : t ≤ 1 / 4 := by rw [ht]; linarith
  have b1 : z ∈ ball e.s₁ (t * (R.β e.s₁ / R.A)) := by
    rw [mem_ball, dist_eq_norm]
    refine n2.trans_lt ?_
    rw [ht]
    have : 0 < R.β e.s₁ / R.A := by positivity
    have : K * a₀ < cT K * a₀ := by
      gcongr
      linarith
    gcongr
  obtain ⟨C₀, hC₀⟩ : ∃ C₀, C₀ = C + 20 + 5 * |Cδ| := ⟨_, rfl⟩
  have h0 := abs_nonneg Cδ
  have h1 : 1 ≤ C₀ := by linarith
  have hp : ‖(e.jet K F V).p‖ ≤ Mf := hM _ hx
  have hMf : 0 ≤ Mf := (norm_nonneg _).trans hp
  have key : ∀ᶠ z' in 𝓝 z, |f z' - F z' - (f z - F z)| ≤ 2 * (C₀ * R.β e.s₁) * ‖z' - z‖ ∧ ‖v z' -
      V z' - (v z - V z)‖ ≤ (2 * (C₀ * R.β e.s₁) ^ 2 + 4 * (C₀ * R.β e.s₁) * Mf) * ‖z' - z‖ := by
    filter_upwards [isOpen_ball.mem_nhds b1] with z' hz'
    have k1 :=
      hG.adm.cen hG.δ_le hx ht0 ht4 (ball_subset_closedBall b1) (ball_subset_closedBall hz')
    rw [ht] at k1
    have k2 : Cen (e.jet K F V).p (e.jet K F V).w (C₀ * R.β e.s₁) F V z z' :=
      Cen.mono k1 (by positivity) (by rw [hC₀]; gcongr; linarith)
    exact ((h z').mono (by positivity) (by rw [hC₀]; gcongr; linarith)).sub k2 hp
  have c1 : 2 * (C₀ * R.β e.s₁) ≤ 8 * C₀ ^ 2 * R.β z := by
    calc _ ≤ 2 * (C₀ * (2 * R.β z)) := by gcongr
      _ = 4 * C₀ * R.β z := by ring
      _ ≤ _ := by
        gcongr
        · norm_num
        · exact le_self_pow₀ h1 two_ne_zero
  have c2 :
      2 * (C₀ * R.β e.s₁) ^ 2 + 4 * (C₀ * R.β e.s₁) * Mf ≤ 8 * C₀ ^ 2 * R.β z * (Mf + R.β z) := by
    have e1 : (C₀ * R.β e.s₁) ^ 2 ≤ (C₀ * (2 * R.β z)) ^ 2 := by gcongr
    have e2 : C₀ * R.β e.s₁ * Mf ≤ C₀ ^ 2 * (2 * R.β z) * Mf := by
      gcongr
      exact le_self_pow₀ h1 two_ne_zero
    linarith
  rw [← hC₀]
  constructor
  · filter_upwards [key] with z' hz'
    rw [Real.norm_eq_abs]
    exact hz'.1.trans (by gcongr)
  · filter_upwards [key] with z' hz'
    exact hz'.2.trans (by gcongr)

variable (S : ScalarOK B a₀ F R Y G g)

include hG M S

variable {r : ℝ} {m s : Dart N x Y → ℝ} (hr0 : 0 ≤ r) (hr1 : r ≤ 1)
  (hZ : ∀ q, ∀ z ∈ tri (Y.S q), Z z = V (Y.S q 0) + A q (z - Y.S q 0))
  (hA : ∀ q d, ⟪A q d, d⟫ = ⟪g q, d⟫ ^ 2) (Ve : VectorOK B a₀ F V R Y G Z)
  (hsmall : cE K B * (δ + a₀) ≤ 1) (hs : ∀ h : Dart N x Y, |s h| ≤ 1)

include hr0 hr1 hZ hA Ve hsmall hs

/-- The affine pairs of the sites. -/
lemma rel_site (e : Dart N x Y) (O v : ℝ²) (f : ℝ) : RelG (e.jet K F V).p (e.jet K F V).w
    (2 * (cV κ K B * R.β e.s₁)) ((e.ja K F V s).aff r O f v (g e.q) (e.rot g A)).p
    ((e.ja K F V s).aff r O f v (g e.q) (e.rot g A)).ω :=
  RelG.site hr0 hr1 (rel_tri hG M S hZ hA Ve hsmall e (.inl rfl))
    (rel_ja M S hs e (data hG M S hsmall e).1.le) O v f

/-- The affine pairs of the edges. -/
lemma rel_gam (e : Dart N x Y) : RelG (e.jet K F V).p (e.jet K F V).w
    (2 * (cV κ K B * R.β e.s₁)) (gam M F V g A r m s e).p (gam M F V g A r m s e).ω :=
  RelG.site hr0 hr1 ((rel_tri hG M S hZ hA Ve hsmall e (.inl rfl)).mean (rel_tri hG M S hZ hA Ve
    hsmall e (.inr rfl))) (rel_ja M S hs e (data hG M S hsmall e).1.le) _ _ _

/-- **The pairs of the sites.** -/
theorem site_cen (h : Dart N x Y) (z z' : ℝ²) : Cen (h.jet K F V).p (h.jet K F V).w
    (4 * cV κ K B * R.β h.s₁) (sG K F V g r s h) (sV K F V g A r s h) z z' := by
  have k := Cen.gauge (γ := (h.ja K F V s).aff r 0 (h.val F g 0) (h.valZ V A 0) (g h.q) (h.rot g A))
      (rel_site hG M S hr0 hr1 hZ hA Ve hsmall hs h 0 (h.valZ V A 0) (h.val F g 0)) le_rfl 0
      (f := fun _ ↦ 0) (v := fun _ ↦ 0) (z := z) (z' := z') (by simp) (by simp)
  have e1 : sG K F V g r s h = fun z ↦
      ((h.ja K F V s).aff r 0 (h.val F g 0) (h.valZ V A 0) (g h.q) (h.rot g A)).G 0 (z - 0) :=
    funext fun z ↦ by
    rw [(site_aff hA h 0 z).1, Aff.G, zero_add]
  have e2 : sV K F V g A r s h = fun z ↦
      ((h.ja K F V s).aff r 0 (h.val F g 0) (h.valZ V A 0) (g h.q) (h.rot g A)).V 0 0 (z - 0) :=
    funext fun z ↦ by
    rw [(site_aff hA h 0 z).2, Aff.V, mul_zero, zero_smul, zero_add, zero_add]
  rw [e1, e2, show 4 * cV κ K B * R.β h.s₁ = 2 * (2 * (cV κ K B * R.β h.s₁) + 0) by ring]
  exact k

/-- **The pairs of the strips and of the tents.** -/
theorem edge_cen (e : Dart N x Y) {C : ℝ} (hC : 1 ≤ C) {g' : ℝ² → ℝ} {v' : ℝ² → ℝ²}
    (h1 : ∀ a b, |g' a - g' b| ≤ C * ‖a - b‖) (h2 : ∀ a b, ‖v' a - v' b‖ ≤ C * ‖a - b‖)
    (z z' : ℝ²) : Cen (e.jet K F V).p (e.jet K F V).w ((4 * cV κ K B + 2 * C) * R.β e.s₁)
    (eG M F V g A r m s e g') (eV M F V g A r m s e g' v') z z' := by
  have hD := (data hG M S hsmall e).1
  obtain ⟨v0, v1, -⟩ := e.dir_spec M
  have hd := eu_dist M (m := m) e z' z
  have k := Cen.gauge (rel_gam (r := r) (m := m) hG M S hr0 hr1 hZ hA Ve hsmall hs e) (L :=
      C * R.β e.s₁) (by positivity) (e.cut m) (f := fun z ↦ R.β e.s₁ * ‖e.vec‖ * g' (eu m e z))
      (v := fun z ↦ (R.β e.s₁ ^ 2 * ‖e.vec‖) • un e.dir (v' (eu m e z))) (z := z) (z' := z') ?_ ?_
  · rw [show (4 * cV κ K B + 2 * C) * R.β e.s₁ =
      2 * (2 * (cV κ K B * R.β e.s₁) + C * R.β e.s₁) by ring]
    exact k
  · rw [← mul_sub, abs_mul, abs_of_pos (by positivity)]
    calc _ ≤ R.β e.s₁ * ‖e.vec‖ * (C * ‖eu m e z' - eu m e z‖) := by gcongr; exact h1 _ _
      _ = C * R.β e.s₁ * (‖e.vec‖ * ‖eu m e z' - eu m e z‖) := by ring
      _ = _ := by rw [hd]
  · have e1 : ∀ a b, un e.dir a - un e.dir b = un e.dir (a - b) := fun a b ↦ by
      simp only [un, PiLp.sub_apply]
      module
    beta_reduce
    rw [← smul_sub, e1, norm_smul, norm_un v1, Real.norm_of_nonneg (by positivity)]
    calc _ ≤ R.β e.s₁ ^ 2 * ‖e.vec‖ * (C * ‖eu m e z' - eu m e z‖) := by gcongr; exact h2 _ _
      _ = C * R.β e.s₁ ^ 2 * (‖e.vec‖ * ‖eu m e z' - eu m e z‖) := by ring
      _ = C * R.β e.s₁ ^ 2 * ‖z' - z‖ := by rw [hd]
      _ ≤ (C * C) * R.β e.s₁ ^ 2 * ‖z' - z‖ := by
        gcongr
        exact le_mul_of_one_le_left (by linarith) hC
      _ = _ := by ring

/-- **The pairs of the junctions**, with units such that `H ≤ β Λ`. -/
theorem jun_cen (h : Dart N x Y) (P : Dart N x Y → ℝ²) {Λ H U : ℝ} (hΛ : 0 < Λ) (hH : 0 ≤ H)
    (hU : 0 ≤ U) (u1 : H ≤ R.β h.s₁ * Λ) (u2 : U ≤ R.β h.s₁ ^ 2 * Λ) {C : ℝ} (hC : 1 ≤ C)
    {f : ℝ² → ℝ} {w : ℝ² → ℝ²} (h1 : ∀ a b, |f a - f b| ≤ C * ‖a - b‖)
    (h2 : ∀ a b, ‖w a - w b‖ ≤ C * ‖a - b‖) (O z z' : ℝ²) :
    Cen (h.jet K F V).p (h.jet K F V).w ((4 * cV κ K B + 2 * C) * R.β h.s₁)
    ((pr K F V g A r P s h h).jG O Λ H f) ((pr K F V g A r P s h h).jV O Λ H U f w) z z' := by
  have hD := (data hG M S hsmall h).1
  have hd : ‖z' - z‖ = Λ * ‖Aff.cX O Λ z' - Aff.cX O Λ z‖ := by
    rw [Aff.cX, Aff.cX, ← smul_sub, norm_smul, sub_sub_sub_cancel_right, norm_inv,
      Real.norm_of_nonneg hΛ.le, mul_inv_cancel_left₀ hΛ.ne']
  have k := Cen.gauge (γ := pr K F V g A r P s h h) (rel_site hG M S hr0 hr1 hZ hA Ve hsmall
      hs h _ _ _) (L := C * R.β h.s₁) (by positivity) O (f := fun z ↦ H * f (Aff.cX O Λ z))
      (v := fun z ↦ U • w (Aff.cX O Λ z)) (z := z) (z' := z') ?_ ?_
  · rw [show (4 * cV κ K B + 2 * C) * R.β h.s₁ =
      2 * (2 * (cV κ K B * R.β h.s₁) + C * R.β h.s₁) by ring]
    exact k
  · rw [← mul_sub, abs_mul, abs_of_nonneg hH]
    calc _ ≤ (R.β h.s₁ * Λ) * (C * ‖Aff.cX O Λ z' - Aff.cX O Λ z‖) := by gcongr; exact h1 _ _
      _ = C * R.β h.s₁ * (Λ * ‖Aff.cX O Λ z' - Aff.cX O Λ z‖) := by ring
      _ = _ := by rw [hd]
  · beta_reduce
    rw [← smul_sub, norm_smul, Real.norm_of_nonneg hU]
    calc _ ≤ (R.β h.s₁ ^ 2 * Λ) * (C * ‖Aff.cX O Λ z' - Aff.cX O Λ z‖) := by gcongr; exact h2 _ _
      _ = C * R.β h.s₁ ^ 2 * (Λ * ‖Aff.cX O Λ z' - Aff.cX O Λ z‖) := by ring
      _ = C * R.β h.s₁ ^ 2 * ‖z' - z‖ := by rw [hd]
      _ ≤ (C * C) * R.β h.s₁ ^ 2 * ‖z' - z‖ := by
        gcongr
        exact le_mul_of_one_le_left (by linarith) hC
      _ = _ := by ring

end

end Dyadic.Dart

end Confinement
