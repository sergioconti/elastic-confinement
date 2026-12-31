/-
Copyright (c) 2026 Sergio Conti, Francesco Maggi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sergio Conti, Francesco Maggi
-/
import Confinement.Junction.Numbers

/-!
# Lemma 6.4 for the triangles of the mesh

[CM], Section 6.4. Consider a triangle, and the frame of its junction: the origin is the center
`h₀.z + P h₀`, the units are those of `JUnits`, and the gauge is the one of the pair of the first
site. Let `e` be an edge of the triangle, with a strip which has the form `Edge.At` close to the
junction. The theorem `junction_frame` shows that in the junction frame the strip is given by the
functions `Jn.G`, `Jn.V`, with a parameter `ϑ` of size `C (δ + a₀)`, up to the size of the parameter
of the strip.
-/

open Set Metric
open scoped RealInnerProductSpace

namespace Confinement

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)

open GFrame (J inner_two)

namespace Dyadic.Dart

variable {δ Cδ a₀ κ K B : ℝ} {F : ℝ² → ℝ} {V : ℝ² → ℝ²} {R : Region} {N : ℕ} {x : Key × ℕ → ℝ}
  {Y : Coord R.β R.A a₀} {G : ℝ² → ℝ} {Z : ℝ² → ℝ²} {g : Fc R.β R.A a₀ → ℝ²}
  {A : Fc R.β R.A a₀ → ℝ² →L[ℝ] ℝ²}

/-- The dart `h` belongs to the triangle of `h₀`. -/
def Tri (h₀ h : Dart N x Y) : Prop := h = h₀ ∨ h = h₀.nxt ∨ h = h₀.nxt.nxt

lemma Tri.nxt {h₀ h : Dart N x Y} (H : Tri h₀ h) : Tri h₀ h.nxt := by
  rcases H with rfl | rfl | rfl
  · exact .inr (.inl rfl)
  · exact .inr (.inr rfl)
  · exact .inl rfl

/-- The gauge of the edge: the pair of the first site for the mean slope. -/
noncomputable def gam (M : MeshOK κ K N x Y) (F : ℝ² → ℝ) (V : ℝ² → ℝ²)
    (g : Fc R.β R.A a₀ → ℝ²) (A : Fc R.β R.A a₀ → ℝ² →L[ℝ] ℝ²)
    (r : ℝ) (m s : Dart N x Y → ℝ) (e : Dart N x Y) : Aff := (e.ja K F V s).aff r (e.cut m)
    (e.val F g (e.cut m)) (e.valZ V A (e.cut m)) (slp M g e) (rtm M g A e)

/-- The pair of the first site of the dart `h` on the triangle of `h₀`, at the center of the
junction. -/
noncomputable def pr (K : ℝ) (F : ℝ² → ℝ) (V : ℝ² → ℝ²) (g : Fc R.β R.A a₀ → ℝ²)
    (A : Fc R.β R.A a₀ → ℝ² →L[ℝ] ℝ²) (r : ℝ) (P : Dart N x Y → ℝ²) (s : Dart N x Y → ℝ)
    (h₀ h : Dart N x Y) : Aff := (h.ja K F V s).aff r (h₀.z + P h₀) (h₀.val F g (h₀.z + P h₀))
    (h₀.valZ V A (h₀.z + P h₀)) (g h₀.q) (h₀.rot g A)

section

variable (hG : Good δ Cδ a₀ F V R) (M : MeshOK κ K N x Y) (S : ScalarOK B a₀ F R Y G g) {r C : ℝ}
  {P : Dart N x Y → ℝ²} {m s : Dart N x Y → ℝ} (Ju : Junctions M F V G g r (C * (δ + a₀)) P m s)

include hG S M Ju

/-- The units of the slopes of two sites of a triangle are comparable. -/
lemma ratio (hC : 0 < C) (hs : c₁ κ K B C * (δ + a₀) ≤ 1 / 4) {h₀ h : Dart N x Y} (H : Tri h₀ h) :
    |R.β h.s₁ / R.β h₀.s₁ - 1| ≤ 2 * (c₁ κ K B C * (δ + a₀)) := by
  have key : ∀ y ε : ℝ, 0 < y → |y ^ 2 - 1| ≤ ε → |y - 1| ≤ ε := fun y ε hy h ↦ by
    rw [show y ^ 2 - 1 = (y - 1) * (y + 1) by ring, abs_mul, abs_of_pos (by linarith : 0 < y + 1)]
      at h
    exact (le_mul_of_one_le_right (abs_nonneg _) (by linarith)).trans h
  have h0 : 0 ≤ c₁ κ K B C * (δ + a₀) := (abs_nonneg _).trans (close hG M S Ju hC hs h₀).2.1
  have d1 := (close hG M S Ju hC hs h₀).1
  rcases H with rfl | rfl | rfl
  · rw [div_self d1.ne', sub_self, abs_zero]
    positivity
  · have := (close hG M S Ju hC hs h₀.nxt).1
    exact (key _ _ (div_pos this d1) (close hG M S Ju hC hs h₀).2.1).trans (by linarith)
  · obtain ⟨f1, f2, -⟩ := close hG M S Ju hC hs h₀.nxt.nxt
    have f3 : |R.β h₀.s₁ / R.β h₀.nxt.nxt.s₁ - 1| ≤ c₁ κ K B C * (δ + a₀) :=
      key _ _ (by positivity) f2
    obtain ⟨y, hy⟩ : ∃ y, y = R.β h₀.s₁ / R.β h₀.nxt.nxt.s₁ := ⟨_, rfl⟩
    have y1 : R.β h₀.nxt.nxt.s₁ / R.β h₀.s₁ = y⁻¹ := by rw [hy, inv_div]
    rw [← hy] at f3
    have y0 : 1 / 2 ≤ y := by linarith [(abs_le.1 f3).1]
    have y2 : 0 < y := by linarith
    rw [y1, show y⁻¹ - 1 = -((y - 1) * y⁻¹) by field_simp; ring, abs_neg, abs_mul,
      abs_of_pos (inv_pos.2 y2)]
    have : y⁻¹ ≤ 2 := by rw [inv_le_comm₀ y2 (by norm_num)]; linarith
    calc _ ≤ c₁ κ K B C * (δ + a₀) * 2 := by gcongr
      _ = _ := by ring

omit hG Ju in
/-- **The change from the gauge of the edge to the one of the junction.** -/
theorem gauge_eq (hZ : ∀ q, ∀ z ∈ tri (Y.S q), Z z = V (Y.S q 0) + A q (z - Y.S q 0))
    (hA : ∀ q d, ⟪A q d, d⟫ = ⟪g q, d⟫ ^ 2) {h₀ e h h' : Dart N x Y} {ν : ℝ}
    (H : Side M e h ν) (T : Tri h₀ h) (hD : R.β e.s₁ ≠ 0) (hj : h'.ja K F V s = e.ja K F V s) :
    ((gam M F V g A r m s e).comp (.tilt (ν * dd M g r e * R.β e.s₁) (J e.dir))).at
    (h₀.z + P h₀ - e.cut m) = (pr K F V g A r P s h₀ h₀).comp (SiteJet.rel r (h₀.ja K F V s)
    (h'.ja K F V s) (h₀.z + P h₀) (h₀.val F g (h₀.z + P h₀)) (g h₀.q)) := by
  obtain ⟨c1, c2, c3, c4⟩ := crease M S hZ hA H
  have q1 : h.q = h₀.q := by rcases T with rfl | rfl | rfl <;> rfl
  have e1 : ∀ O, h.val F g O = h₀.val F g O := fun O ↦ by rw [val, val, q1]
  have e2 : ∀ O, h.valZ V A O = h₀.valZ V A O := fun O ↦ by rw [valZ, valZ, q1]
  have e3 : h.rot g A = h₀.rot g A := by rw [rot, rot, q1]
  have e4 : ν * dd M g r e * R.β e.s₁ = r * (ν * jmp M g e) := by
    rw [dd]
    field_simp
  have k1 : e.val F g (e.cut m) = h₀.val F g (e.cut m) := by rw [← e1]; exact (c3 (m e)).symm
  have k2 : e.valZ V A (e.cut m) = h₀.valZ V A (e.cut m) := by rw [← e2]; exact (c4 (m e)).symm
  rw [pr, ← SiteJet.aff_comp, e4, gam, ← SiteJet.aff_side, ← c1, ← c2, SiteJet.aff_at,
    add_sub_cancel, hj, k1, k2, q1, e3, ← val_add, ← valZ_add hA, add_sub_cancel]

end

lemma const_pos (hκ : 0 < κ) (hK : 1 ≤ K) (hB : 1 ≤ B) {C : ℝ} (hC : 0 < C) :
    0 < cQ κ K ∧ 0 < c₁ κ K B C ∧ 0 < c₂ κ K B C ∧ 0 < c₄ κ K B ∧ 0 < c₅ κ K B C := by
  have b1 := (cE_ge hK hB).1
  have b2 := cT_ge hK
  have b3 : 0 < cE K B := by linarith
  have hQ : 0 < cQ κ K := by rw [cQ]; positivity
  have k1 : 0 < c₁ κ K B C := by rw [c₁]; positivity
  have k4 : 0 < c₄ κ K B := by rw [c₄]; positivity
  exact ⟨hQ, k1, by rw [c₂]; positivity, k4, by rw [c₅]; positivity⟩

/-- **[CM], Lemma 6.4, for the triangles of the mesh.** The constants depend on the mesh and on the
number of teeth. The two alternatives in `Side` are the two sides of the edge `e`. -/
theorem junction_frame (κ K B C : ℝ) (n : ℕ) (hκ : 0 < κ) (hK : 1 ≤ K) (hB : 1 ≤ B)
  (hC : 0 < C) : ∃ C' η : ℝ, 0 < C' ∧ 0 < η ∧ ∀ (δ Cδ a₀ K₀ r Λ H U : ℝ) (F : ℝ² → ℝ) (V : ℝ² → ℝ²)
  (R : Region) (N : ℕ) (x : Key × ℕ → ℝ) (Y : Coord R.β R.A a₀) (G : ℝ² → ℝ) (Z : ℝ² → ℝ²)
  (g : Fc R.β R.A a₀ → ℝ²) (A : Fc R.β R.A a₀ → ℝ² →L[ℝ] ℝ²) (M : MeshOK κ K N x Y)
  (P : Dart N x Y → ℝ²) (m s : Dart N x Y → ℝ), Good δ Cδ a₀ F V R → ScalarOK B a₀ F R Y G g → (∀ q,
  ∀ z ∈ tri (Y.S q), Z z = V (Y.S q 0) + A q (z - Y.S q 0)) → (∀ q d, ⟪A q d, d⟫ = ⟪g q, d⟫ ^ 2) →
  0 ≤ r → r < 1 → Junctions M F V G g r (C * (δ + a₀)) P m s → δ + a₀ ≤ η → ∀ h₀ e h : Dart N x Y,
  ∀ ν : ℝ, Side M e h ν → Tri h₀ h → JUnits K₀ (1 - r ^ 2) (R.β h₀.s₁) (K * h₀.len) Λ H U →
      let E := nums M F V g r m s e
      let y := ctr P m e h 1
      0 < E.b 0 ∧ |y| ≤ C' ∧ ∀ θ : Pc.Th, ∃ ϑ : Jn.P,
      ϑ.1 = θ ∧ ‖ϑ‖ ≤ max (C' * (δ + a₀)) ‖θ‖ ∧ (∀ X : ℝ², Edge.loc (Unit.w K₀ n (E.b 0))
      y (mm M F V g r m s e ν) (‖e.vec‖⁻¹ • fr e.dir (h₀.z + P h₀ + Λ • X - e.cut m)) =
      Jn.loc (‖e.vec‖ / ((2 * n + 1) * (K * h₀.len))) e.dir ϑ X) ∧
      ∀ (N' : Set ℝ²) (G' : Pc.Th × ℝ² → ℝ) (W : Pc.Th × ℝ² → ℝ²) (g' : ℝ² → ℝ) (v' : ℝ² → ℝ²)
      (σ : ℝ) (X : ℝ²), Edge.At ν (dd M g r e) σ (Unit.w K₀ n (E.b 0)) (Unit.l K₀ (E.b 0)) y
      (mm M F V g r m s e ν) θ N' G' W (‖e.vec‖⁻¹ • fr e.dir (h₀.z + P h₀ + Λ • X - e.cut m))
      (g' (‖e.vec‖⁻¹ • fr e.dir (h₀.z + P h₀ + Λ • X - e.cut m)))
      (v' (‖e.vec‖⁻¹ • fr e.dir (h₀.z + P h₀ + Λ • X - e.cut m))) →
          let a := ‖e.vec‖ / ((2 * n + 1) * (K * h₀.len))
          let q := (6 * (K * h₀.len))⁻¹ • (e.s₁ - h₀.s₁)
          Jn.loc a e.dir ϑ X ∈ N' ∧ phG (gam M F V g A r m s e) e.dir (e.cut m) ‖e.vec‖ (R.β e.s₁)
          g' (h₀.z + P h₀ + Λ • X) = (pr K F V g A r P s h₀ h₀).G (H * Jn.G a σ e.dir q G' ϑ X)
          (Λ • X) ∧ phV (gam M F V g A r m s e) e.dir (e.cut m) ‖e.vec‖ (R.β e.s₁) g' v'
          (h₀.z + P h₀ + Λ • X) = (pr K F V g A r P s h₀ h₀).V (H * Jn.G a σ e.dir q G' ϑ X)
          (U • Jn.V a σ e.dir q G' W ϑ X) (Λ • X) := by
  obtain ⟨hQ, k1, k2, k4, k5⟩ := const_pos hκ hK hB hC
  obtain ⟨Y₀, hY₀⟩ : ∃ Y₀, Y₀ = 2 * cQ κ K + 1 := ⟨_, rfl⟩
  have hY0 : 0 < Y₀ := by rw [hY₀]; positivity
  obtain ⟨T₁, hT₁⟩ : ∃ T₁, T₁ = 8 * c₃ K B ^ 2 * c₂ κ K B C := ⟨_, rfl⟩
  obtain ⟨T₂, hT₂⟩ : ∃ T₂, T₂ = c₅ κ K B C + 2 * c₁ κ K B C := ⟨_, rfl⟩
  obtain ⟨T₃, hT₃⟩ : ∃ T₃, T₃ = 8 * c₄ κ K B * Y₀ * (2 * n + 1) * c₁ κ K B C := ⟨_, rfl⟩
  have t1 : 0 ≤ T₁ := by rw [hT₁]; positivity
  have t2 : 0 < T₂ := by rw [hT₂]; positivity
  have t3 : 0 < T₃ := by rw [hT₃]; positivity
  refine ⟨T₁ + 3 * T₂ + T₃ + Y₀, 1 / (4 * (T₂ + c₂ κ K B C)), by positivity, by positivity, fun δ Cδ
    a₀ K₀ r Λ H U F V R N x Y G Z g A M P m s hG S hZ hA hr0 hr1 Ju hη h₀ e h ν hS hT hJ ↦ ?_⟩
  intro E y
  obtain ⟨p0, -⟩ := sum_pos hG S M
  obtain ⟨ε, hε⟩ : ∃ ε, ε = δ + a₀ := ⟨_, rfl⟩
  have ε0 : 0 < ε := hε ▸ p0
  rw [← hε, le_div_iff₀ (by positivity)] at hη
  have q2 : 0 < T₂ * ε := by positivity
  have q3 : 0 < c₂ κ K B C * ε := by positivity
  have q4 : 0 < c₁ κ K B C * ε := by positivity
  have q5 : 0 < c₅ κ K B C * ε := by positivity
  have eT : T₂ * ε = c₅ κ K B C * ε + 2 * (c₁ κ K B C * ε) := by rw [hT₂]; ring
  have s5 : c₅ κ K B C * (δ + a₀) ≤ 1 / 4 := by rw [← hε]; linarith
  have s2 : c₂ κ K B C * (δ + a₀) ≤ 1 / 4 := by rw [← hε]; linarith
  have s1 : c₁ κ K B C * (δ + a₀) ≤ 1 / 4 := by rw [← hε]; linarith
  have hτ : 0 < 1 - r ^ 2 := by nlinarith
  obtain ⟨n1, -, -, -, -, -, n7, -⟩ := nums_small hG M S Ju hC hr0 hr1 s5 e
  obtain ⟨c1, -, c3, -⟩ := crease M S hZ hA hS
  obtain ⟨y1, y2⟩ := center_eq hG M S Ju hC hr0 hr1 s5 hS c1 (c3 (m e))
  obtain ⟨v0, v1, v2⟩ := e.dir_spec M
  have d1 := (close hG M S Ju hC s1 e).1
  obtain ⟨u, hu⟩ : ∃ u, u = E.b 0 := ⟨_, rfl⟩
  change |E.b 0 - (1 - r ^ 2)| ≤ _ at n1
  change _ < E.b 0 at n7
  rw [← hu] at n1 n7 ⊢
  rw [← hε] at n1 y2
  have u0 : 0 < u := by linarith
  obtain ⟨pΛ, pH, pU, pp⟩ := hJ.pos
  have hK₀ : 0 < K₀ := by linarith [hJ.one_le]
  -- the shift
  obtain ⟨w, hw⟩ : ∃ w, w = Unit.w K₀ n u := ⟨_, rfl⟩
  obtain ⟨-, w0, -⟩ := Unit.spec hK₀ u0 n
  rw [← hw] at w0 ⊢
  have hτw : 1 - r ^ 2 ≤ (2 * n + 1) * w := by
    rw [hw]
    exact Unit.τ_le_w hK₀ u0 n hJ.τ_le
      (n1.trans (mul_le_mul_of_nonneg_right (by linarith) hτ.le))
  obtain ⟨sh, hsh⟩ :
      ∃ sh, sh = (ctr P m e h 0 + mm M F V g r m s e ν * ctr P m e h 1) / w := ⟨_, rfl⟩
  have sh1 : |sh| ≤ T₃ * ε := by
    rw [hsh, abs_div, abs_of_pos w0, div_le_iff₀ w0]
    refine y2.trans ?_
    rw [← hY₀, hT₃]
    have h1 : (c₁ κ K B C * ε) ^ 2 ≤ c₁ κ K B C * ε := by
      rw [← hε] at s1
      rw [pow_two]
      exact mul_le_of_le_one_left q4.le (by linarith)
    calc _ ≤ 8 * c₄ κ K B * Y₀ * (c₁ κ K B C * ε) * ((2 * n + 1) * w) := by gcongr
      _ = _ := by ring
  -- the first site of the edge
  obtain ⟨h', g1, g2, g3⟩ :
      ∃ h' : Dart N x Y, Tri h₀ h' ∧ h'.ja K F V s = e.ja K F V s ∧ h'.s₁ = e.s₁ := by
    rcases hS with ⟨-, rfl⟩ | ⟨-, rfl⟩
    · exact ⟨_, hT, rfl, rfl⟩
    · exact ⟨_, hT.nxt, (op_sites M Ju e).2.1, (e.op_spec M).2.1⟩
  obtain ⟨β, hβ⟩ : ∃ β, β = SiteJet.rel r (h₀.ja K F V s) (h'.ja K F V s) (h₀.z + P h₀)
      (h₀.val F g (h₀.z + P h₀)) (g h₀.q) := ⟨_, rfl⟩
  obtain ⟨f1, f2, f3, f4⟩ :=
    site_bound hG M S Ju hC hr0 hr1.le s2 h₀ h' g1 hβ (η := T₁ * ε) (by rw [hT₁, ← hε]; ring)
  obtain ⟨z1, z2, z3, z4⟩ := hJ.site (by positivity) f1 f2 f3 f4
  have rt := ratio hG M S Ju hC s1 g1
  rw [g3] at rt z4
  rw [← hε] at rt
  have hO : h.z + P h = h₀.z + P h₀ := by
    rcases hT with rfl | rfl | rfl
    · rfl
    · rw [Ju.tri]; rfl
    · rw [Ju.tri, Ju.tri]; rfl
  have hY : |y| ≤ T₁ + 3 * T₂ + T₃ + Y₀ := by
    refine y1.trans ?_
    rw [← hY₀]
    linarith
  refine ⟨u0, hY, fun θ ↦ ?_⟩
  obtain ⟨μ, hμ⟩ : ∃ μ, μ = max ((T₁ + 3 * T₂ + T₃ + Y₀) * ε) ‖θ‖ := ⟨_, rfl⟩
  have m1 : (T₁ + 3 * T₂ + T₃ + Y₀) * ε ≤ μ := hμ ▸ le_max_left _ _
  have m2 : ‖θ‖ ≤ μ := hμ ▸ le_max_right _ _
  have r1 : 0 ≤ T₁ * ε := by positivity
  have r3 : 0 < T₃ * ε := by positivity
  have r4 : 0 < Y₀ * ε := by positivity
  have m3 : T₁ * ε + 3 * (T₂ * ε) + T₃ * ε + Y₀ * ε ≤ μ := le_trans (le_of_eq (by ring)) m1
  have m4 : T₁ * ε ≤ μ := by linarith
  obtain ⟨ϑ, j1, j2, j3, j4, j5, j6⟩ := hJ.param n u0 v0 (ζ := T₂ * ε) (η := μ) (s := sh)
      q2.le (by linarith) (sh1.trans (by linarith)) (n1.trans (by gcongr; linarith))
      (rt.trans (by linarith)) (β := β) ⟨z1.trans m4, z2.trans m4, z3.trans m4, z4.trans m4⟩ θ m2
  have hO' :
      fr e.dir (h₀.z + P h₀ - e.cut m) = ‖e.vec‖ • !₂[-(mm M F V g r m s e ν * y) + w * sh, y] := by
    have h1 : fr e.dir (h₀.z + P h₀ - e.cut m) = ‖e.vec‖ • ctr P m e h := by
      rw [ctr, smul_inv_smul₀ v0.ne', hO]
    rw [h1]
    congr 1
    have h2 : w * sh = ctr P m e h 0 + mm M F V g r m s e ν * ctr P m e h 1 := by
      rw [hsh]
      field_simp
    rw [h2]
    ext i
    revert i
    refine Fin.forall_fin_two.2 ⟨?_, ?_⟩ <;> simp [y]
  refine ⟨ϑ, j1, ?_, fun X ↦ ?_, fun N' G' W g' v' σ X hX ↦ ?_⟩
  · rw [← hε, ← hμ]
    exact j6.trans (max_le le_rfl (by linarith))
  · exact frame_loc v0 w0 hO' (by rw [j2, hw]) j5 X
  · have hγ := gauge_eq M S hZ hA hS hT d1.ne' (r := r) (s := s) (P := P) (m := m) g2
    rw [← hβ] at hγ
    exact frame_eq hS.sq v0 w0 pΛ pH pU pp hO' hγ j1 (by rw [j2, hw]) (by rw [j3, hw]) j4 j5
      (div_pos v0 (mul_pos (by positivity) hJ.ℓ_pos)) hX

end Dyadic.Dart

end Confinement
