/-
Copyright (c) 2026 Sergio Conti, Francesco Maggi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sergio Conti, Francesco Maggi
-/
import Confinement.Junction.Family
import Confinement.Junction.Chord

/-!
# The assumptions of the filling lemma for small perturbations

[CM], Lemma 7.1: three strips, close to those of a reference triangle. For all parameters `z` close
to `z₀` the pieces are exact with uniform bounds, they agree at the knots, and the strict chord
condition holds.
-/

open Set Metric Filter Topology
open scoped RealInnerProductSpace ContDiff

namespace Confinement

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)

namespace Jt

/-- The index of the last piece. -/
def nM (n : Fin 3 → ℕ) (i : Fin 3) : ℕ := 2 * (2 * n i + 1)

lemma nM_cast (n : Fin 3 → ℕ) (i : Fin 3) : (nM n i : ℝ) = 2 * (2 * n i + 1) := by simp [nM]

variable {Z : Type} [NormedAddCommGroup Z] [NormedSpace ℝ Z] {z₀ : Z}

/-- Three strips, one for each side of a reference triangle. The numbers of teeth `2 n i + 1` are
arbitrary. -/
structure Setup (g : ℝ) (n : Fin 3 → ℕ) (a : Fin 3 → ℝ)
    (A P τ : Fin 3 → ℝ²) (r : ℝ) (z₀ : Z) (G : Fin 3 → ℕ → Z × ℝ² → ℝ)
    (W : Fin 3 → ℕ → Z × ℝ² → ℝ²) (l : Fin 3 → ℕ → Z → ℝ² × ℝ) : Prop where
  ref : Refer g n a A P τ
  a_ge : ∀ i, 1 / 2 ≤ a i
  a_le : ∀ i, a i ≤ 2
  mid : ∀ i, ⟪τ i, P i⟫ = -((2 * n i + 1) * a i)
  rad : ∀ i, ‖P i‖ + 2 * (2 * n i + 1) * a i + 5 ≤ r
  fam : ∀ i, Fam (n i) (a i) (τ i) (A i) r z₀ (G i) (W i) (l i)

variable {g : ℝ} {n : Fin 3 → ℕ} {a : Fin 3 → ℝ}
  {A P τ : Fin 3 → ℝ²} {r : ℝ} {G : Fin 3 → ℕ → Z × ℝ² → ℝ}
  {W : Fin 3 → ℕ → Z × ℝ² → ℝ²} {l : Fin 3 → ℕ → Z → ℝ² × ℝ} (S : Setup g n a A P τ r z₀ G W l)

include S

lemma Setup.lines : LinesOK g (nM n) a P τ l z₀ := by
  refine ⟨?_, fun i ↦ by rw [nM]; omega, S.a_ge, fun i ↦ ?_, fun i ↦ (S.fam i).cont,
    fun i k hk ↦ ?_⟩
  · have := S.ref.tri
    simpa only [nM_cast] using this
  · rw [S.mid, nM_cast]
    ring
  · rw [(S.fam i).val k hk, nM_cast]
    congr 2
    change _ = kn (2 * (2 * n i + 1)) k - _
    ring

/-- A point of the reference side. -/
lemma Setup.point_mem (i : Fin 3) {s : ℝ} (h0 : 0 ≤ s)
    (h1 : s ≤ 2 * (2 * n i + 1) * a i) : ‖P i + s • τ i‖ ≤ r - 5 := by
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul, S.ref.tri.nt, mul_one, Real.norm_of_nonneg h0]
  linarith [S.rad i]

/-- The values of the reference strip on the side. -/
lemma Setup.values (i : Fin 3) {k : ℕ} (hk : k ≤ nM n i) {s : ℝ} (h0 : a i * kn (nM n i) k ≤ s)
    (h1 : s ≤ a i * kn (nM n i) (k + 1)) : 0 ≤ s ∧ s ≤ 2 * (2 * n i + 1) * a i ∧
    G i k (z₀, P i + s • τ i) = bG n a i s ∧ W i k (z₀, P i + s • τ i) = bW n a A τ i s := by
  have p := S.ref.a_pos i
  obtain ⟨k1, k2, -, k4, k5⟩ := kn_spec (by rw [nM]; omega) hk
  rw [nM_cast] at k5
  have s0 : 0 ≤ s := (mul_nonneg p.le k4).trans h0
  have s1 : s ≤ 2 * (2 * n i + 1) * a i := by
    refine h1.trans ?_
    rw [mul_comm]
    gcongr
  refine ⟨s0, s1, ?_⟩
  obtain ⟨U, -, mU, -, -, -, hR⟩ := (S.fam i).piece k hk
  obtain ⟨e1, e2⟩ :=
    hR _ (mU _ (mem_closedBall_zero_iff.2 ((S.point_mem i s0 s1).trans (by linarith))))
  have x1 : ⟪τ i, P i + s • τ i⟫ / a i + (2 * n i + 1) = s / a i := by
    rw [inner_add_right, S.mid, real_inner_smul_right, real_inner_self_eq_norm_sq, S.ref.tri.nt]
    field_simp
    ring
  rw [x1] at e1 e2
  have x2 : |s / a i - k| ≤ 1 / 2 := by
    have y1 : kn (nM n i) k ≤ s / a i := by rw [le_div_iff₀ p]; linarith
    have y2 : s / a i ≤ kn (nM n i) (k + 1) := by rw [div_le_iff₀ p]; linarith
    rw [abs_le] at k1 k2 ⊢
    constructor <;> linarith [k1.1, k2.2]
  have x3 : s / a i ≤ 2 * (2 * n i + 1) := by rwa [div_le_iff₀ p]
  have x4 : 0 ≤ s / a i := by positivity
  rw [e1, e2, bG, bW, (Jp.piece (n i) hk x2 x4 x3).2, Jp.R_piece (n i) hk x2 x4 x3,
    Jp.R_center (n i) hk]
  exact ⟨rfl, rfl⟩

lemma Setup.cont_piece (i : Fin 3) {k : ℕ} (hk : k ≤ nM n i) {X : ℝ²}
    (hX : ‖X‖ ≤ r) : ContinuousAt (G i k) (z₀, X) ∧ ContinuousAt (W i k) (z₀, X) := by
  obtain ⟨U, oU, mU, sG, sW, -⟩ := (S.fam i).piece k hk
  have h := oU.mem_nhds (mU X (mem_closedBall_zero_iff.2 hX))
  exact ⟨sG.continuousOn.continuousAt h, sW.continuousOn.continuousAt h⟩

/-- The point of the side `i` between the knots `k` and `k + 1`. -/
lemma Setup.param (i : Fin 3) {k : ℕ} (hk : k ≤ nM n i) (x : ℝ) (y : ℝ) :
    ContinuousAt (fun p : Z × ℝ × ℝ ↦ cQ (nM n) l p.1 i +
    ((1 - p.2.1) * cσ (nM n) l p.1 i k + p.2.1 * cσ (nM n) l p.1 i (k + 1)) • ct (nM n) l p.1 i)
    (z₀, x, y) ∧ ContinuousAt (fun p : Z × ℝ × ℝ ↦ cQ (nM n) l p.1 i + ((1 - p.2.2) *
    cσ (nM n) l p.1 i k + p.2.2 * cσ (nM n) l p.1 i (k + 1)) • ct (nM n) l p.1 i) (z₀, x, y) := by
  have L := S.lines
  have fz : ∀ {E : Type} [TopologicalSpace E] {f : Z → E},
      ContinuousAt f z₀ → ContinuousAt (fun p : Z × ℝ × ℝ ↦ f p.1) (z₀, x, y) := fun h ↦
      ContinuousAt.comp (g := _) (f := Prod.fst) (x := ((z₀, x, y) : Z × ℝ × ℝ)) h continuousAt_fst
  have c1 := fz (cQ_at L i).1
  have c2 := fz (ct_at L i).1
  have c3 := fz (cσ_at L i (k := k) (by omega)).1
  have c4 := fz (cσ_at L i (k := k + 1) (by omega)).1
  have d1 : ContinuousAt (fun p : Z × ℝ × ℝ ↦ p.2.1) (z₀, x, y) := by fun_prop
  have d2 : ContinuousAt (fun p : Z × ℝ × ℝ ↦ p.2.2) (z₀, x, y) := by fun_prop
  exact ⟨c1.add ((((continuousAt_const.sub d1).mul c3).add (d1.mul c4)).smul c2),
    c1.add ((((continuousAt_const.sub d2).mul c3).add (d2.mul c4)).smul c2)⟩

/-- **(H4) is stable.** -/
theorem Setup.chord {r₁ m₀ : ℝ} (hm : ∀ i j : Fin 3, ∀ s s', 0 ≤ s → s ≤ 2 * (2 * n i + 1) * a i →
  0 ≤ s' → s' ≤ 2 * (2 * n j + 1) * a j → r₁ ≤ ‖(P i + s • τ i) - (P j + s' • τ j)‖ →
  m₀ < gm n a A P τ i j s s') (i j : Ix (nM n)) : ∀ᶠ z in 𝓝 z₀, ∀ s s', cσ (nM n) l z i.1 i.2 ≤ s →
  s ≤ cσ (nM n) l z i.1 (i.2 + 1) → cσ (nM n) l z j.1 j.2 ≤ s' → s' ≤ cσ (nM n) l z j.1 (j.2 + 1) →
      let X := cQ (nM n) l z i.1 + s • ct (nM n) l z i.1
      let Y := cQ (nM n) l z j.1 + s' • ct (nM n) l z j.1
      r₁ ≤ ‖X - Y‖ → m₀ ≤
      ⟪W i.1 i.2 (z, X) - W j.1 j.2 (z, Y), X - Y⟫ - (G i.1 i.2 (z, X) - G j.1 j.2 (z, Y)) ^ 2 := by
  have L := S.lines
  obtain ⟨X, hX⟩ : ∃ X : Z × ℝ × ℝ → ℝ²,
      X = fun p ↦ cQ (nM n) l p.1 i.1 + ((1 - p.2.1) * cσ (nM n) l p.1 i.1 i.2 +
      p.2.1 * cσ (nM n) l p.1 i.1 (i.2 + 1)) • ct (nM n) l p.1 i.1 := ⟨_, rfl⟩
  obtain ⟨Y, hY⟩ : ∃ Y : Z × ℝ × ℝ → ℝ²,
      Y = fun p ↦ cQ (nM n) l p.1 j.1 + ((1 - p.2.2) * cσ (nM n) l p.1 j.1 j.2 +
      p.2.2 * cσ (nM n) l p.1 j.1 (j.2 + 1)) • ct (nM n) l p.1 j.1 := ⟨_, rfl⟩
  have hi : (i.2 : ℕ) ≤ nM n i.1 := by omega
  have hj : (j.2 : ℕ) ≤ nM n j.1 := by omega
  -- the position in the reference
  have pos : ∀ (i : Ix (nM n)) (x : ℝ), x ∈ Icc (0 : ℝ) 1 → a i.1 * kn (nM n i.1) i.2 ≤
      (1 - x) * (a i.1 * kn (nM n i.1) i.2) + x * (a i.1 * kn (nM n i.1) (i.2 + 1)) ∧
      (1 - x) * (a i.1 * kn (nM n i.1) i.2) + x * (a i.1 * kn (nM n i.1) (i.2 + 1)) ≤
      a i.1 * kn (nM n i.1) (i.2 + 1) := fun i x hx ↦ by
    have h1 := (kn_spec (by rw [nM]; omega) (show (i.2 : ℕ) ≤ nM n i.1 by omega)).2.2.1
    have h2 : a i.1 * kn (nM n i.1) i.2 ≤ a i.1 * kn (nM n i.1) (i.2 + 1) :=
      mul_le_mul_of_nonneg_left (by linarith) (S.ref.a_pos _).le
    have h3 := mul_nonneg hx.1 (sub_nonneg.2 h2)
    have h4 := mul_nonneg (sub_nonneg.2 hx.2) (sub_nonneg.2 h2)
    constructor <;> linarith
  have key : ∀ᶠ z in 𝓝 z₀, ∀ q ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1, ‖X (z, q) - Y (z, q)‖ < r₁ ∨
      m₀ < ⟪W i.1 i.2 (z, X (z, q)) - W j.1 j.2 (z, Y (z, q)), X (z, q) - Y (z, q)⟫ -
      (G i.1 i.2 (z, X (z, q)) - G j.1 j.2 (z, Y (z, q))) ^ 2 := by
    refine (isCompact_Icc.prod isCompact_Icc).eventually_forall_of_forall_eventually fun q hq ↦ ?_
    obtain ⟨x, y⟩ := q
    have cX : ContinuousAt X (z₀, x, y) := by rw [hX]; exact (S.param i.1 hi x y).1
    have cY : ContinuousAt Y (z₀, x, y) := by rw [hY]; exact (S.param j.1 hj x y).2
    obtain ⟨s, hs⟩ : ∃ s, s =
        (1 - x) * (a i.1 * kn (nM n i.1) i.2) + x * (a i.1 * kn (nM n i.1) (i.2 + 1)) := ⟨_, rfl⟩
    obtain ⟨s', hs'⟩ : ∃ s, s =
        (1 - y) * (a j.1 * kn (nM n j.1) j.2) + y * (a j.1 * kn (nM n j.1) (j.2 + 1)) := ⟨_, rfl⟩
    have eX : X (z₀, x, y) = P i.1 + s • τ i.1 := by
      rw [hX]
      simp only
      rw [(cQ_at L _).2.1, (ct_at L _).2, (cσ_at L _ (by omega)).2.1, (cσ_at L _ (by omega)).2.1,
        hs]
    have eY : Y (z₀, x, y) = P j.1 + s' • τ j.1 := by
      rw [hY]
      simp only
      rw [(cQ_at L _).2.1, (ct_at L _).2, (cσ_at L _ (by omega)).2.1, (cσ_at L _ (by omega)).2.1,
        hs']
    have b := pos i x hq.1
    have b' := pos j y hq.2
    rw [← hs] at b
    rw [← hs'] at b'
    obtain ⟨v1, v2, v3, v4⟩ := S.values i.1 hi b.1 b.2
    obtain ⟨v1', v2', v3', v4'⟩ := S.values j.1 hj b'.1 b'.2
    have nX : ‖P i.1 + s • τ i.1‖ ≤ r := (S.point_mem i.1 v1 v2).trans (by linarith)
    have nY : ‖P j.1 + s' • τ j.1‖ ≤ r := (S.point_mem j.1 v1' v2').trans (by linarith)
    have c0 := cX.sub cY
    rcases lt_or_ge ‖X (z₀, x, y) - Y (z₀, x, y)‖ r₁ with h | h
    · exact (c0.norm.eventually (gt_mem_nhds h)).mono fun p hp ↦ .inl hp
    · have hval : m₀ < ⟪W i.1 i.2 (z₀, X (z₀, x, y)) - W j.1 j.2 (z₀, Y (z₀, x, y)), X (z₀, x, y) -
          Y (z₀, x, y)⟫ - (G i.1 i.2 (z₀, X (z₀, x, y)) - G j.1 j.2 (z₀, Y (z₀, x, y))) ^ 2 := by
        rw [eX, eY] at h ⊢
        rw [v3, v4, v3', v4']
        exact hm _ _ _ _ v1 v2 v1' v2' h
      have fst : ContinuousAt (fun p : Z × ℝ × ℝ ↦ p.1) (z₀, x, y) := continuousAt_fst
      have pX : ContinuousAt (fun p : Z × ℝ × ℝ ↦ (p.1, X p)) (z₀, x, y) := fst.prodMk cX
      have pY : ContinuousAt (fun p : Z × ℝ × ℝ ↦ (p.1, Y p)) (z₀, x, y) := fst.prodMk cY
      have g1 := ContinuousAt.comp (g := G i.1 i.2) (x := ((z₀, x, y) : Z × ℝ × ℝ))
          (by simp only [eX]; exact (S.cont_piece i.1 hi nX).1) pX
      have g2 := ContinuousAt.comp (g := G j.1 j.2) (x := ((z₀, x, y) : Z × ℝ × ℝ))
          (by simp only [eY]; exact (S.cont_piece j.1 hj nY).1) pY
      have w1 := ContinuousAt.comp (g := W i.1 i.2) (x := ((z₀, x, y) : Z × ℝ × ℝ))
          (by simp only [eX]; exact (S.cont_piece i.1 hi nX).2) pX
      have w2 := ContinuousAt.comp (g := W j.1 j.2) (x := ((z₀, x, y) : Z × ℝ × ℝ))
          (by simp only [eY]; exact (S.cont_piece j.1 hj nY).2) pY
      have c := ((w1.sub w2).inner (𝕜 := ℝ) c0).sub ((g1.sub g2).pow 2)
      exact (c.eventually (lt_mem_nhds hval)).mono fun p hp ↦ .inr hp
  filter_upwards [key, lines_tri L] with z hz ⟨_, hC, _⟩ s s' h1 h2 h3 h4
  intro X' Y' hr
  -- the parameter of a point between two knots
  have lam : ∀ {b c s : ℝ}, b < c → b ≤ s → s ≤ c → ∃ x ∈ Icc (0 : ℝ) 1, s = (1 - x) * b + x * c :=
    fun {b c s} hbc h1 h2 ↦ by
    have h0 : 0 < c - b := by linarith
    refine ⟨(s - b) / (c - b), ⟨div_nonneg (by linarith) h0.le, (div_le_one h0).2 (by linarith)⟩,
      ?_⟩
    field_simp
    ring
  obtain ⟨x, hx, ex⟩ := lam (by linarith [hC.gap i.1 i.2 hi]) h1 h2
  obtain ⟨y, hy, ey⟩ := lam (by linarith [hC.gap j.1 j.2 hj]) h3 h4
  have eX : X (z, x, y) = X' := by rw [hX]; simp only [X']; rw [ex]
  have eY : Y (z, x, y) = Y' := by rw [hY]; simp only [Y']; rw [ey]
  have h := hz (x, y) ⟨hx, hy⟩
  rw [eX, eY] at h
  rcases h with h | h
  · linarith
  · exact h.le

end Jt

end Confinement
