/-
Copyright (c) 2026 Sergio Conti, Francesco Maggi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sergio Conti, Francesco Maggi
-/
import Confinement.Strips.BoxLift
import Confinement.Strips.Profile

/-!
# The data of a tooth

[CM], Section 6.1. `Th` contains the parameters of a tooth: the slope `d` of the crease, the sign
`σ`, the scales `l = λ` and `ε`, the width and the profile. The boxes at the changes of sign have
the centers `t = ±1/2`, the ones at the ends `t = ±1`. In all of them the profile is quadratic
(`Profile.quad`), so that the formulas in `BoxFold.lean` can be used with the frames `Th.fr`. If `l`
and `ε / l³` are small, then the assumptions of the filling lemma are satisfied in all boxes
(`Th.exists_par`).
-/

open Set Filter Topology

namespace Confinement

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)

/-! ### The profile near the centers of the boxes -/

/-- A continuous function whose derivative vanishes in the interior of an interval is constant. -/
lemma const_Icc {F : ℝ → ℝ} {a b : ℝ} (hF : Continuous F)
    (h : ∀ t, a < t → t < b → HasDerivAt F 0 t) {x y : ℝ}
    (hx : x ∈ Icc a b) (hy : y ∈ Icc a b) : F x = F y := by
  wlog hxy : x < y generalizing x y
  · rcases (not_lt.1 hxy).lt_or_eq with h1 | h1
    · exact (this hy hx h1).symm
    · rw [h1]
  obtain ⟨c, -, hc⟩ := exists_hasDerivAt_eq_slope F (fun _ ↦ 0) hxy hF.continuousOn
    fun t ht ↦ h t (hx.1.trans_lt ht.1) (ht.2.trans_le hy.2)
  rw [eq_div_iff (by linarith), zero_mul] at hc
  linarith

/-- The profile is quadratic where `A'' = m` is constant. -/
lemma quad_of_const {A A₁ Ψ : ℝ → ℝ} (hA : ∀ t, HasDerivAt A (A₁ t) t)
    (hΨ : ∀ t, HasDerivAt Ψ (A₁ t ^ 2 - 1) t) (hA₁ : Continuous A₁) {a b m t₀ : ℝ}
    (hd : ∀ t, a < t → t < b → HasDerivAt A₁ m t) (h₀ : t₀ ∈ Icc a b) {t : ℝ} (ht : t ∈ Icc a b) :
    A₁ t = A₁ t₀ + m * (t - t₀) ∧ A t = A t₀ + A₁ t₀ * (t - t₀) + m * (t - t₀) ^ 2 / 2 ∧ Ψ t =
    Ψ t₀ + (A₁ t₀ ^ 2 - 1) * (t - t₀) + A₁ t₀ * m * (t - t₀) ^ 2 + m ^ 2 * (t - t₀) ^ 3 / 3 := by
  have hs : ∀ t, HasDerivAt (fun t ↦ t - t₀) 1 t := fun t ↦ (hasDerivAt_id' t).sub_const t₀
  have k1 : ∀ t ∈ Icc a b, A₁ t = A₁ t₀ + m * (t - t₀) := fun t ht ↦ by
    have := const_Icc (F := fun t ↦ A₁ t - m * (t - t₀)) (by fun_prop)
      (fun t h1 h2 ↦ ((hd t h1 h2).sub ((hs t).const_mul m)).congr_deriv (by ring)) ht h₀
    linear_combination this
  have cA : Continuous A := continuous_iff_continuousAt.2 fun t ↦ (hA t).continuousAt
  have cΨ : Continuous Ψ := continuous_iff_continuousAt.2 fun t ↦ (hΨ t).continuousAt
  refine ⟨k1 t ht, ?_, ?_⟩
  · have := const_Icc (F := fun t ↦ A t - (A₁ t₀ * (t - t₀) + m * (t - t₀) ^ 2 / 2)) (by fun_prop)
        (fun t h1 h2 ↦ ((hA t).sub
        (((hs t).const_mul (A₁ t₀)).add ((((hs t).pow 2).const_mul m).div_const 2))).congr_deriv (by
        rw [k1 t ⟨h1.le, h2.le⟩]
        norm_num
        ring)) ht h₀
    linear_combination this
  · have := const_Icc (F := fun t ↦ Ψ t - ((A₁ t₀ ^ 2 - 1) * (t - t₀) + A₁ t₀ * m * (t - t₀) ^ 2 +
        m ^ 2 * (t - t₀) ^ 3 / 3)) (by fun_prop) (fun t h1 h2 ↦ ((hΨ t).sub
        ((((hs t).const_mul (A₁ t₀ ^ 2 - 1)).add (((hs t).pow 2).const_mul (A₁ t₀ * m))).add
        ((((hs t).pow 3).const_mul (m ^ 2)).div_const 3))).congr_deriv (by
          rw [k1 t ⟨h1.le, h2.le⟩]
          norm_num
          ring)) ht h₀
    linear_combination this

/-- The profile near `1/2` and near `1`. -/
lemma Profile.quad {σ d h c K : ℝ} {A A₁ A₂ Ψ : ℝ → ℝ} (P : Profile σ d h c K A A₁ A₂ Ψ)
    (hd : 0 < d) (hh : 0 < h) (hh1 : h ≤ 1 / 64) (hσ : σ = 1 ∨ σ = -1) {s t₀ t : ℝ}
    (hs : s = 1 ∨ s = -1) (ht : (t₀ = 1 / 2 ∧ 0 ≤ s * (t - 1 / 2) ∧ s * (t - 1 / 2) ≤ h) ∨
    (t₀ = 1 ∧ s = 1 ∧ 1 - h ≤ t ∧ t ≤ 1)) : A₁ t = A₁ t₀ + s * σ / d * (t - t₀) ∧
    A t = A t₀ + A₁ t₀ * (t - t₀) + s * σ * (t - t₀) ^ 2 / (2 * d) ∧ Ψ t = Ψ t₀ +
    (A₁ t₀ ^ 2 - 1) * (t - t₀) + A₁ t₀ * s * σ * (t - t₀) ^ 2 / d + (t - t₀) ^ 3 / (3 * d ^ 2) := by
  have hd' : d ≠ 0 := hd.ne'
  have key : ∀ a b : ℝ, 0 ≤ a → (∀ t, a < t → t < b → |t| ∉ ({0, 1 / 2 - h, 1 / 2, 1 / 2 + h, 1 - h,
      1} : Set ℝ) ∧ d * A₂ t = s * σ) → t₀ ∈ Icc a b → t ∈ Icc a b → _ := fun a b ha h1 h2 h3 ↦ by
    have q := quad_of_const P.deriv P.derivΨ P.cont₁ (m := s * σ / d) (fun t k1 k2 ↦ by
      obtain ⟨j1, j2⟩ := h1 t k1 k2
      refine (P.deriv₁ t j1).congr_deriv ?_
      rw [eq_div_iff hd']
      linarith) h2 h3
    obtain ⟨q1, q2, q3⟩ := q
    refine (⟨q1, ?_, ?_⟩ : A₁ t = A₁ t₀ + s * σ / d * (t - t₀) ∧
      A t = A t₀ + A₁ t₀ * (t - t₀) + s * σ * (t - t₀) ^ 2 / (2 * d) ∧ Ψ t = Ψ t₀ +
      (A₁ t₀ ^ 2 - 1) * (t - t₀) + A₁ t₀ * s * σ * (t - t₀) ^ 2 / d + (t - t₀) ^ 3 / (3 * d ^ 2))
    · rw [q2]
      field_simp
    · rw [q3]
      field_simp
      rcases hs with rfl | rfl <;> rcases hσ with rfl | rfl <;> ring
  rcases ht with ⟨rfl, h1, h2⟩ | ⟨rfl, rfl, h1, h2⟩
  · rcases hs with rfl | rfl
    · refine key (1 / 2) (1 / 2 + h) (by norm_num) (fun t k1 k2 ↦
        ⟨?_, by rw [P.near₂ t k1 k2, one_mul]⟩) ⟨le_rfl, by linarith⟩ ⟨by linarith, by linarith⟩
      rw [abs_of_pos (by linarith)]
      simp only [mem_insert_iff, mem_singleton_iff, not_or]
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> intro h <;> linarith
    · refine key (1 / 2 - h) (1 / 2) (by linarith) (fun t k1 k2 ↦
        ⟨?_, by rw [P.near₁ t k1 k2]; ring⟩) ⟨by linarith, le_rfl⟩ ⟨by linarith, by linarith⟩
      rw [abs_of_pos (by linarith)]
      simp only [mem_insert_iff, mem_singleton_iff, not_or]
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> intro h <;> linarith
  · refine key (1 - h) 1 (by linarith) (fun t k1 k2 ↦ ⟨?_, by rw [P.near₃ t k1 k2, one_mul]⟩)
      ⟨by linarith, le_rfl⟩ ⟨h1, h2⟩
    rw [abs_of_pos (by linarith)]
    simp only [mem_insert_iff, mem_singleton_iff, not_or]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> intro h <;> linarith

/-! ### The data -/

/-- The constants, which are the same for all teeth. -/
structure Cst where
  h : ℝ
  c : ℝ
  K : ℝ
  D : ℝ
  Λ : ℝ
  hh : 0 < h
  hh1 : h ≤ 1 / 64
  hc : 0 < c
  hK : 1 ≤ K
  hD : 1 ≤ D
  hΛ : 1 ≤ Λ

/-- The data of a tooth. The width is `ε (1 + z + sl x)` on the left and `ε (1 + z - sr x)` on the
right. -/
structure Th (k : Cst) where
  d : ℝ
  σ : ℝ
  l : ℝ
  ε : ℝ
  sl : ℝ
  sr : ℝ
  z : ℝ
  A : ℝ → ℝ
  A₁ : ℝ → ℝ
  A₂ : ℝ → ℝ
  Ψ : ℝ → ℝ
  P : Profile σ d k.h k.c k.K A A₁ A₂ Ψ
  hd : 1 / k.D ≤ d
  hd1 : d ≤ k.D
  hσ : σ = 1 ∨ σ = -1
  hl : 0 < l
  hl1 : l ≤ 1
  hε : 0 < ε
  hsl : |sl| ≤ k.Λ
  hsr : |sr| ≤ k.Λ
  hz : |z| ≤ k.Λ * (ε * l)

/-- **The data exist** for all slopes `d`, scales `l`, `ε` and slopes of the width in the given
range, with the same constants. -/
theorem exists_th {D Λ : ℝ} (hD : 1 ≤ D)
    (hΛ : 1 ≤ Λ) : ∃ k : Cst, k.D = D ∧ k.Λ = Λ ∧ ∀ d σ l ε sl sr z : ℝ, 1 / D ≤ d → d ≤ D →
    (σ = 1 ∨ σ = -1) → 0 < l → l ≤ 1 → 0 < ε → |sl| ≤ Λ → |sr| ≤ Λ → |z| ≤ Λ * (ε * l) →
    ∃ T : Th k, T.d = d ∧ T.σ = σ ∧ T.l = l ∧ T.ε = ε ∧ T.sl = sl ∧ T.sr = sr ∧ T.z = z := by
  obtain ⟨h, c, K, hh, hh1, hc, hK, H⟩ := exists_profile (d₀ := 1 / D) (d₁ := D) (by positivity) (by
    rw [div_le_iff₀ (by linarith)]
    nlinarith)
  refine ⟨⟨h, c, K, D, Λ, hh, hh1, hc, hK, hD, hΛ⟩, rfl,
    rfl, fun d σ l ε sl sr z h1 h2 h3 h4 h5 h6 h7 h8 h9 ↦ ?_⟩
  obtain ⟨A, A₁, A₂, Ψ, P⟩ := H σ d h3 h1 h2
  exact ⟨⟨d, σ, l, ε, sl, sr, z, A, A₁, A₂, Ψ, P, h1, h2, h3, h4, h5, h6, h7, h8, h9⟩, rfl, rfl,
    rfl, rfl, rfl, rfl, rfl⟩

namespace Th

open Bx

variable {k : Cst} (T : Th k)

lemma d_pos : 0 < T.d := lt_of_lt_of_le (by have := k.hD; positivity) T.hd

/-- The half width of the tooth. -/
def w₀ : ℝ := T.ε * T.l

lemma w₀_pos : 0 < T.w₀ := mul_pos T.hε T.hl

/-- The boxes: the first entry is `true` for the box at an end, and `false` at a change of sign. The
second one is `true` in the upper half. -/
abbrev Ix := Bool × Bool

/-- The sign of `y` in the box. -/
def sg (i : Ix) : ℝ := bif i.2 then 1 else -1

/-- The center of the box. -/
noncomputable def tc (i : Ix) : ℝ := sg i * bif i.1 then 1 else 1 / 2

/-- The orientation. -/
def th (i : Ix) : ℝ := sg i * bif i.1 then -1 else 1

lemma sg_or (i : Ix) : sg i = 1 ∨ sg i = -1 := by rcases i with ⟨_, _ | _⟩ <;> simp [sg]

lemma th_or (i : Ix) : th i = 1 ∨ th i = -1 := by rcases i with ⟨_ | _, _ | _⟩ <;> simp [th, sg]

lemma tc_abs (i : Ix) : |tc i| ≤ 1 := by rcases i with ⟨_ | _, _ | _⟩ <;> norm_num [tc, sg, abs_le]

/-- The frame of a box. -/
noncomputable def fr (i : Ix) : Fr where
  d := T.d
  σ := T.σ
  θ := th i
  l := T.l
  ε := T.ε
  t₀ := tc i
  A₀ := T.A (tc i)
  A₁ := T.A₁ (tc i)
  Ψ₀ := T.Ψ (tc i)
  o₀ := 1 + T.z - (T.sl + T.sr) * T.w₀ / 2
  o₁ := (T.sl - T.sr) * T.w₀ / 2
  hσ := T.hσ
  hθ := th_or i
  hl := T.hl
  hε := T.hε

lemma tc_sq {i : Ix} (hi : i.1 = true) : tc i * tc i = 1 := by
  rcases i with ⟨_ | _, _ | _⟩ <;> simp_all [tc, sg]

/-- The derivative of the profile is odd. -/
lemma odd₁ (t : ℝ) : T.A₁ (-t) = -T.A₁ t := by
  have h1 : HasDerivAt (fun t ↦ T.A (-t)) (-T.A₁ (-t)) t :=
    (HasDerivAt.scomp t (T.P.deriv (-t)) (hasDerivAt_neg' t)).congr_deriv (by simp)
  have h2 : HasDerivAt T.A (-T.A₁ (-t)) t :=
    h1.congr_of_eventuallyEq (.of_forall fun t ↦ (T.P.even t).symm)
  linarith [h2.unique (T.P.deriv t)]

lemma A₁_one : T.A₁ 1 = 1 := by
  have a1 := (T.P.out 1 (by simp)).1
  -- the derivative from the right
  have h1 : HasDerivWithinAt T.A 1 (Ici 1) 1 := (hasDerivWithinAt_id 1 (Ici 1)).congr (fun t ht ↦ by
      rw [(T.P.out t (le_abs.2 (.inl ht))).1, abs_of_nonneg (by linarith [mem_Ici.1 ht])]; rfl)
      (by rw [a1, abs_one]; rfl)
  exact (uniqueDiffOn_Ici (1 : ℝ) 1 self_mem_Ici).eq_deriv _ (T.P.deriv 1).hasDerivWithinAt h1

/-- The values at the ends. -/
lemma end_val {i : Ix} (hi : i.1 = true) :
    T.A (tc i) = 1 ∧ T.Ψ (tc i) = 0 ∧ T.A₁ (tc i) = tc i := by
  have h1 : |tc i| = 1 := by rcases i with ⟨_ | _, _ | _⟩ <;> simp_all [tc, sg]
  obtain ⟨a1, a2⟩ := T.P.out (tc i) h1.ge
  refine ⟨a1.trans h1, a2, ?_⟩
  rcases i with ⟨_ | _, _ | _⟩ <;> simp_all [tc, sg, T.odd₁, T.A₁_one]

/-- The profile is quadratic in the boxes. -/
lemma quad (i : Ix) {s t : ℝ} (hs : s = 1 ∨ s = -1)
    (hi : i.1 = true → s = 1) (h0 : 0 ≤ s * (th i * (t - tc i)))
    (h1 : s * (th i * (t - tc i)) ≤ k.h) : (T.fr i).Quad s T.A T.Ψ t := by
  have hd := T.d_pos
  obtain ⟨u, hu⟩ : ∃ u, u = sg i := ⟨_, rfl⟩
  obtain ⟨c, hc⟩ : ∃ c : ℝ, c = bif i.1 then 1 else 1 / 2 := ⟨_, rfl⟩
  have huu : u = 1 ∨ u = -1 := by rw [hu]; exact sg_or i
  have htc : tc i = u * c := by rw [hu, hc]; rfl
  have e1 : ∀ t, T.A (u * t) = T.A t ∧ T.A₁ (u * t) = u * T.A₁ t ∧ T.Ψ (u * t) = u * T.Ψ t :=
    fun t ↦ by
    rcases huu with h | h <;> rw [h]
    · simp
    · simp [T.P.even, T.odd₁, T.P.oddΨ]
  have key := T.P.quad hd k.hh k.hh1 T.hσ hs (t₀ := c) (t := u * t) (by
    rcases i with ⟨i, j⟩
    cases i
    · left
      have : th (false, j) = u := by rw [hu, th]; simp
      rw [this, htc] at h0 h1
      simp only [Bool.cond_false] at hc
      subst hc
      refine ⟨rfl, ?_, ?_⟩ <;> rcases huu with h | h <;> rw [h] at h0 h1 ⊢ <;> linarith
    · right
      have h2 := hi rfl
      have : th (true, j) = -u := by rw [hu, th]; simp
      rw [this, htc, h2] at h0 h1
      simp only [Bool.cond_true] at hc
      subst hc
      refine ⟨rfl, h2, ?_, ?_⟩ <;> rcases huu with h | h <;> rw [h] at h0 h1 ⊢ <;> linarith)
  obtain ⟨-, k2, k3⟩ := key
  rw [(e1 t).1] at k2
  rw [(e1 t).2.2] at k3
  change T.A t = T.A (tc i) + T.A₁ (tc i) * (t - tc i) + s * T.σ * (t - tc i) ^ 2 / (2 * T.d) ∧
    T.Ψ t = T.Ψ (tc i) + (T.A₁ (tc i) ^ 2 - 1) * (t - tc i) +
    T.A₁ (tc i) * s * T.σ * (t - tc i) ^ 2 / T.d + (t - tc i) ^ 3 / (3 * T.d ^ 2)
  rw [htc, (e1 c).1, (e1 c).2.1, (e1 c).2.2]
  rcases huu with h | h <;> rw [h] at k2 k3 ⊢
  · exact ⟨by linear_combination k2, by linear_combination k3⟩
  · exact ⟨by linear_combination k2, by linear_combination -k3⟩

/-- The size of the perturbation. -/
noncomputable def small (k : Cst) : ℝ := 20 * k.Λ * (20 * k.D ^ 2 * k.K ^ 3)

/-- The bounds for the coefficients of the crease. -/
lemma coeff (i : Ix) : T.ε * (1 + |T.σ * (T.fr i).b / T.l| +
    |T.d ^ 2 * (T.A (tc i) ^ 2 - tc i ^ 2 - tc i * T.Ψ (tc i)) / T.l ^ 3| + |T.d ^ 2 *
    (2 * T.A (tc i) * T.A₁ (tc i) - tc i - T.Ψ (tc i) - tc i * T.A₁ (tc i) ^ 2) * th i / T.l ^ 2|) +
    T.w₀ ≤ 20 * k.D ^ 2 * k.K ^ 3 * (T.ε / T.l ^ 3) := by
  have hl := T.hl
  have hl1 := T.hl1
  have hε := T.hε
  have hK := k.hK
  have hD := k.hD
  have hd := T.d_pos
  have hσ : |T.σ| = 1 := by rcases T.hσ with h | h <;> simp [h]
  have hθ : |th i| = 1 := by rcases th_or i with h | h <;> simp [h]
  obtain ⟨b1, b2, -, b4⟩ := T.P.bound (tc i) (tc_abs i)
  have hK2 : k.K ≤ k.K ^ 2 := by nlinarith
  have hK3 : k.K ^ 2 ≤ k.K ^ 3 := by nlinarith [sq_nonneg k.K]
  have hD2 : T.d ^ 2 ≤ k.D ^ 2 := by gcongr; exact T.hd1
  have hD3 : T.d ≤ k.D ^ 2 := by nlinarith [T.hd1]
  have ht' : |tc i| ≤ 1 := tc_abs i
  have e1 : |(T.fr i).b| ≤ 2 * k.D ^ 2 * k.K ^ 3 := by
    change |T.d * (T.A (tc i) - tc i * T.A₁ (tc i))| ≤ _
    rw [abs_mul, abs_of_pos hd]
    have h1 : |T.A (tc i) - tc i * T.A₁ (tc i)| ≤ 2 * k.K ^ 3 := by
      refine (abs_sub _ _).trans ?_
      rw [abs_mul]
      linarith [mul_le_mul ht' b2 (abs_nonneg _) zero_le_one]
    calc _ ≤ k.D ^ 2 * (2 * k.K ^ 3) := by gcongr
      _ = _ := by ring
  have e2 :
      |T.d ^ 2 * (T.A (tc i) ^ 2 - tc i ^ 2 - tc i * T.Ψ (tc i))| ≤ 3 * k.D ^ 2 * k.K ^ 3 := by
    rw [abs_mul, abs_of_pos (by positivity)]
    have h1 : |T.A (tc i) ^ 2 - tc i ^ 2 - tc i * T.Ψ (tc i)| ≤ 3 * k.K ^ 3 := by
      have g1 : |T.A (tc i) ^ 2| ≤ k.K ^ 2 := by rw [abs_pow]; gcongr
      have g2 : |tc i ^ 2| ≤ 1 := by rw [abs_pow]; exact pow_le_one₀ (abs_nonneg _) ht'
      have g3 : |tc i * T.Ψ (tc i)| ≤ 1 * k.K := by rw [abs_mul]; gcongr
      linarith [abs_sub (T.A (tc i) ^ 2 - tc i ^ 2) (tc i * T.Ψ (tc i)),
        abs_sub (T.A (tc i) ^ 2) (tc i ^ 2)]
    calc _ ≤ k.D ^ 2 * (3 * k.K ^ 3) := by gcongr
      _ = _ := by ring
  have e3 : |T.d ^ 2 * (2 * T.A (tc i) * T.A₁ (tc i) - tc i - T.Ψ (tc i) - tc i * T.A₁ (tc i) ^ 2) *
      th i| ≤ 5 * k.D ^ 2 * k.K ^ 3 := by
    rw [abs_mul, hθ, mul_one, abs_mul, abs_of_pos (by positivity)]
    have h1 : |2 * T.A (tc i) * T.A₁ (tc i) - tc i - T.Ψ (tc i) - tc i * T.A₁ (tc i) ^ 2| ≤
        5 * k.K ^ 3 := by
      have g1 : |2 * T.A (tc i) * T.A₁ (tc i)| ≤ 2 * k.K * k.K := by
        rw [abs_mul, abs_mul, abs_two]; gcongr
      have g2 : |tc i * T.A₁ (tc i) ^ 2| ≤ 1 * k.K ^ 2 := by rw [abs_mul, abs_pow]; gcongr
      have g3 := abs_sub (2 * T.A (tc i) * T.A₁ (tc i) - tc i - T.Ψ (tc i)) (tc i * T.A₁ (tc i) ^ 2)
      have g4 := abs_sub (2 * T.A (tc i) * T.A₁ (tc i) - tc i) (T.Ψ (tc i))
      have g5 := abs_sub (2 * T.A (tc i) * T.A₁ (tc i)) (tc i)
      nlinarith
    calc _ ≤ k.D ^ 2 * (5 * k.K ^ 3) := by gcongr
      _ = _ := by ring
  obtain ⟨M, hM⟩ : ∃ M, M = k.D ^ 2 * k.K ^ 3 := ⟨_, rfl⟩
  have hM1 : 1 ≤ M := by
    rw [hM]
    exact one_le_mul_of_one_le_of_one_le (one_le_pow₀ hD) (one_le_pow₀ hK)
  have p3 : 0 < T.l ^ 3 := by positivity
  have p32 : T.l ^ 3 ≤ T.l ^ 2 := pow_le_pow_of_le_one hl.le hl1 (by norm_num)
  have p31 : T.l ^ 3 ≤ T.l := by simpa using pow_le_pow_of_le_one hl.le hl1 (by norm_num : 1 ≤ 3)
  have p30 : T.l ^ 3 ≤ 1 := pow_le_one₀ hl.le hl1
  have q : ∀ y a n : ℝ, |y| ≤ a * M → 0 ≤ a → T.l ^ 3 ≤ n → |y / n| ≤ a * M / T.l ^ 3 :=
    fun y a n hy ha hn ↦ by
    have hn0 : 0 < n := lt_of_lt_of_le p3 hn
    rw [abs_div, abs_of_pos hn0]
    gcongr
  have f1 :=
    q (T.σ * (T.fr i).b) 2 T.l (by rw [abs_mul, hσ, one_mul, hM]; linarith) (by norm_num) p31
  have f2 := q _ 3 (T.l ^ 3) (e2.trans (by rw [hM]; linarith)) (by norm_num) le_rfl
  have f3 := q _ 5 (T.l ^ 2) (e3.trans (by rw [hM]; linarith)) (by norm_num) p32
  have f4 : 1 ≤ 1 * M / T.l ^ 3 := by rw [le_div_iff₀ p3]; linarith
  have f5 : T.w₀ ≤ T.ε * (1 * M / T.l ^ 3) := by
    rw [w₀]
    gcongr
    linarith
  calc
    _ ≤ T.ε * (1 * M / T.l ^ 3 + 2 * M / T.l ^ 3 + 3 * M / T.l ^ 3 + 5 * M / T.l ^ 3) +
        T.ε * (1 * M / T.l ^ 3) := by
        gcongr
    _ = 12 * M * (T.ε / T.l ^ 3) := by ring
    _ ≤ 20 * M * (T.ε / T.l ^ 3) := by gcongr; norm_num
    _ = _ := by rw [hM]; ring

/-- The coefficients of the frames. -/
lemma bd (i : Ix) (hs : 8 * (k.D ^ 2 * k.K ^ 2 * k.Λ) * T.ε ≤ 1 / 2) : (T.fr i).Bd (k.D * k.K) := by
  have hl := T.hl
  have hl1 := T.hl1
  have hε := T.hε
  have hK := k.hK
  have hD := k.hD
  have hΛ := k.hΛ
  have hd := T.d_pos
  have ht := tc_abs i
  obtain ⟨b1, b2, -, b4⟩ := T.P.bound (tc i) ht
  have hDK : 1 ≤ k.D * k.K := one_le_mul_of_one_le_of_one_le hD hK
  have o1 : |(T.fr i).o₁| ≤ k.Λ * T.w₀ := by
    change |(T.sl - T.sr) * T.w₀ / 2| ≤ _
    rw [abs_div, abs_mul, abs_of_pos T.w₀_pos, abs_two]
    have := (abs_sub T.sl T.sr).trans (add_le_add T.hsl T.hsr)
    have := mul_le_mul_of_nonneg_right this T.w₀_pos.le
    linarith
  have o2 : |(T.fr i).o₁| / T.l ≤ k.Λ * T.ε := by
    rw [div_le_iff₀ hl]
    exact o1.trans (by rw [w₀]; linarith)
  have hP : 1 ≤ k.D ^ 2 * k.K ^ 2 :=
    one_le_mul_of_one_le_of_one_le (one_le_pow₀ hD) (one_le_pow₀ hK)
  have hΛε : 0 ≤ k.Λ * T.ε := by positivity
  have s1 : k.Λ * T.ε ≤ 1 / 16 := by nlinarith
  have eb : |(T.fr i).b| ≤ k.D * (2 * k.K) := by
    change |T.d * (T.A (tc i) - tc i * T.A₁ (tc i))| ≤ _
    rw [abs_mul, abs_of_pos hd]
    have h1 : |T.A (tc i) - tc i * T.A₁ (tc i)| ≤ 2 * k.K := by
      refine (abs_sub _ _).trans ?_
      rw [abs_mul]
      linarith [mul_le_mul ht b2 (abs_nonneg _) zero_le_one]
    exact mul_le_mul T.hd1 h1 (abs_nonneg _) (by linarith)
  refine ⟨hDK, hl1, ?_, ?_, ?_, ?_⟩
  · change |tc i * (T.fr i).o₁ / T.l| ≤ _
    rw [abs_div, abs_mul, abs_of_pos hl, mul_div_assoc]
    calc _ ≤ 1 * (k.Λ * T.ε) := mul_le_mul ht o2 (by positivity) zero_le_one
      _ ≤ _ := by linarith
  · change |(T.fr i).b * (T.fr i).o₁ / T.l| ≤ _
    rw [abs_div, abs_mul, abs_of_pos hl, mul_div_assoc]
    calc _ ≤ k.D * (2 * k.K) * (k.Λ * T.ε) := mul_le_mul eb o2 (by positivity) (by positivity)
      _ ≤ k.D * (2 * k.K) * (1 / 16) := by gcongr
      _ ≤ _ := by nlinarith
  · change |T.d * T.A₁ (tc i)| ≤ _
    rw [abs_mul, abs_of_pos hd]
    exact mul_le_mul T.hd1 b2 (abs_nonneg _) (by linarith)
  · have e : (T.fr i).l ^ 2 * (T.fr i).ϖ = th i *
        (T.d ^ 2 * (T.A (tc i) * T.A₁ (tc i) - T.Ψ (tc i) - tc i)) * ((T.fr i).o₁ / T.l) := by
      change T.l ^ 2 * (th i * T.d ^ 2 * (T.fr i).o₁ *
        (T.A (tc i) * T.A₁ (tc i) - T.Ψ (tc i) - tc i) / T.l ^ 3) = _
      field_simp
    have hθ : |th i| = 1 := by rcases th_or i with h | h <;> simp [h]
    have h1 : |T.A (tc i) * T.A₁ (tc i) - T.Ψ (tc i) - tc i| ≤ 3 * k.K ^ 2 := by
      have g1 : |T.A (tc i) * T.A₁ (tc i)| ≤ k.K * k.K := by rw [abs_mul]; gcongr
      have g2 := abs_sub (T.A (tc i) * T.A₁ (tc i) - T.Ψ (tc i)) (tc i)
      have g3 := abs_sub (T.A (tc i) * T.A₁ (tc i)) (T.Ψ (tc i))
      nlinarith
    rw [e, abs_mul, abs_mul, hθ, one_mul, abs_mul, abs_of_pos (by positivity : 0 < T.d ^ 2),
      abs_div, abs_of_pos hl]
    calc _ ≤ k.D ^ 2 * (3 * k.K ^ 2) * (k.Λ * T.ε) := by
          gcongr
          exact T.hd1
      _ ≤ 1 := by nlinarith
      _ ≤ _ := hDK

/-- The crease in a box. -/
noncomputable def tn (i : Ix) (hs : small k * (T.ε / T.l ^ 3) ≤ 1 / 4) : Tn where
  ε := T.ε
  w₀ := T.w₀
  Λ := k.Λ
  sl := T.sl
  sr := T.sr
  z := T.z
  t₀ := th i * tc i
  β := T.σ * (T.fr i).b / T.l
  δ₀ := T.d ^ 2 * (T.A (tc i) ^ 2 - tc i ^ 2 - tc i * T.Ψ (tc i)) / T.l ^ 3
  δ₁ := T.d ^ 2 * (2 * T.A (tc i) * T.A₁ (tc i) - tc i - T.Ψ (tc i) - tc i * T.A₁ (tc i) ^ 2) *
      th i / T.l ^ 2
  hε := T.hε
  hw := T.w₀_pos
  hl := T.hsl
  hr := T.hsr
  ht := by rcases i with ⟨_ | _, _ | _⟩ <;> norm_num [th, tc, sg, abs_le]
  hz := T.hz
  small := by
    have := T.coeff i
    have hΛ : 0 ≤ 20 * k.Λ := by linarith [k.hΛ]
    refine le_trans ?_ hs
    rw [small, mul_assoc _ _ (T.ε / T.l ^ 3)]
    exact mul_le_mul_of_nonneg_left (by linarith) hΛ

variable {T}

lemma tn_κ (i : Ix) (hs : small k * (T.ε / T.l ^ 3) ≤ 1 / 4) :
    (T.tn i hs).κ ≤ small k * (T.ε / T.l ^ 3) := by
  have := T.coeff i
  have hΛ : 0 ≤ 20 * k.Λ := by linarith [k.hΛ]
  change 20 * k.Λ * _ ≤ _
  rw [small, mul_assoc _ _ (T.ε / T.l ^ 3)]
  exact mul_le_mul_of_nonneg_left ((add_comm _ _).trans_le this) hΛ

lemma fits (i : Ix) (hs : small k * (T.ε / T.l ^ 3) ≤ 1 / 4) : (T.fr i).Fits (T.tn i hs) :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- **The assumptions of the filling lemma hold in all boxes.** -/
theorem exists_par (k : Cst) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ (T : Th k) (i : Ix) (hs : small k * (T.ε / T.l ^ 3) ≤ 1 / 4),
    C * (small k * (T.ε / T.l ^ 3)) ≤ 1 / 100 → ∃ p : Par, p.δ ≤ C * (small k * (T.ε / T.l ^ 3)) ∧
    (∀ s, gC s p = (T.tn i hs).cr.g s) ∧ (∀ s, (fun j ↦ vC s j p) =
    fun j ↦ if j = 0 then (T.tn i hs).cr.v₀ s else (T.tn i hs).cr.v₁) ∧ (i.1 = true → p.Flat) := by
  obtain ⟨C, hC, h⟩ := Tn.exists_par
  refine ⟨C, hC, fun T i hs hC' ↦ ?_⟩
  have h1 : C * (T.tn i hs).κ ≤ C * (small k * (T.ε / T.l ^ 3)) :=
    mul_le_mul_of_nonneg_left (tn_κ i hs) (by linarith)
  obtain ⟨p, e1, e2, e3, e4, e5⟩ := h (T.tn i hs) (h1.trans hC')
  refine ⟨p, by rw [e1]; exact h1, e2, fun s ↦ ?_, fun hi ↦ ?_⟩
  · funext j
    revert j
    exact Fin.forall_fin_two.2 ⟨e3 s, e4 s⟩
  · obtain ⟨a1, a2, a3⟩ := T.end_val hi
    refine e5 ?_ ?_ ?_
    · change T.σ * (T.d * (T.A (tc i) - tc i * T.A₁ (tc i))) / T.l = 0
      rw [a1, a3]
      linear_combination (-(T.σ * T.d / T.l)) * tc_sq hi
    · change T.d ^ 2 * (T.A (tc i) ^ 2 - tc i ^ 2 - tc i * T.Ψ (tc i)) / T.l ^ 3 = 0
      rw [a1, a2]
      linear_combination (-(T.d ^ 2 / T.l ^ 3)) * tc_sq hi
    · change T.d ^ 2 * (2 * T.A (tc i) * T.A₁ (tc i) - tc i - T.Ψ (tc i) - tc i * T.A₁ (tc i) ^ 2) *
        th i / T.l ^ 2 = 0
      rw [a1, a2, a3]
      linear_combination (-(T.d ^ 2 * th i * tc i / T.l ^ 2)) * tc_sq hi

end Th

end Confinement
