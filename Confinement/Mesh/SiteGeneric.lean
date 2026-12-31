/-
Copyright (c) 2026 Sergio Conti, Francesco Maggi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sergio Conti, Francesco Maggi
-/
import Confinement.Mesh.SiteDisk

/-!
# The positions of the sites: condition (b), and a uniform margin

[CM], Section 4.3. The conditions are: (a) the closed disk which has an interval between
adjacent sites as diameter contains no other site; (b) no four sites are on a circle. Here (b) is
stated in the form: no point has the same distance from four different sites. The relative positions
are chosen for finitely many triangles at once. Two triangles can have a common position variable,
but the three sides of one triangle have different variables. A side can have the variables of a key
in the reversed order.
-/

open Set Metric Topology Filter
open scoped RealInnerProductSpace

namespace Confinement

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)

/-- The indices of the sites of a triangle, without repetitions. -/
abbrev SI (N : ℕ) := Fin 3 × Fin (N + 1)

/-- The site with index `j`. -/
noncomputable def st {N : ℕ} (P : Fin 3 → ℝ²) (t : Fin 3 → ℕ → ℝ) (j : SI N) : ℝ² := sp P t j.1 j.2

/-- Condition (b). -/
def NoFour (N : ℕ) (P : Fin 3 → ℝ²) (t : Fin 3 → ℕ → ℝ) : Prop := ∀ j : Fin 4 → SI N,
    Function.Injective j → ¬ ∃ z, ∀ a, dist z (st P t (j a)) = dist z (st P t (j 0))

/-- Condition (a), strictly. -/
def DiskOK (N : ℕ) (P : Fin 3 → ℝ²) (t : Fin 3 → ℕ → ℝ) : Prop :=
  ∀ (l m : Fin 3) (i j : Fin (N + 1)),
    Far N l i m j → 0 < ⟪sp P t m j - sp P t l i, sp P t m j - sp P t l (i + 1)⟫

/-! ### Algebra -/

lemma dist_sq_two (z q : ℝ²) : dist z q ^ 2 = (z 0 - q 0) ^ 2 + (z 1 - q 1) ^ 2 := by
  rw [dist_eq_norm, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
  simp

/-- The polynomial which vanishes if four points are on a circle. -/
def icd {A : Type*} [CommRing A] (x₁ y₁ x₂ y₂ x₃ y₃ x₄ y₄ : A) : A := (x₁ - x₄) * ((y₂ - y₄) *
    ((x₃ - x₄) ^ 2 + (y₃ - y₄) ^ 2) - (y₃ - y₄) * ((x₂ - x₄) ^ 2 + (y₂ - y₄) ^ 2)) - (y₁ - y₄) *
    ((x₂ - x₄) * ((x₃ - x₄) ^ 2 + (y₃ - y₄) ^ 2) - (x₃ - x₄) * ((x₂ - x₄) ^ 2 + (y₂ - y₄) ^ 2)) +
    ((x₁ - x₄) ^ 2 + (y₁ - y₄) ^ 2) * ((x₂ - x₄) * (y₃ - y₄) - (x₃ - x₄) * (y₂ - y₄))

/-- The orientation, as a polynomial. -/
def ori {A : Type*} [CommRing A] (x₁ y₁ x₂ y₂ x₃ y₃ : A) : A :=
  (x₂ - x₁) * (y₃ - y₁) - (y₂ - y₁) * (x₃ - x₁)

lemma icd_eq_zero {z q₁ q₂ q₃ q₄ : ℝ²} (h₁ : dist z q₁ = dist z q₄) (h₂ : dist z q₂ = dist z q₄)
    (h₃ : dist z q₃ = dist z q₄) :
    icd (q₁ 0) (q₁ 1) (q₂ 0) (q₂ 1) (q₃ 0) (q₃ 1) (q₄ 0) (q₄ 1) = 0 := by
  have key : ∀ q, dist z q = dist z q₄ →
      (q 0 - q₄ 0) ^ 2 + (q 1 - q₄ 1) ^ 2 =
        2 * (z 0 - q₄ 0) * (q 0 - q₄ 0) + 2 * (z 1 - q₄ 1) * (q 1 - q₄ 1) := fun q h ↦ by
    have h' : dist z q ^ 2 = dist z q₄ ^ 2 := by rw [h]
    rw [dist_sq_two, dist_sq_two] at h'
    linear_combination h'
  rw [icd, key q₁ h₁, key q₂ h₂, key q₃ h₃]
  ring

/-- The polynomial is quadratic in the position of the fourth point. -/
lemma icd_second (x₁ y₁ x₂ y₂ x₃ y₃ a b u v : ℝ) : icd x₁ y₁ x₂ y₂ x₃ y₃ (a + 1 * u) (b + 1 * v) +
    icd x₁ y₁ x₂ y₂ x₃ y₃ (a + -1 * u) (b + -1 * v) - 2 * icd x₁ y₁ x₂ y₂ x₃ y₃ (a + 0 * u)
    (b + 0 * v) = -2 * (u ^ 2 + v ^ 2) * ori x₁ y₁ x₂ y₂ x₃ y₃ := by
  simp only [icd, ori]
  ring

/-- Three different points on a line do not have the same distance from a point. -/
lemma eq_of_collinear {z q₁ q₂ q₃ : ℝ²} (ho : ori (q₁ 0) (q₁ 1) (q₂ 0) (q₂ 1) (q₃ 0) (q₃ 1) = 0)
    (h₂ : dist z q₂ = dist z q₁) (h₃ : dist z q₃ = dist z q₁) : q₂ = q₁ ∨ q₃ = q₁ ∨ q₂ = q₃ := by
  have key : ∀ q, dist z q = dist z q₁ →
      (q 0 - q₁ 0) ^ 2 + (q 1 - q₁ 1) ^ 2 =
        2 * (z 0 - q₁ 0) * (q 0 - q₁ 0) + 2 * (z 1 - q₁ 1) * (q 1 - q₁ 1) := fun q h ↦ by
    have h' : dist z q ^ 2 = dist z q₁ ^ 2 := by rw [h]
    rw [dist_sq_two, dist_sq_two] at h'
    linear_combination h'
  have k2 := key q₂ h₂
  have k3 := key q₃ h₃
  have zero : ∀ p q : ℝ², (p 0 - q 0) ^ 2 + (p 1 - q 1) ^ 2 = 0 → p = q := fun p q h ↦ by
    have h1 : (p 0 - q 0) ^ 2 = 0 := by nlinarith [sq_nonneg (p 0 - q 0), sq_nonneg (p 1 - q 1)]
    have h2 : (p 1 - q 1) ^ 2 = 0 := by nlinarith [sq_nonneg (p 0 - q 0), sq_nonneg (p 1 - q 1)]
    ext i
    revert i
    exact Fin.forall_fin_two.2 ⟨sub_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 h1),
      sub_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 h2)⟩
  rw [ori] at ho
  by_cases e2 : (q₂ 0 - q₁ 0) ^ 2 + (q₂ 1 - q₁ 1) ^ 2 = 0
  · exact .inl (zero _ _ e2)
  by_cases e3 : (q₃ 0 - q₁ 0) ^ 2 + (q₃ 1 - q₁ 1) ^ 2 = 0
  · exact .inr (.inl (zero _ _ e3))
  refine .inr (.inr (zero _ _ ?_))
  obtain ⟨a, ha⟩ : ∃ a, a = q₂ 0 - q₁ 0 := ⟨_, rfl⟩
  obtain ⟨b, hb⟩ : ∃ b, b = q₂ 1 - q₁ 1 := ⟨_, rfl⟩
  obtain ⟨c, hc⟩ : ∃ c, c = q₃ 0 - q₁ 0 := ⟨_, rfl⟩
  obtain ⟨d, hd⟩ : ∃ d, d = q₃ 1 - q₁ 1 := ⟨_, rfl⟩
  rw [← ha, ← hb] at k2 e2 ho
  rw [← hc, ← hd] at k3 e3 ho
  rw [show q₂ 0 - q₃ 0 = a - c by rw [ha, hc]; ring, show q₂ 1 - q₃ 1 = b - d by rw [hb, hd]; ring]
  generalize 2 * (z 0 - q₁ 0) = u at *
  generalize 2 * (z 1 - q₁ 1) = v at *
  have m1 : c ^ 2 + d ^ 2 = a * c + b * d := mul_left_cancel₀ e2 (by
    linear_combination (a ^ 2 + b ^ 2) * k3 + (v * a - u * b) * ho - (a * c + b * d) * k2)
  have m2 : a ^ 2 + b ^ 2 = a * c + b * d := mul_left_cancel₀ e3 (by
    linear_combination (c ^ 2 + d ^ 2) * k2 + (u * d - v * c) * ho - (a * c + b * d) * k3)
  linear_combination m1 + m2

/-! ### The generic choice -/

section Generic

variable {κ : Type*}

/-- The variable for the site `i` on the side with the key `k`. The second part of the key says if
the order of the sites is reversed. -/
def vr (N : ℕ) (k : κ × Bool) (i : ℕ) : κ × ℕ := (k.1, if k.2 then N + 1 - i else i)

/-- The relative positions of the sites on the side with the key `k`, in terms of the variables `x`.
-/
def pr (N : ℕ) (x : κ × ℕ → ℝ) (k : κ × Bool) (i : ℕ) : ℝ :=
  if i = 0 then 0 else if i = N + 1 then 1 else if k.2 then 1 - x (vr N k i) else x (vr N k i)

/-- The positions in the reversed order. -/
lemma pr_flip {N : ℕ} (x : κ × ℕ → ℝ) (k : κ) (f : Bool) {i : ℕ} (hi : i ≤ N + 1) :
    pr N x (k, !f) i = 1 - pr N x (k, f) (N + 1 - i) := by
  rcases Nat.eq_zero_or_pos i with rfl | h0
  · simp [pr]
  rcases hi.eq_or_lt with rfl | h1
  · simp [pr]
  have e1 : N + 1 - i ≠ 0 := by omega
  have e2 : N + 1 - i ≠ N + 1 := by omega
  have e3 : N + 1 - (N + 1 - i) = i := by omega
  cases f <;> simp [pr, vr, h0.ne', h1.ne, e1, e2, e3]

/-- A coordinate of a site with a position variable. -/
noncomputable def lpol (a b : ℝ) (f : Bool) (v : κ × ℕ) : MvPolynomial (κ × ℕ) ℝ :=
  MvPolynomial.C a + (if f then 1 - MvPolynomial.X v else MvPolynomial.X v) * MvPolynomial.C (b - a)

/-- The coordinates of a site as polynomials in the variables. -/
noncomputable def pol {N : ℕ} (P : Fin 3 → ℝ²) (key : Fin 3 → κ × Bool) (j : SI N)
    (c : Fin 2) : MvPolynomial (κ × ℕ) ℝ :=
  if (j.2 : ℕ) = 0 then MvPolynomial.C (P (j.1 + 1) c) else
    lpol (P (j.1 + 1) c) (P (j.1 + 2) c) (key j.1).2 (vr N (key j.1) j.2)

lemma eval_pol {N : ℕ} (P : Fin 3 → ℝ²) (key : Fin 3 → κ × Bool) (j : SI N) (c : Fin 2)
    (x : κ × ℕ → ℝ) :
    MvPolynomial.eval x (pol P key j c) = st P (fun l ↦ pr N x (key l)) j c := by
  have h := j.2.2
  rw [pol, st, sp, pr]
  by_cases h0 : (j.2 : ℕ) = 0
  · simp [h0]
  · have h1 : (j.2 : ℕ) ≠ N + 1 := by omega
    cases h2 : (key j.1).2 <;> simp [h0, h1, lpol]

/-- The condition for four sites. -/
noncomputable def fourPol {N : ℕ} (P : Fin 3 → ℝ²)
    (key : Fin 3 → κ × Bool) (j : Fin 4 → SI N) : MvPolynomial (κ × ℕ) ℝ :=
  icd (pol P key (j 0) 0) (pol P key (j 0) 1) (pol P key (j 1) 0) (pol P key (j 1) 1)
    (pol P key (j 2) 0) (pol P key (j 2) 1) (pol P key (j 3) 0) (pol P key (j 3) 1)

noncomputable def oriPol {N : ℕ} (P : Fin 3 → ℝ²) (key : Fin 3 → κ × Bool)
    (j : Fin 4 → SI N) : MvPolynomial (κ × ℕ) ℝ := ori (pol P key (j 0) 0) (pol P key (j 0) 1)
    (pol P key (j 1) 0) (pol P key (j 1) 1) (pol P key (j 2) 0) (pol P key (j 2) 1)

lemma eval_fourPol {N : ℕ} (P : Fin 3 → ℝ²) (key : Fin 3 → κ × Bool) (j : Fin 4 → SI N)
    (x : κ × ℕ → ℝ) :
    MvPolynomial.eval x (fourPol P key j) =
      icd (st P (fun l ↦ pr N x (key l)) (j 0) 0) (st P (fun l ↦ pr N x (key l)) (j 0) 1)
        (st P (fun l ↦ pr N x (key l)) (j 1) 0) (st P (fun l ↦ pr N x (key l)) (j 1) 1)
        (st P (fun l ↦ pr N x (key l)) (j 2) 0) (st P (fun l ↦ pr N x (key l)) (j 2) 1)
        (st P (fun l ↦ pr N x (key l)) (j 3) 0) (st P (fun l ↦ pr N x (key l)) (j 3) 1) := by
  simp only [fourPol, icd, map_add, map_sub, map_mul, map_pow, eval_pol]

lemma eval_oriPol {N : ℕ} (P : Fin 3 → ℝ²) (key : Fin 3 → κ × Bool) (j : Fin 4 → SI N)
    (x : κ × ℕ → ℝ) :
    MvPolynomial.eval x (oriPol P key j) =
      ori (st P (fun l ↦ pr N x (key l)) (j 0) 0) (st P (fun l ↦ pr N x (key l)) (j 0) 1)
        (st P (fun l ↦ pr N x (key l)) (j 1) 0) (st P (fun l ↦ pr N x (key l)) (j 1) 1)
        (st P (fun l ↦ pr N x (key l)) (j 2) 0) (st P (fun l ↦ pr N x (key l)) (j 2) 1) := by
  simp only [oriPol, ori, map_sub, map_mul, eval_pol]

/-- If three of the sites are not always on a line and the fourth one can move, then the condition
is not trivial. -/
lemma fourPol_ne_zero {N : ℕ} {P : Fin 3 → ℝ²} (hP : ∀ l, P (l + 2) ≠ P (l + 1))
    {key : Fin 3 → κ × Bool} (hkey : Function.Injective fun l ↦ (key l).1)
    {j : Fin 4 → SI N} (hj : Function.Injective j)
    (hfree : ((j 3).2 : ℕ) ≠ 0) (ho : oriPol P key j ≠ 0) : fourPol P key j ≠ 0 := by
  classical
  intro h0
  obtain ⟨x, hx⟩ : ∃ x, MvPolynomial.eval x (oriPol P key j) ≠ 0 := by
    by_contra! h
    exact ho (MvPolynomial.funext fun x ↦ by rw [h x, map_zero])
  set y : ℝ → κ × ℕ → ℝ := fun s ↦ Function.update x (vr N (key (j 3).1) (j 3).2) s with hy
  -- the other sites do not move
  have hfix : ∀ (a : Fin 4) s, a ≠ 3 → st P (fun l ↦ pr N (y s) (key l)) (j a) =
      st P (fun l ↦ pr N x (key l)) (j a) := by
    intro a s ha
    have h := (j a).2.2
    have h' := (j 3).2.2
    rw [st, st, sp, sp, pr, pr]
    by_cases h0 : ((j a).2 : ℕ) = 0
    · rw [ite_eq_left h0, ite_eq_left h0]
    have hne : vr N (key (j a).1) (j a).2 ≠ vr N (key (j 3).1) (j 3).2 := fun e ↦ by
      obtain ⟨e1, e2⟩ := Prod.ext_iff.1 e
      have e3 : (j a).1 = (j 3).1 := hkey e1
      dsimp only [vr] at e2
      rw [e3] at e2
      refine ha (hj (Prod.ext e3 (Fin.ext ?_)))
      split_ifs at e2 <;> omega
    rw [hy]
    dsimp only
    rw [Function.update_of_ne hne]
  -- the fourth site moves on a line
  obtain ⟨a, u, hu, hmove⟩ : ∃ a u : Fin 2 → ℝ, 0 < u 0 ^ 2 + u 1 ^ 2 ∧
      ∀ s (c : Fin 2), st P (fun l ↦ pr N (y s) (key l)) (j 3) c = a c + s * u c := by
    have h := (j 3).2.2
    have hu : 0 < (P ((j 3).1 + 2) 0 - P ((j 3).1 + 1) 0) ^ 2 +
        (P ((j 3).1 + 2) 1 - P ((j 3).1 + 1) 1) ^ 2 := by
      have h3 := norm_pos_iff.2 (sub_ne_zero.2 (hP (j 3).1))
      have h4 : 0 < ‖P ((j 3).1 + 2) - P ((j 3).1 + 1)‖ ^ 2 := by positivity
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two] at h4
      simpa using h4
    have hm : ∀ s (c : Fin 2), st P (fun l ↦ pr N (y s) (key l)) (j 3) c = P ((j 3).1 + 1) c +
        (if (key (j 3).1).2 then 1 - s else s) * (P ((j 3).1 + 2) c - P ((j 3).1 + 1) c) := by
      intro s c
      rw [st, sp, pr, ite_eq_right hfree, ite_eq_right (by omega), hy]
      dsimp only
      rw [Function.update_self]
      rfl
    cases hf : (key (j 3).1).2
    · refine ⟨fun c ↦ P ((j 3).1 + 1) c, fun c ↦ P ((j 3).1 + 2) c - P ((j 3).1 + 1) c, hu,
        fun s c ↦ ?_⟩
      rw [hm, hf]
      rfl
    · refine ⟨fun c ↦ P ((j 3).1 + 2) c, fun c ↦ P ((j 3).1 + 1) c - P ((j 3).1 + 2) c, ?_,
        fun s c ↦ ?_⟩
      · rw [← neg_sq, neg_sub, ← neg_sq (P ((j 3).1 + 1) 1 - _), neg_sub]
        exact hu
      · rw [hm, hf, ite_eq_left rfl]
        ring
  have hz : ∀ s, icd (st P (fun l ↦ pr N x (key l)) (j 0) 0) (st P (fun l ↦ pr N x (key l)) (j 0) 1)
      (st P (fun l ↦ pr N x (key l)) (j 1) 0) (st P (fun l ↦ pr N x (key l)) (j 1) 1)
      (st P (fun l ↦ pr N x (key l)) (j 2) 0) (st P (fun l ↦ pr N x (key l)) (j 2) 1)
      (a 0 + s * u 0) (a 1 + s * u 1) = 0 := fun s ↦ by
    have h1 := eval_fourPol P key j (y s)
    rw [h0, map_zero, hfix 0 s (by decide), hfix 1 s (by decide), hfix 2 s (by decide), hmove,
      hmove] at h1
    exact h1.symm
  have h2 := icd_second (st P (fun l ↦ pr N x (key l)) (j 0) 0)
      (st P (fun l ↦ pr N x (key l)) (j 0) 1) (st P (fun l ↦ pr N x (key l)) (j 1) 0)
      (st P (fun l ↦ pr N x (key l)) (j 1) 1) (st P (fun l ↦ pr N x (key l)) (j 2) 0)
      (st P (fun l ↦ pr N x (key l)) (j 2) 1) (a 0) (a 1) (u 0) (u 1)
  rw [hz, hz, hz, ← eval_oriPol] at h2
  have h5 : (u 0 ^ 2 + u 1 ^ 2) * MvPolynomial.eval x (oriPol P key j) = 0 := by linarith
  exact hx ((mul_eq_zero.1 h5).resolve_left hu.ne')

/-- Different indices give different sites. -/
lemma st_injective {N : ℕ} {P : Fin 3 → ℝ²} (hP : ∀ l, P (l + 2) ≠ P (l + 1)) {t : Fin 3 → ℕ → ℝ}
    (hd : DiskOK N P t) (hlt : ∀ l, ∀ i ≤ N, t l i < t l (i + 1)) (h0 : ∀ l, t l 0 = 0)
    (h1 : ∀ l, t l (N + 1) = 1) : Function.Injective (st P t : SI N → ℝ²) := by
  have adj : ∀ l, ∀ i ≤ N, sp P t l i ≠ sp P t l (i + 1) := fun l i hi h ↦ by
    rw [sp, sp] at h
    have h2 := smul_left_injective ℝ (sub_ne_zero.2 (hP l)) (add_left_cancel h)
    exact (hlt l i hi).ne h2
  rintro ⟨l, i⟩ ⟨m, j⟩ h
  by_contra hne
  have hi : (i : ℕ) ≤ N := by omega
  have hj : (j : ℕ) ≤ N := by omega
  change sp P t l i = sp P t m j at h
  by_cases hf : Far N l i m j
  · have h2 := hd l m i j hf
    rw [h, sub_self, inner_zero_left] at h2
    exact lt_irrefl _ h2
  · rw [Far, not_and_or, not_not, not_not] at hf
    rcases hf with ⟨rfl, h2 | h2⟩ | ⟨h2, rfl, h3⟩
    · exact hne (by rw [Fin.ext h2])
    · rw [h2] at h
      exact adj m i hi h
    · refine adj l i hi ?_
      rw [h, h3, h2, sp, sp, h0, h1, (fin3 l).1]
      module

lemma exists_perm (a : Fin 4) : ∃ σ : Equiv.Perm (Fin 4), σ 3 = a := ⟨Equiv.swap 3 a, by simp⟩

/-- **Generic positions of the sites.** If the relative positions `b` satisfy condition (a) in
finitely many triangles, then arbitrarily close there are positions which also satisfy (b). -/
theorem exists_sites_generic {ι : Type*} [Finite ι] {N : ℕ} {P : ι → Fin 3 → ℝ²}
    (hP : ∀ τ l, P τ (l + 2) ≠ P τ (l + 1)) {key : ι → Fin 3 → κ × Bool}
    (hkey : ∀ τ, Function.Injective fun l ↦ (key τ l).1)
    {b : κ × ℕ → ℝ} (hd : ∀ τ, DiskOK N (P τ) fun l ↦ pr N b (key τ l))
    (hlt : ∀ τ l, ∀ i : Fin (N + 1), pr N b (key τ l) i < pr N b (key τ l) (i + 1)) :
    ∃ x : κ × ℕ → ℝ, ∀ τ, DiskOK N (P τ) (fun l ↦ pr N x (key τ l)) ∧ NoFour N (P τ)
    (fun l ↦ pr N x (key τ l)) ∧ ∀ l, ∀ i ≤ N, pr N x (key τ l) i < pr N x (key τ l) (i + 1) := by
  classical
  have := Fintype.ofFinite ι
  -- condition (a) is open
  have hc : ∀ (k : κ × Bool) (i : ℕ), Continuous fun x : κ × ℕ → ℝ ↦ pr N x k i := fun k i ↦ by
    unfold pr
    split_ifs
    exacts [continuous_const, continuous_const, continuous_const.sub (continuous_apply _),
      continuous_apply _]
  have hcs : ∀ τ l i, Continuous fun x : κ × ℕ → ℝ ↦ sp (P τ) (fun l ↦ pr N x (key τ l)) l i :=
    fun τ l i ↦ by
    unfold sp
    exact continuous_const.add ((hc _ _).smul continuous_const)
  have hop : ∀ᶠ x in 𝓝 b, ∀ τ, DiskOK N (P τ) (fun l ↦ pr N x (key τ l)) ∧
      ∀ l, ∀ i : Fin (N + 1), pr N x (key τ l) i < pr N x (key τ l) (i + 1) := by
    refine eventually_all.2 fun τ ↦ (eventually_all.2
      fun l ↦ eventually_all.2 fun m ↦ eventually_all.2 fun i ↦ eventually_all.2 fun j ↦ ?_).and
      (eventually_all.2 fun l ↦ eventually_all.2 fun i ↦ ?_)
    · by_cases hf : Far N l i m j
      · have h1 : ∀ᶠ x in 𝓝 b, 0 < ⟪sp (P τ) (fun l ↦ pr N x (key τ l)) m j -
            sp (P τ) (fun l ↦ pr N x (key τ l)) l i, sp (P τ) (fun l ↦ pr N x (key τ l)) m j -
            sp (P τ) (fun l ↦ pr N x (key τ l)) l (i + 1)⟫ := (((hcs τ m j).sub (hcs τ l i)).inner
            ((hcs τ m j).sub (hcs τ l (i + 1)))).continuousAt.eventually
            (lt_mem_nhds (hd τ l m i j hf))
        exact h1.mono fun x hx _ ↦ hx
      · exact Eventually.of_forall fun x h ↦ absurd h hf
    · exact (hc _ _).continuousAt.eventually_lt (hc _ _).continuousAt (hlt τ l i)
  -- a product neighborhood
  rw [nhds_pi, Filter.eventually_iff, Filter.mem_pi] at hop
  obtain ⟨S, hS, u, hu, hsub⟩ := hop
  have hinf : ∀ v, (if v ∈ S then u v else univ : Set ℝ).Infinite := fun v ↦ by
    split_ifs
    · exact infinite_of_mem_nhds (b v) (hu v)
    · exact infinite_univ
  -- the conditions
  obtain ⟨x, hx, hne⟩ :=
    exists_generic (fun q : {q : ι × (Fin 4 → SI N) // fourPol (P q.1) (key q.1) q.2 ≠ 0} ↦
      fourPol (P q.1.1) (key q.1.1) q.1.2) (fun q ↦ q.2) _ hinf
  have hx' := hsub (show x ∈ S.pi u from fun v hv ↦ by
    have := hx v
    rwa [ite_eq_left hv] at this)
  refine ⟨x, fun τ ↦ ⟨(hx' τ).1, fun j hj ⟨z, hz⟩ ↦ ?_, fun l i hi ↦ (hx' τ).2 l ⟨i, by omega⟩⟩⟩
  have hinj :=
    st_injective (hP τ) (hx' τ).1 (fun l i hi ↦ (hx' τ).2 l ⟨i, by omega⟩) (fun l ↦ rfl) (fun l ↦ by
    simp [pr])
  -- one of the four sites is not a corner
  obtain ⟨a, ha⟩ : ∃ a, ((j a).2 : ℕ) ≠ 0 := by
    by_contra! h
    have h1 : Function.Injective fun a ↦ (j a).1 := fun a a' e ↦
      hj (Prod.ext e (Fin.ext ((h a).trans (h a').symm)))
    have := Fintype.card_le_of_injective _ h1
    simp at this
  obtain ⟨σ, hσ⟩ := exists_perm a
  have hj' : Function.Injective (j ∘ σ) := hj.comp σ.injective
  have hd : ∀ a a', dist z (st (P τ) (fun l ↦ pr N x (key τ l)) ((j ∘ σ) a)) =
      dist z (st (P τ) (fun l ↦ pr N x (key τ l)) ((j ∘ σ) a')) :=
    fun a a' ↦ (hz (σ a)).trans (hz (σ a')).symm
  by_cases ho : MvPolynomial.eval x (oriPol (P τ) (key τ) (j ∘ σ)) = 0
  · rw [eval_oriPol] at ho
    rcases eq_of_collinear ho (hd 1 0) (hd 2 0) with h | h | h
    · exact absurd (hj' (hinj h)) (by decide)
    · exact absurd (hj' (hinj h)) (by decide)
    · exact absurd (hj' (hinj h)) (by decide)
  · have h1 : oriPol (P τ) (key τ) (j ∘ σ) ≠ 0 := fun h ↦ ho (by rw [h, map_zero])
    have h2 := fourPol_ne_zero (hP τ) (hkey τ) hj' (by rw [Function.comp_apply, hσ]; exact ha) h1
    refine hne ⟨(τ, j ∘ σ), h2⟩ ?_
    rw [eval_fourPol]
    exact icd_eq_zero (hd 0 3) (hd 1 3) (hd 2 3)

end Generic

/-! ### The margin -/

/-- Conditions (a) and (b) with a margin `c`. -/
structure SiteOK (c : ℝ) (N : ℕ) (P : Fin 3 → ℝ²) (t : Fin 3 → ℕ → ℝ) : Prop where
  disk : ∀ (l m : Fin 3) (i j : Fin (N + 1)), Far N l i m j →
    c ≤ ⟪sp P t m j - sp P t l i, sp P t m j - sp P t l (i + 1)⟫
  four : ∀ j : Fin 4 → SI N, Function.Injective j → ∀ z ∈ tri P,
    ∃ a, c ≤ |dist z (st P t (j a)) ^ 2 - dist z (st P t (j 0)) ^ 2|

lemma exists_le_finite {ι : Type*} [Finite ι] {f : ι → ℝ}
    (hf : ∀ i, 0 < f i) : ∃ c, 0 < c ∧ ∀ i, c ≤ f i := by
  rcases isEmpty_or_nonempty ι with h | h
  · exact ⟨1, one_pos, fun i ↦ isEmptyElim i⟩
  · obtain ⟨i, hi⟩ := Finite.exists_min f
    exact ⟨f i, hf i, hi⟩

/-- **The margin.** Conditions (a) and (b) hold with a margin, also after a small perturbation of
the triangle. -/
theorem exists_margin {N : ℕ} {P : Fin 3 → ℝ²} {t : Fin 3 → ℕ → ℝ} (hd : DiskOK N P t)
    (hb : NoFour N P t) : ∃ c, 0 < c ∧ ∀ᶠ P' in 𝓝 P, SiteOK c N P' t := by
  have hcs : ∀ l i, Continuous fun P : Fin 3 → ℝ² ↦ sp P t l i := fun l i ↦ by
    unfold sp
    fun_prop
  -- condition (a)
  obtain ⟨c₁, h1, H1⟩ := exists_le_finite (ι :=
      {q : (Fin 3 × Fin 3) × (Fin (N + 1) × Fin (N + 1)) // Far N q.1.1 q.2.1 q.1.2 q.2.2}) (f :=
      fun q ↦ ⟪sp P t q.1.1.2 q.1.2.2 - sp P t q.1.1.1 q.1.2.1,
      sp P t q.1.1.2 q.1.2.2 - sp P t q.1.1.1 (q.1.2.1 + 1)⟫) fun q ↦ hd _ _ _ _ q.2
  have E1 : ∀ᶠ P' in 𝓝 P, ∀ (l m : Fin 3) (i j : Fin (N + 1)), Far N l i m j →
      c₁ / 2 ≤ ⟪sp P' t m j - sp P' t l i, sp P' t m j - sp P' t l (i + 1)⟫ := by
    refine eventually_all.2
      fun l ↦ eventually_all.2 fun m ↦ eventually_all.2 fun i ↦ eventually_all.2 fun j ↦ ?_
    by_cases hf : Far N l i m j
    · have h2 := H1 ⟨((l, m), (i, j)), hf⟩
      have h3 :
          ∀ᶠ P' in 𝓝 P, c₁ / 2 < ⟪sp P' t m j - sp P' t l i, sp P' t m j - sp P' t l (i + 1)⟫ :=
        (((hcs m j).sub (hcs l i)).inner ((hcs m j).sub (hcs l (i + 1)))).continuousAt.eventually
          (lt_mem_nhds (lt_of_lt_of_le (half_lt_self h1) h2))
      exact h3.mono fun x hx _ ↦ hx.le
    · exact Eventually.of_forall fun x h ↦ absurd h hf
  -- condition (b)
  obtain ⟨r, hr⟩ : ∃ r, r = ‖P‖ + 1 := ⟨_, rfl⟩
  set g : (Fin 4 → SI N) → (Fin 3 → ℝ²) → ℝ² → ℝ := fun j P z ↦
    ∑ a, |dist z (st P t (j a)) ^ 2 - dist z (st P t (j 0)) ^ 2| with hg
  have hgc : ∀ j, Continuous fun q : (Fin 3 → ℝ²) × ℝ² ↦ g j q.1 q.2 := fun j ↦ by
    have h2 : ∀ a, Continuous fun q : (Fin 3 → ℝ²) × ℝ² ↦ dist q.2 (st q.1 t (j a)) := fun a ↦
      continuous_snd.dist ((hcs _ _).comp continuous_fst)
    exact continuous_finsetSum _ fun a _ ↦ (((h2 a).pow 2).sub ((h2 0).pow 2)).abs
  have hK : IsCompact (closedBall (0 : ℝ²) r) := isCompact_closedBall _ _
  have hKn : (closedBall (0 : ℝ²) r).Nonempty := ⟨0, mem_closedBall_self (by rw [hr]; positivity)⟩
  have h4 : ∀ j : {j : Fin 4 → SI N // Function.Injective j}, ∃ c, 0 < c ∧
      ∀ z ∈ closedBall (0 : ℝ²) r, c ≤ g j P z := fun j ↦ by
    obtain ⟨z₀, -, hz₀⟩ := hK.exists_isMinOn hKn
      ((hgc j).comp (continuous_const.prodMk continuous_id)).continuousOn
    refine ⟨g j P z₀, ?_, fun z hz ↦ hz₀ hz⟩
    refine lt_of_le_of_ne (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)
      fun h ↦ hb j j.2 ⟨z₀, fun a ↦ ?_⟩
    have h5 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ abs_nonneg _).1 h.symm a (Finset.mem_univ a)
    exact (pow_left_inj₀ dist_nonneg dist_nonneg two_ne_zero).1 (sub_eq_zero.1 (abs_eq_zero.1 h5))
  choose f hf0 hf using h4
  obtain ⟨c₂, h2, H2⟩ := exists_le_finite hf0
  have E2 : ∀ᶠ P' in 𝓝 P, ∀ j : {j : Fin 4 → SI N // Function.Injective j},
      ∀ z ∈ closedBall (0 : ℝ²) r, c₂ / 2 < g j P' z := by
    refine eventually_all.2 fun j ↦ hK.eventually_forall_of_forall_eventually fun z hz ↦ ?_
    have h3 : c₂ / 2 < g j P z := by linarith [H2 j, hf j z hz]
    exact (hgc j).continuousAt.eventually (lt_mem_nhds h3)
  have E3 : ∀ᶠ P' in 𝓝 P, ‖P'‖ < r :=
    continuous_norm.continuousAt.eventually (gt_mem_nhds (by rw [hr]; linarith))
  refine ⟨min (c₁ / 2) (c₂ / 8), by positivity, ?_⟩
  filter_upwards [E1, E2, E3] with P' e1 e2 e3
  refine ⟨fun l m i j h ↦ (min_le_left _ _).trans (e1 l m i j h), fun j hj z hz ↦ ?_⟩
  have hz' : z ∈ closedBall (0 : ℝ²) r := by
    refine convexHull_min ?_ (convex_closedBall _ _) hz
    rintro _ ⟨i, rfl⟩
    rw [mem_closedBall_zero_iff]
    exact (norm_le_pi_norm P' i).trans e3.le
  by_contra! h
  have h5 := e2 ⟨j, hj⟩ z hz'
  have h6 : g j P' z ≤ ∑ _a : Fin 4, c₂ / 8 :=
    Finset.sum_le_sum fun a _ ↦ (h a).le.trans (min_le_right _ _)
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h6
  norm_num at h6
  linarith

end Confinement
