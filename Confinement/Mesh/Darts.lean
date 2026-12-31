/-
Copyright (c) 2026 Sergio Conti, Francesco Maggi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sergio Conti, Francesco Maggi
-/
import Confinement.Mesh.Cyclic
import Confinement.Mesh.Frame

/-!
# The equations for the junctions

[CM], Section 4.5, the bounded right inverse and the solution of the equations. The second
triangulation is described by its darts. A dart is an edge with an orientation, from the site `i` to
the site `j`, together with the triangle on its left. There are two operations. `next` is the next
dart in the same triangle, from `j` to `k`, and `opp` is the same edge with the other orientation
and the other triangle. Then `ρ = opp ∘ next ∘ next` is the next dart which starts in the same site.
The triangles are the orbits of `next`, the edges those of `opp`, the sites those of `ρ`.

The unknowns are functions on the darts: the displacement `P` of the junction, the position `m` of
the cut, in units of the vector `d` of the edge, and the rotation `s` of the first site.
-/

open Set
open scoped RealInnerProductSpace

namespace Confinement

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)

open GFrame (J inner_two)

/-- The darts of a triangulation, with the geometric data which enter in the equations: the vector
`d` of the edge, the product `Y` of its length and the height of the circumcenter, and the unit of
length `L`. -/
structure Darts (H I : Type*) (K : ℝ) (n : ℕ) where
  next : Equiv.Perm H
  opp : Equiv.Perm H
  /-- the first site -/
  σ : H → I
  next_three : ∀ h, next (next (next h)) = h
  opp_two : ∀ h, opp (opp h) = h
  site : ∀ h, σ (opp (next (next h))) = σ h
  finite : ∀ i, Finite {h // σ h = i}
  card : ∀ i, Nat.card {h // σ h = i} ≤ n
  orbit : ∀ h h', σ h = σ h' → ∃ k : ℕ, ((next.trans (next.trans opp)) ^ k) h = h'
  d : H → ℝ²
  Y : H → ℝ
  L : H → ℝ
  one_le : 1 ≤ K
  L_pos : ∀ h, 0 < L h
  L_next : ∀ h, L (next h) = L h
  L_opp : ∀ h, L (opp h) ≤ K * L h
  d_sum : ∀ h, d h + d (next h) + d (next (next h)) = 0
  d_opp : ∀ h, d (opp h) = -d h
  d_le : ∀ h, ‖d h‖ ≤ L h
  area : ∀ h, L h ^ 2 ≤ K * ⟪J (d h), d (next h)⟫
  Y_opp : ∀ h, L h ^ 2 ≤ K * (Y h + Y (opp h))
  Y_le : ∀ h, |Y h| ≤ L h ^ 2

namespace Darts

variable {H I : Type*} {K : ℝ} {n : ℕ} (Q : Darts H I K n)

/-- The next dart which starts in the same site. -/
def ρ : Equiv.Perm H := Q.next.trans (Q.next.trans Q.opp)

lemma ρ_apply (h : H) : Q.ρ h = Q.opp (Q.next (Q.next h)) := rfl

/-- `next ∘ opp` is the inverse of `ρ`. -/
lemma ρ_next_opp (h : H) : Q.ρ (Q.next (Q.opp h)) = h := by
  rw [ρ_apply, Q.next_three, Q.opp_two]

lemma σ_ρ (h : H) : Q.σ (Q.ρ h) = Q.σ h := Q.site h

noncomputable instance (i : I) : Fintype {h // Q.σ h = i} := @Fintype.ofFinite _ (Q.finite i)

lemma card_le (i : I) : (Fintype.card {h // Q.σ h = i} : ℝ) ≤ n := by
  have h := Q.card i
  rw [Nat.card_eq_fintype_card] at h
  exact_mod_cast h

/-- The rotation around a site. -/
def rot (i : I) : Equiv.Perm {h // Q.σ h = i} := Q.ρ.subtypePerm fun h ↦ by rw [σ_ρ]

lemma rot_apply (i : I) (h : {h // Q.σ h = i}) : (Q.rot i h).1 = Q.ρ h.1 := rfl

lemma rot_pow (i : I) (h : {h // Q.σ h = i}) (k : ℕ) : ((Q.rot i ^ k) h).1 = (Q.ρ ^ k) h.1 := by
  induction k with | zero => rfl | succ k ih =>
    rw [pow_succ', pow_succ', Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, rot_apply, ih]

lemma oneOrbit (i : I) : OneOrbit (Q.rot i) := by
  classical
  intro a b
  obtain ⟨k, hk⟩ := Q.orbit a.1 b.1 (a.2.trans b.2.symm)
  have h1 : (Q.rot i ^ k) a = b := Subtype.ext ((Q.rot_pow i a k).trans hk)
  have h2 : (Q.rot i).SameCycle a b := ⟨k, by exact_mod_cast h1⟩
  rcases eq_or_ne a b with rfl | hab
  · exact ⟨0, Fintype.card_pos_iff.2 ⟨a⟩, rfl⟩
  obtain ⟨m, hm, he⟩ := h2.exists_pow_eq_of_mem_support
    (Equiv.Perm.mem_support.2 fun e ↦ hab (h2.eq_of_left e))
  exact ⟨m, hm.trans_le (Finset.card_le_univ _), he⟩

/-- The units of length at one site are comparable. -/
lemma L_site {h h' : H} (hs : Q.σ h = Q.σ h') : Q.L h' ≤ K ^ n * Q.L h := by
  have hK := Q.one_le
  have key : ∀ k h, Q.L ((Q.ρ ^ k) h) ≤ K ^ k * Q.L h := fun k h ↦ by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ', Equiv.Perm.mul_apply, ρ_apply]
      refine (Q.L_opp _).trans ?_
      rw [Q.L_next, Q.L_next, pow_succ', mul_assoc]
      gcongr
  obtain ⟨k, hk, he⟩ := Q.oneOrbit (Q.σ h) ⟨h, rfl⟩ ⟨h', hs.symm⟩
  have h1 : (Q.ρ ^ k) h = h' := by
    rw [← Q.rot_pow (Q.σ h) ⟨h, rfl⟩ k, he]
  have h2 : (k : ℝ) ≤ n := le_trans (by exact_mod_cast hk.le) (Q.card_le (Q.σ h))
  have h3 : k ≤ n := by exact_mod_cast h2
  rw [← h1]
  have := Q.L_pos h
  exact (key k h).trans (by gcongr)

/-- Half of the product of the length of the edge and of the length of the dual edge. -/
noncomputable def A (h : H) : ℝ := (Q.Y h + Q.Y (Q.opp h)) / 2

/-- **The solution around the sites.** `v h` is the value at the site `σ h` for the triangle of `h`,
and `s` is the rotation. -/
structure Sol (g v s : H → ℝ) : Prop where
  diff : ∀ h, v (Q.ρ h) - v h = g (Q.ρ h) / 2 + Q.A (Q.ρ h) * s h
  sum : ∀ i, ∑ h : {h // Q.σ h = i}, v h.1 = 0
  const : ∀ h h', Q.σ h = Q.σ h' → s h = s h'

variable {Q}

lemma sum_ρ (i : I) (f : H → ℝ) :
    ∑ h : {h // Q.σ h = i}, f (Q.ρ h.1) = ∑ h : {h // Q.σ h = i}, f h.1 :=
  Equiv.sum_comp (Q.rot i) fun h ↦ f h.1

lemma A_pos (h : H) : 0 < Q.A h := by
  have h1 := Q.Y_opp h
  have h2 := Q.L_pos h
  have h3 : 0 < K := zero_lt_one.trans_le Q.one_le
  have h4 : 0 < K * (Q.Y h + Q.Y (Q.opp h)) := lt_of_lt_of_le (by positivity) h1
  have := (mul_pos_iff_of_pos_left h3).1 h4
  rw [A]
  positivity

lemma sumA_pos (h : H) : 0 < ∑ h' : {h' // Q.σ h' = Q.σ h}, Q.A h'.1 :=
  Finset.sum_pos (fun _ _ ↦ A_pos _) ⟨⟨h, rfl⟩, Finset.mem_univ _⟩

lemma Sol.s_eq {g v s : H → ℝ} (S : Q.Sol g v s) (h : H) : s h *
    ∑ h' : {h' // Q.σ h' = Q.σ h}, Q.A h'.1 = -(∑ h' : {h' // Q.σ h' = Q.σ h}, g h'.1 / 2) := by
  have h1 : ∑ h' : {h' // Q.σ h' = Q.σ h}, (v (Q.ρ h'.1) - v h'.1) = 0 := by
    rw [Finset.sum_sub_distrib, sum_ρ _ v, sub_self]
  have h2 : ∑ h' : {h' // Q.σ h' = Q.σ h}, (v (Q.ρ h'.1) - v h'.1) =
      ∑ h' : {h' // Q.σ h' = Q.σ h}, (g (Q.ρ h'.1) / 2 + Q.A (Q.ρ h'.1) * s h) :=
    Finset.sum_congr rfl fun h' _ ↦ by rw [S.diff, S.const h'.1 h h'.2]
  rw [h1, Finset.sum_add_distrib, ← Finset.sum_mul, sum_ρ _ (fun h ↦ g h / 2), sum_ρ _ Q.A] at h2
  linarith

/-- The constant in the bounds. -/
noncomputable def cst (K : ℝ) (n : ℕ) : ℝ := (n + 1) * (1 + n * K ^ (2 * n + 1)) * K ^ (2 * n)

lemma sq_site {h h' : H} (hs : Q.σ h = Q.σ h') : Q.L h' ^ 2 ≤ K ^ (2 * n) * Q.L h ^ 2 := by
  have h1 := pow_le_pow_left₀ (Q.L_pos h').le (Q.L_site hs) 2
  rwa [mul_pow, ← pow_mul, mul_comm n 2] at h1

lemma Sol.bound {g v s : H → ℝ} (S : Q.Sol g v s) {r : ℝ}
    (hr : 0 ≤ r) (hg : ∀ h, |g h| ≤ r * Q.L h ^ 2) (h : H) :
    |s h| ≤ n * K ^ (2 * n + 1) * r ∧ |v h| ≤ cst K n * r * Q.L h ^ 2 := by
  have hK := Q.one_le
  have hK0 : 0 < K := zero_lt_one.trans_le hK
  have hL := Q.L_pos h
  have hs : ∀ h, |s h| ≤ n * K ^ (2 * n + 1) * r := fun h ↦ by
    have hL := Q.L_pos h
    have h1 := S.s_eq h
    have h2 : Q.L h ^ 2 / (2 * K) ≤ ∑ h' : {h' // Q.σ h' = Q.σ h}, Q.A h'.1 := by
      refine le_trans ?_ (Finset.single_le_sum (f := fun h' : {h' // Q.σ h' = Q.σ h} ↦ Q.A h'.1)
        (fun _ _ ↦ (A_pos _).le) (Finset.mem_univ ⟨h, rfl⟩))
      have h3 := Q.Y_opp h
      dsimp only
      rw [A, div_le_div_iff₀ (by positivity) two_pos]
      linarith
    have h3 :
        |∑ h' : {h' // Q.σ h' = Q.σ h}, g h'.1 / 2| ≤ n * (r * (K ^ (2 * n) * Q.L h ^ 2) / 2) := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum
        (g := fun _ ↦ r * (K ^ (2 * n) * Q.L h ^ 2) / 2) fun h' _ ↦ ?_).trans ?_)
      · rw [abs_div, abs_two]
        have := (hg h'.1).trans (mul_le_mul_of_nonneg_left (sq_site h'.2.symm) hr)
        linarith
      · rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
        exact mul_le_mul_of_nonneg_right (Q.card_le _) (by positivity)
    have h4 : |s h| * (Q.L h ^ 2 / (2 * K)) ≤ n * (r * (K ^ (2 * n) * Q.L h ^ 2) / 2) := by
      refine le_trans ?_ h3
      rw [← abs_neg (∑ h' : {h' // Q.σ h' = Q.σ h}, g h'.1 / 2), ← h1, abs_mul,
        abs_of_pos (sumA_pos h)]
      gcongr
    have h5 : 0 < Q.L h ^ 2 / (2 * K) := by positivity
    refine le_of_mul_le_mul_right (h4.trans (le_of_eq ?_)) h5
    rw [pow_succ]
    field_simp
    ring
  refine ⟨hs h, ?_⟩
  -- the bound for `v`
  obtain ⟨M, hM⟩ : ∃ M, M = (1 + n * K ^ (2 * n + 1)) * r * (K ^ (2 * n) * Q.L h ^ 2) := ⟨_, rfl⟩
  have hM0 : 0 ≤ M := by
    rw [hM]
    positivity
  have h1 := cyc_bound (Q.oneOrbit (Q.σ h)) (v := fun h' ↦ v h'.1) (g := fun h' ↦
      g (Q.ρ h'.1) / 2 + Q.A (Q.ρ h'.1) * s h'.1) (fun h' ↦ S.diff h'.1) (S.sum _) hM0 (fun h' ↦ by
      have e : Q.σ h = Q.σ (Q.ρ h'.1) := by rw [σ_ρ, h'.2]
      have b1 := sq_site e
      have b2 := hg (Q.ρ h'.1)
      have b3 := hs h'.1
      have b4 : Q.A (Q.ρ h'.1) ≤ K ^ (2 * n) * Q.L h ^ 2 := by
        have e' : Q.A (Q.ρ h'.1) = Q.A (Q.ρ h'.1) := rfl
        have c1 := (abs_le.1 (Q.Y_le (Q.ρ h'.1))).2
        have c2 := (abs_le.1 (Q.Y_le (Q.opp (Q.ρ h'.1)))).2
        -- the opposite dart belongs to another site, but its triangle is the one of `h'`
        have c3 : Q.L (Q.opp (Q.ρ h'.1)) = Q.L h'.1 := by
          rw [ρ_apply, Q.opp_two, Q.L_next, Q.L_next]
        rw [c3] at c2
        have c4 := sq_site h'.2.symm
        rw [A]
        linarith
      have b5 := A_pos (Q := Q) (Q.ρ h'.1)
      have b6 : |g (Q.ρ h'.1)| ≤ r * (K ^ (2 * n) * Q.L h ^ 2) := b2.trans (by gcongr)
      refine (abs_add_le _ _).trans ?_
      rw [abs_div, abs_two, abs_mul, abs_of_pos b5]
      have b7 :
          Q.A (Q.ρ h'.1) * |s h'.1| ≤ K ^ (2 * n) * Q.L h ^ 2 * (n * K ^ (2 * n + 1) * r) := by
        gcongr
      have b8 := abs_nonneg (g (Q.ρ h'.1))
      rw [hM]
      linarith) ⟨h, rfl⟩
  refine h1.trans ?_
  have h2 := Q.card_le (Q.σ h)
  calc _ ≤ ((n : ℝ) + 1) * M := by gcongr; linarith
    _ = _ := by
      rw [hM, cst]
      ring

lemma Sol.sub {g v s g' v' s' : H → ℝ} (S : Q.Sol g v s) (S' : Q.Sol g' v' s') :
    Q.Sol (fun h ↦ g h - g' h) (fun h ↦ v h - v' h) fun h ↦ s h - s' h := by
  refine ⟨fun h ↦ ?_, fun i ↦ ?_, fun h h' e ↦ ?_⟩
  · linear_combination S.diff h - S'.diff h
  · rw [Finset.sum_sub_distrib, S.sum, S'.sum, sub_zero]
  · rw [S.const h h' e, S'.const h h' e]

lemma Sol.unique {g v s v' s' : H → ℝ} (S : Q.Sol g v s)
    (S' : Q.Sol g v' s') : v = v' ∧ s = s' := by
  have h := fun h ↦ (S.sub S').bound le_rfl (fun h ↦ by simp) h
  constructor <;> funext x
  · have := (h x).2
    rw [mul_zero, zero_mul] at this
    exact sub_eq_zero.1 (abs_nonpos_iff.1 this)
  · have := (h x).1
    rw [mul_zero] at this
    exact sub_eq_zero.1 (abs_nonpos_iff.1 this)

variable (Q) in
/-- **Existence.** -/
theorem sol_exists (g : H → ℝ) : ∃ v s, Q.Sol g v s := by
  let S : I → ℝ :=
    fun i ↦ -(∑ h' : {h' // Q.σ h' = i}, g h'.1 / 2) / ∑ h' : {h' // Q.σ h' = i}, Q.A h'.1
  have key : ∀ i, ∃ v : {h // Q.σ h = i} → ℝ,
      (∀ h, v (Q.rot i h) - v h = g (Q.ρ h.1) / 2 + Q.A (Q.ρ h.1) * S i) ∧ ∑ h, v h = 0 :=
    fun i ↦ by
    refine cyc_exists (Q.oneOrbit i) ?_
    rw [Finset.sum_add_distrib, ← Finset.sum_mul, sum_ρ _ (fun h ↦ g h / 2), sum_ρ _ Q.A]
    rcases isEmpty_or_nonempty {h // Q.σ h = i} with h0 | ⟨⟨h, hh⟩⟩
    · simp
    · subst hh
      have := (sumA_pos (Q := Q) h).ne'
      simp only [S]
      field_simp
      ring
  choose v hv hv0 using key
  have e : ∀ i (h : {h // Q.σ h = i}), v (Q.σ h.1) ⟨h.1, rfl⟩ = v i h := by
    rintro i ⟨h, rfl⟩
    rfl
  refine ⟨fun h ↦ v (Q.σ h) ⟨h, rfl⟩, fun h ↦ S (Q.σ h), fun h ↦ ?_, fun i ↦ ?_, fun h h' e ↦ by
    rw [e]⟩
  · have h1 := hv (Q.σ h) ⟨h, rfl⟩
    rw [← e (Q.σ h) (Q.rot (Q.σ h) ⟨h, rfl⟩)] at h1
    exact h1
  · rw [← hv0 i]
    exact Finset.sum_congr rfl fun h _ ↦ e i h

/-! ### The displacements -/

/-- Twice the area of the triangle. -/
noncomputable def ar (Q : Darts H I K n) (h : H) : ℝ := ⟪J (Q.d h), Q.d (Q.next h)⟫

lemma ar_pos (h : H) : 0 < Q.ar h := by
  have h1 := Q.area h
  have h2 := Q.L_pos h
  have h3 : 0 < K := zero_lt_one.trans_le Q.one_le
  have h4 : 0 < K * ⟪J (Q.d h), Q.d (Q.next h)⟫ := lt_of_lt_of_le (by positivity) h1
  exact (mul_pos_iff_of_pos_left h3).1 h4

/-- The contribution of the site `σ h` to the displacement of the junction. -/
noncomputable def pi (Q : Darts H I K n) (v : H → ℝ) (h : H) : ℝ² :=
  (-(v h / Q.ar h)) • J (Q.d (Q.next h))

/-- The products with the three edges of the triangle. -/
lemma inner_pi (v : H → ℝ) (h : H) : ⟪Q.d h, Q.pi v h⟫ = v h ∧ ⟪Q.d (Q.next h), Q.pi v h⟫ = 0 ∧
    ⟪Q.d (Q.next (Q.next h)), Q.pi v h⟫ = -v h := by
  have ha := (ar_pos (Q := Q) h).ne'
  have h3 := Q.d_sum h
  have e : Q.d (Q.next (Q.next h)) = -Q.d h - Q.d (Q.next h) := by
    rw [← sub_eq_zero, ← h3]
    abel
  have a1 : ⟪Q.d h, J (Q.d (Q.next h))⟫ = -Q.ar h := by
    simp only [ar, inner_two, J]
    simp
  have a2 : ⟪Q.d (Q.next h), J (Q.d (Q.next h))⟫ = 0 := by
    simp only [inner_two, J]
    simp
    ring
  rw [e, pi]
  refine ⟨?_, ?_, ?_⟩
  · rw [real_inner_smul_right, a1]
    field_simp
  · rw [real_inner_smul_right, a2, mul_zero]
  · rw [real_inner_smul_right, inner_sub_left, inner_neg_left, a1, a2]
    field_simp
    ring

/-- The displacement of the junction. -/
noncomputable def disp (Q : Darts H I K n) (v : H → ℝ) (h : H) : ℝ² :=
  Q.pi v h + Q.pi v (Q.next h) + Q.pi v (Q.next (Q.next h))

lemma disp_next (v : H → ℝ) (h : H) : Q.disp v (Q.next h) = Q.disp v h := by
  rw [disp, disp, Q.next_three]
  abel

lemma inner_disp (v : H → ℝ) (h : H) : ⟪Q.d h, Q.disp v h⟫ = v h - v (Q.next h) := by
  have h1 := (inner_pi (Q := Q) v h).1
  have h2 := (inner_pi (Q := Q) v (Q.next h)).2.2
  have h3 := (inner_pi (Q := Q) v (Q.next (Q.next h))).2.1
  rw [Q.next_three] at h2 h3
  rw [disp, inner_add_right, inner_add_right, h1, h2, h3]
  ring

lemma norm_J (z : ℝ²) : ‖J z‖ = ‖z‖ := by
  rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq, Fin.sum_univ_two, Fin.sum_univ_two]
  congr 1
  change ‖-z 1‖ ^ 2 + ‖z 0‖ ^ 2 = _
  rw [norm_neg, add_comm]

lemma norm_disp {v : H → ℝ} {c : ℝ} (hc : 0 ≤ c) (hv : ∀ h, |v h| ≤ c * Q.L h ^ 2) (h : H) :
    ‖Q.disp v h‖ ≤ 3 * K * c * Q.L h := by
  have hK : 0 < K := zero_lt_one.trans_le Q.one_le
  have key : ∀ h, ‖Q.pi v h‖ ≤ K * c * Q.L h := fun h ↦ by
    have hL := Q.L_pos h
    have ha := ar_pos (Q := Q) h
    have h1 : Q.L h ^ 2 ≤ K * Q.ar h := Q.area h
    have h2 := Q.d_le (Q.next h)
    rw [Q.L_next] at h2
    rw [pi, norm_smul, norm_neg, norm_div, norm_J, Real.norm_eq_abs, Real.norm_of_nonneg ha.le]
    have h3 : |v h| / Q.ar h ≤ K * c := by
      rw [div_le_iff₀ ha]
      calc |v h| ≤ c * Q.L h ^ 2 := hv h
        _ ≤ c * (K * Q.ar h) := by gcongr
        _ = _ := by ring
    gcongr
  have a1 := key h
  have a2 := key (Q.next h)
  have a3 := key (Q.next (Q.next h))
  rw [Q.L_next] at a2
  rw [Q.L_next, Q.L_next] at a3
  have b1 := norm_add_le (Q.pi v h + Q.pi v (Q.next h)) (Q.pi v (Q.next (Q.next h)))
  have b2 := norm_add_le (Q.pi v h) (Q.pi v (Q.next h))
  rw [disp]
  linarith

/-! ### The solution of the equations -/

/-- The position of the cut, from the linear equation with right-hand side `b`. -/
noncomputable def cut (Q : Darts H I K n) (b v s : H → ℝ) (h : H) : ℝ :=
  (⟪Q.d h, Q.disp v h⟫ - (s h + s (Q.next h)) / 2 * Q.Y h - b h) / ‖Q.d h‖ ^ 2

lemma d_ge (h : H) : Q.L h ≤ K * ‖Q.d h‖ := by
  have hL := Q.L_pos h
  have hK : 0 < K := zero_lt_one.trans_le Q.one_le
  have h1 := Q.area h
  have h2 := real_inner_le_norm (J (Q.d h)) (Q.d (Q.next h))
  have h3 := Q.d_le (Q.next h)
  rw [Q.L_next] at h3
  rw [norm_J] at h2
  refine le_of_mul_le_mul_right ?_ hL
  calc Q.L h * Q.L h = Q.L h ^ 2 := (sq _).symm
    _ ≤ K * (‖Q.d h‖ * ‖Q.d (Q.next h)‖) := h1.trans (by gcongr)
    _ ≤ K * (‖Q.d h‖ * Q.L h) := by gcongr
    _ = _ := by ring

lemma d_pos (h : H) : 0 < ‖Q.d h‖ := by
  have h1 := d_ge (Q := Q) h
  have hK : 0 < K := zero_lt_one.trans_le Q.one_le
  exact (mul_pos_iff_of_pos_left hK).1 (lt_of_lt_of_le (Q.L_pos h) h1)

lemma cut_eq (b v s : H → ℝ) (h : H) :
    ⟪Q.d h, Q.disp v h⟫ - Q.cut b v s h * ‖Q.d h‖ ^ 2 - (s h + s (Q.next h)) / 2 * Q.Y h = b h := by
  have := (d_pos (Q := Q) h).ne'
  rw [cut]
  field_simp
  ring

/-- **The two equations of an edge give the same cut.** -/
lemma cut_opp {b v s : H → ℝ} (S : Q.Sol (fun h ↦ b h + b (Q.opp h)) v s) (h : H) :
    Q.cut b v s (Q.opp h) = -Q.cut b v s h := by
  have e1 := S.diff (Q.next (Q.opp h))
  have e2 := S.diff (Q.next h)
  have r1 := Q.ρ_next_opp h
  have r2 := Q.ρ_next_opp (Q.opp h)
  rw [Q.opp_two] at r2
  have s1 : s (Q.next (Q.opp h)) = s h := S.const _ _ (by rw [← σ_ρ, r1])
  have s2 : s (Q.next h) = s (Q.opp h) := S.const _ _ (by rw [← σ_ρ, r2])
  rw [r1] at e1
  rw [r2] at e2
  rw [Q.opp_two] at e2
  have a1 : Q.A (Q.opp h) = Q.A h := by rw [A, A, Q.opp_two, add_comm]
  have a2 : Q.A h = (Q.Y h + Q.Y (Q.opp h)) / 2 := rfl
  rw [a1] at e2
  rw [cut, cut, inner_disp, inner_disp, Q.d_opp, norm_neg, ← neg_div]
  congr 1
  rw [s1, ← s2]
  rw [s1] at e1
  rw [a2] at e1 e2
  linear_combination e1 + e2

/-- The constant of the right inverse. -/
noncomputable def Cinv (K : ℝ) (n : ℕ) : ℝ :=
  K ^ 2 * (3 * K * (cst K n * (2 * K ^ 2)) + n * K ^ (2 * n + 1) * (2 * K ^ 2) + 1)

lemma cst_nonneg {K : ℝ} (hK : 1 ≤ K) (n : ℕ) : 0 ≤ cst K n := by
  have : 0 < K := zero_lt_one.trans_le hK
  rw [cst]
  positivity

lemma Cinv_pos {K : ℝ} (hK : 1 ≤ K) (n : ℕ) : 0 < Cinv K n := by
  have : 0 < K := zero_lt_one.trans_le hK
  have := cst_nonneg hK n
  rw [Cinv]
  positivity

/-- **The right inverse is bounded** in the supremum norm. -/
theorem inv_bound {b v s : H → ℝ} (S : Q.Sol (fun h ↦ b h + b (Q.opp h)) v s) {r : ℝ} (hr : 0 ≤ r)
    (hb : ∀ h, |b h| ≤ r * Q.L h ^ 2) (h : H) : ‖Q.disp v h‖ ≤ Cinv K n * r * Q.L h ∧
    |Q.cut b v s h| ≤ Cinv K n * r ∧ |s h| ≤ Cinv K n * r := by
  have hK := Q.one_le
  have hK0 : 0 < K := zero_lt_one.trans_le hK
  have hc := cst_nonneg hK n
  have hK2 : 1 ≤ K ^ 2 := one_le_pow₀ hK
  have hg : ∀ h, |b h + b (Q.opp h)| ≤ 2 * K ^ 2 * r * Q.L h ^ 2 := fun h ↦ by
    have h1 := hb h
    have h2 := hb (Q.opp h)
    have h3 := pow_le_pow_left₀ (Q.L_pos _).le (Q.L_opp h) 2
    have h4 : r * Q.L (Q.opp h) ^ 2 ≤ r * (K * Q.L h) ^ 2 := by gcongr
    have h5 : 1 * (r * Q.L h ^ 2) ≤ K ^ 2 * (r * Q.L h ^ 2) := by gcongr
    refine (abs_add_le _ _).trans ?_
    rw [mul_pow] at h4
    linarith
  have hB := fun h ↦ S.bound (r := 2 * K ^ 2 * r) (by positivity) hg h
  obtain ⟨a, ha⟩ : ∃ a, a = 3 * K * (cst K n * (2 * K ^ 2)) := ⟨_, rfl⟩
  obtain ⟨c, hc'⟩ : ∃ c, c = n * K ^ (2 * n + 1) * (2 * K ^ 2) := ⟨_, rfl⟩
  have ha0 : 0 ≤ a := by
    rw [ha]
    positivity
  have hc0 : 0 ≤ c := by
    rw [hc']
    positivity
  have hC : Cinv K n = K ^ 2 * (a + c + 1) := by rw [Cinv, ha, hc']
  have hC1 : a + c + 1 ≤ Cinv K n := by
    rw [hC]
    exact le_mul_of_one_le_left (by positivity) hK2
  have hs : ∀ h, |s h| ≤ c * r := fun h ↦ (hB h).1.trans (le_of_eq (by rw [hc']; ring))
  have hP : ‖Q.disp v h‖ ≤ a * r * Q.L h := by
    refine (norm_disp (Q := Q) (c := cst K n * (2 * K ^ 2 * r)) (by positivity) (fun h ↦ (hB h).2)
        h).trans (le_of_eq ?_)
    rw [ha]
    ring
  have hL := Q.L_pos h
  refine ⟨hP.trans ?_, ?_, (hs h).trans ?_⟩
  · gcongr
    linarith
  · have hd := d_pos (Q := Q) h
    rw [cut, abs_div, abs_of_pos (by positivity : 0 < ‖Q.d h‖ ^ 2), div_le_iff₀ (by positivity)]
    have b1 : |⟪Q.d h, Q.disp v h⟫| ≤ a * r * Q.L h ^ 2 := by
      refine (abs_real_inner_le_norm _ _).trans ?_
      calc _ ≤ Q.L h * (a * r * Q.L h) := mul_le_mul (Q.d_le h) hP (norm_nonneg _) hL.le
        _ = _ := by ring
    have b2 : |(s h + s (Q.next h)) / 2 * Q.Y h| ≤ c * r * Q.L h ^ 2 := by
      rw [abs_mul]
      refine mul_le_mul ?_ (Q.Y_le h) (abs_nonneg _) (by positivity)
      rw [abs_div, abs_two]
      linarith [abs_add_le (s h) (s (Q.next h)), hs h, hs (Q.next h)]
    have b3 := hb h
    have b4 := abs_sub (⟪Q.d h, Q.disp v h⟫ - (s h + s (Q.next h)) / 2 * Q.Y h) (b h)
    have b5 := abs_sub ⟪Q.d h, Q.disp v h⟫ ((s h + s (Q.next h)) / 2 * Q.Y h)
    have b6 := pow_le_pow_left₀ hL.le (d_ge (Q := Q) h) 2
    calc _ ≤ (a + c + 1) * r * Q.L h ^ 2 := by linarith
      _ ≤ (a + c + 1) * r * (K * ‖Q.d h‖) ^ 2 := by gcongr
      _ = _ := by rw [hC]; ring
  · gcongr
    linarith

lemma disp_sub (v v' : H → ℝ) (h : H) :
    Q.disp (fun h ↦ v h - v' h) h = Q.disp v h - Q.disp v' h := by
  simp only [disp, pi, sub_div, neg_sub, sub_smul, neg_smul]
  abel

lemma cut_sub (b v s b' v' s' : H → ℝ) (h : H) : Q.cut (fun h ↦ b h - b' h) (fun h ↦ v h - v' h)
    (fun h ↦ s h - s' h) h = Q.cut b v s h - Q.cut b' v' s' h := by
  rw [cut, cut, cut, disp_sub, inner_sub_right, ← sub_div]
  congr 1
  ring

/-- A symmetry of the triangulation, for example a translation. -/
structure Symm (Q : Darts H I K n) (θ : Equiv.Perm H) : Prop where
  next : ∀ h, θ (Q.next h) = Q.next (θ h)
  opp : ∀ h, θ (Q.opp h) = Q.opp (θ h)
  site : ∀ h h', Q.σ (θ h) = Q.σ (θ h') ↔ Q.σ h = Q.σ h'
  d : ∀ h, Q.d (θ h) = Q.d h
  Y : ∀ h, Q.Y (θ h) = Q.Y h
  L : ∀ h, Q.L (θ h) = Q.L h

lemma Sol.symm {g v s : H → ℝ} (S : Q.Sol g v s) {θ : Equiv.Perm H} (hθ : Q.Symm θ) :
    Q.Sol (g ∘ θ) (v ∘ θ) (s ∘ θ) := by
  have hρ : ∀ h, θ (Q.ρ h) = Q.ρ (θ h) := fun h ↦ by rw [ρ_apply, ρ_apply, hθ.opp, hθ.next, hθ.next]
  refine ⟨fun h ↦ ?_, fun i ↦ ?_, fun h h' e ↦ S.const _ _ ((hθ.site h h').2 e)⟩
  · have h1 := S.diff (θ h)
    have h2 : Q.A (θ (Q.ρ h)) = Q.A (Q.ρ h) := by rw [A, A, ← hθ.opp, hθ.Y, hθ.Y]
    rw [← hρ, h2] at h1
    exact h1
  · rcases isEmpty_or_nonempty {h // Q.σ h = i} with h0 | ⟨⟨a, rfl⟩⟩
    · simp
    · have h1 := S.sum (Q.σ (θ a))
      rw [← h1]
      exact Fintype.sum_equiv (θ.subtypeEquiv fun h ↦ (hθ.site h a).symm) _ _ fun _ ↦ rfl

/-- **[CM], Section 4.5, the solution of the equations.** The equations have the linear part of
(4.6) and small errors `E`, with a small Lipschitz constant. Then there is a small solution, which
has the symmetries of the equations. -/
theorem solve (E : H → ℝ² → ℝ → ℝ → ℝ → ℝ) {η c : ℝ} (hη : 0 ≤ η) (hc : c * Cinv K n ≤ 1 / 2)
    (h0 : ∀ h, |E h 0 0 0 0| ≤ η * Q.L h ^ 2)
    (hE : ∀ h r P m s t P' m' s' t', ‖P‖ ≤ 2 * Cinv K n * η * Q.L h → |m| ≤ 2 * Cinv K n * η →
    |s| ≤ 2 * Cinv K n * η → |t| ≤ 2 * Cinv K n * η → ‖P'‖ ≤ 2 * Cinv K n * η * Q.L h →
    |m'| ≤ 2 * Cinv K n * η → |s'| ≤ 2 * Cinv K n * η → |t'| ≤ 2 * Cinv K n * η →
    ‖P - P'‖ ≤ r * Q.L h → |m - m'| ≤ r → |s - s'| ≤ r → |t - t'| ≤ r →
    |E h P m s t - E h P' m' s' t'| ≤ c * r * Q.L h ^ 2) : ∃ (P : H → ℝ²) (m s : H → ℝ),
    (∀ h, P (Q.next h) = P h) ∧ (∀ h, m (Q.opp h) = -m h) ∧ (∀ h h', Q.σ h = Q.σ h' → s h = s h') ∧
    (∀ h, ‖P h‖ ≤ 2 * Cinv K n * η * Q.L h ∧ |m h| ≤ 2 * Cinv K n * η ∧ |s h| ≤ 2 * Cinv K n * η) ∧
    (∀ h, ⟪Q.d h, P h⟫ - m h * ‖Q.d h‖ ^ 2 - (s h + s (Q.next h)) / 2 * Q.Y h +
    E h (P h) (m h) (s h) (s (Q.next h)) = 0) ∧
    ∀ θ, Q.Symm θ → (∀ h, E (θ h) = E h) → ∀ h, P (θ h) = P h ∧ m (θ h) = m h ∧ s (θ h) = s h := by
  have hC := Cinv_pos Q.one_le n
  -- the solution of the linear equations with right-hand side `X L²`
  let b : (H → ℝ) → H → ℝ := fun X h ↦ X h * Q.L h ^ 2
  choose v s S using fun X : H → ℝ ↦ Q.sol_exists fun h ↦ b X h + b X (Q.opp h)
  let Φ : (H → ℝ) → H → ℝ := fun X h ↦
    -E h (Q.disp (v X) h) (Q.cut (b X) (v X) (s X) h) (s X h) (s X (Q.next h)) / Q.L h ^ 2
  have hbd : ∀ X r, 0 ≤ r → (∀ h, |X h| ≤ r) → ∀ h, ‖Q.disp (v X) h‖ ≤ Cinv K n * r * Q.L h ∧
      |Q.cut (b X) (v X) (s X) h| ≤ Cinv K n * r ∧ |s X h| ≤ Cinv K n * r := fun X r hr hX h ↦
    inv_bound (S X) hr (fun h ↦ by
      change |X h * Q.L h ^ 2| ≤ _
      rw [abs_mul, abs_of_nonneg (sq_nonneg (Q.L h))]
      exact mul_le_mul_of_nonneg_right (hX h) (sq_nonneg _)) h
  have hdf : ∀ X X' r, 0 ≤ r → (∀ h, |X h - X' h| ≤ r) → ∀ h,
      ‖Q.disp (v X) h - Q.disp (v X') h‖ ≤ Cinv K n * r * Q.L h ∧
      |Q.cut (b X) (v X) (s X) h - Q.cut (b X') (v X') (s X') h| ≤ Cinv K n * r ∧
      |s X h - s X' h| ≤ Cinv K n * r := fun X X' r hr hX h ↦ by
    have h1 := inv_bound (b := fun h ↦ b X h - b X' h) (v := fun h ↦ v X h - v X' h)
        (s := fun h ↦ s X h - s X' h) (by
        have := (S X).sub (S X')
        have e : (fun h ↦ b X h - b X' h + (b X (Q.opp h) - b X' (Q.opp h))) =
          fun h ↦ b X h + b X (Q.opp h) - (b X' h + b X' (Q.opp h)) := funext fun h ↦ by ring
        rw [e]
        exact this) hr (fun h ↦ by
        change |X h * Q.L h ^ 2 - X' h * Q.L h ^ 2| ≤ _
        rw [← sub_mul, abs_mul, abs_of_nonneg (sq_nonneg (Q.L h))]
        exact mul_le_mul_of_nonneg_right (hX h) (sq_nonneg _)) h
    rwa [disp_sub, cut_sub] at h1
  have e2 : Cinv K n * (2 * η) = 2 * Cinv K n * η := by ring
  have hLip : ∀ X X' r, (∀ h, |X h| ≤ 2 * η) → (∀ h, |X' h| ≤ 2 * η) → (∀ h, |X h - X' h| ≤ r) →
      ∀ h, |Φ X h - Φ X' h| ≤ r / 2 := fun X X' r hX hX' hr h ↦ by
    have hr0 : 0 ≤ r := (abs_nonneg _).trans (hr h)
    have hL : 0 < Q.L h ^ 2 := pow_pos (Q.L_pos h) 2
    have a1 := hbd X _ (by positivity) hX
    have a2 := hbd X' _ (by positivity) hX'
    have a3 := hdf X X' r hr0 hr
    rw [e2] at a1 a2
    have a4 := hE h (Cinv K n * r) _ _ _ _ _ _ _ _ (a1 h).1 (a1 h).2.1 (a1 h).2.2
        (a1 (Q.next h)).2.2 (a2 h).1 (a2 h).2.1 (a2 h).2.2 (a2 (Q.next h)).2.2 (a3 h).1 (a3 h).2.1
        (a3 h).2.2 (a3 (Q.next h)).2.2
    change |-_ / _ - -_ / _| ≤ _
    rw [← sub_div, abs_div, abs_of_pos hL, div_le_iff₀ hL, neg_sub_neg, abs_sub_comm]
    refine a4.trans ?_
    have : c * (Cinv K n * r) ≤ r / 2 := by
      calc _ = c * Cinv K n * r := by ring
        _ ≤ 1 / 2 * r := by gcongr
        _ = _ := by ring
    gcongr
  have hz : ∀ h, |Φ 0 h| ≤ η := fun h ↦ by
    have hL : 0 < Q.L h ^ 2 := pow_pos (Q.L_pos h) 2
    have a1 := hbd 0 0 le_rfl (fun h ↦ by simp)
    have z1 : ∀ h, s 0 h = 0 := fun h ↦ by simpa using (a1 h).2.2
    have z2 : Q.disp (v 0) h = 0 := by simpa using (a1 h).1
    have z3 : Q.cut (b 0) (v 0) (s 0) h = 0 := by simpa using (a1 h).2.1
    change |-E h (Q.disp (v 0) h) (Q.cut (b 0) (v 0) (s 0) h) (s 0 h) (s 0 (Q.next h)) /
      Q.L h ^ 2| ≤ _
    rw [z1, z1, z2, z3, abs_div, abs_neg, abs_of_pos hL, div_le_iff₀ hL]
    exact h0 h
  obtain ⟨X, hX, hfix, huniq⟩ := exists_fixed (R := 2 * η) (by positivity) Φ (fun X hX h ↦ by
    have a1 := hLip X 0 (2 * η) hX (fun h ↦ by simpa using hη) (fun h ↦ by simpa using hX h) h
    have a2 := hz h
    have a3 := abs_add_le (Φ X h - Φ 0 h) (Φ 0 h)
    rw [sub_add_cancel] at a3
    linarith) (fun X Y r hX hY hr ↦ hLip X Y r hX hY hr)
  have hB := hbd X _ (by positivity) hX
  rw [e2] at hB
  refine ⟨Q.disp (v X), Q.cut (b X) (v X) (s X), s X, disp_next _, cut_opp (S X), (S X).const,
    hB, fun h ↦ ?_, fun θ hθ hEθ h ↦ ?_⟩
  · have hL : Q.L h ^ 2 ≠ 0 := (pow_pos (Q.L_pos h) 2).ne'
    rw [cut_eq]
    have h1 := congrFun hfix h
    change -E h (Q.disp (v X) h) (Q.cut (b X) (v X) (s X) h) (s X h) (s X (Q.next h)) / Q.L h ^ 2 =
      X h at h1
    rw [div_eq_iff hL] at h1
    change X h * Q.L h ^ 2 + _ = 0
    linarith
  · -- the composition with the symmetry is a solution as well
    have hcomp : ∀ X, v (X ∘ θ) = v X ∘ θ ∧ s (X ∘ θ) = s X ∘ θ := fun X ↦ by
      refine (S (X ∘ θ)).unique ?_
      have h1 := (S X).symm hθ
      have e : ((fun h ↦ b X h + b X (Q.opp h)) ∘ θ) = fun h ↦ b (X ∘ θ) h + b (X ∘ θ) (Q.opp h) :=
        funext fun h ↦ by
          change X (θ h) * Q.L (θ h) ^ 2 + X (Q.opp (θ h)) * Q.L (Q.opp (θ h)) ^ 2 =
            X (θ h) * Q.L h ^ 2 + X (θ (Q.opp h)) * Q.L (Q.opp h) ^ 2
          rw [← hθ.opp, hθ.L, hθ.L]
      rwa [e] at h1
    have hdisp : ∀ X h, Q.disp (v (X ∘ θ)) h = Q.disp (v X) (θ h) := fun X h ↦ by
      have hp : ∀ h, Q.pi (v X ∘ θ) h = Q.pi (v X) (θ h) := fun h ↦ by
        rw [pi, pi, ar, ar, ← hθ.next, hθ.d, hθ.d]
        rfl
      rw [(hcomp X).1, disp, disp, hp, hp, hp, hθ.next, hθ.next, hθ.next]
    have hcut : ∀ X h,
        Q.cut (b (X ∘ θ)) (v (X ∘ θ)) (s (X ∘ θ)) h = Q.cut (b X) (v X) (s X) (θ h) := fun X h ↦ by
      rw [cut, cut, hdisp, (hcomp X).2, hθ.d, hθ.Y, ← hθ.next]
      change (_ - _ - X (θ h) * Q.L h ^ 2) / _ = (_ - _ - X (θ h) * Q.L (θ h) ^ 2) / _
      rw [hθ.L]
      rfl
    have hXθ : X ∘ θ = X := by
      refine huniq _ (fun h ↦ hX (θ h)) (funext fun h ↦ ?_)
      have h1 := congrFun hfix (θ h)
      change -E h _ (Q.cut (b (X ∘ θ)) (v (X ∘ θ)) (s (X ∘ θ)) h) _ _ / Q.L h ^ 2 = X (θ h)
      rw [hdisp, hcut, (hcomp X).2, ← hEθ h, ← hθ.L h]
      change -E (θ h) _ _ (s X (θ h)) (s X (θ (Q.next h))) / _ = _
      rw [hθ.next]
      exact h1
    have k1 := hdisp X h
    have k2 := hcut X h
    have k3 := congrFun (hcomp X).2 h
    rw [hXθ] at k1 k2 k3
    exact ⟨k1.symm, k2.symm, k3.symm⟩

end Darts

end Confinement
