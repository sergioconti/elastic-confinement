/-
Copyright (c) 2026 Sergio Conti, Francesco Maggi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sergio Conti, Francesco Maggi
-/
import Confinement.Junction.Triangle
import Confinement.Junction.Edge

/-!
# The two sides of an edge

[CM], Section 6.4. A dart `e` gives an orientation of an edge. The triangle of `e` is on the side
`ν = 1`, the one of the opposite dart on the side `ν = -1`. The slope of the given scalar on the
side `ν` is `slp + ν jmp J t`. For artificial edges `jmp = 0`. We define the gauge of the edge, and
the numbers of the edge, which are the coefficients of `nums`.
-/

open Set Metric
open scoped RealInnerProductSpace

namespace Confinement

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)

open GFrame (J inner_two)

/-- **An exact linear map** has the form `g ⊗ g` plus an infinitesimal rotation. -/
lemma exact_linear {A : ℝ² →L[ℝ] ℝ²} {g : ℝ²} (h : ∀ d, ⟪A d, d⟫ = ⟪g, d⟫ ^ 2) (d : ℝ²) :
    A d = ⟪g, d⟫ • g + (A (e 0) 1 - g 0 * g 1) • J d := by
  have hd : d = d 0 • e 0 + d 1 • e 1 := by
    ext i
    fin_cases i <;> simp [e]
  have h0 := h (e 0)
  have h1 := h (e 1)
  have h2 := h (e 0 + e 1)
  have e00 : (e 0 : ℝ²) 0 = 1 := by simp [e]
  have e01 : (e 0 : ℝ²) 1 = 0 := by simp [e]
  have e10 : (e 1 : ℝ²) 0 = 0 := by simp [e]
  have e11 : (e 1 : ℝ²) 1 = 1 := by simp [e]
  simp only [map_add, inner_two, PiLp.add_apply, e00, e01, e10, e11] at h0 h1 h2
  have hA : A d = d 0 • A (e 0) + d 1 • A (e 1) := by
    conv_lhs => rw [hd]
    rw [map_add, map_smul, map_smul]
  rw [hA]
  ext i
  simp only [inner_two, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  revert i
  refine Fin.forall_fin_two.2 ⟨?_, ?_⟩ <;> simp only [J, Matrix.cons_val_zero, Matrix.cons_val_one]
  · linear_combination d 0 * h0 + d 1 * (h2 - h0 - h1)
  · linear_combination d 1 * h1

namespace Dyadic.Dart

variable {δ Cδ a₀ κ K B : ℝ} {F : ℝ² → ℝ} {V : ℝ² → ℝ²} {R : Region} {N : ℕ} {x : Key × ℕ → ℝ}
  {Y : Coord R.β R.A a₀} {G : ℝ² → ℝ} {Z : ℝ² → ℝ²} {g : Fc R.β R.A a₀ → ℝ²}
  {A : Fc R.β R.A a₀ → ℝ² →L[ℝ] ℝ²}

/-- The infinitesimal rotation of the given vector in the triangle of the dart. -/
noncomputable def rot (g : Fc R.β R.A a₀ → ℝ²) (A : Fc R.β R.A a₀ → ℝ² →L[ℝ] ℝ²)
    (h : Dart N x Y) : ℝ := A h.q (e 0) 1 - g h.q 0 * g h.q 1

/-- The affine function which agrees with `Z` in the triangle of the dart. -/
noncomputable def valZ (V : ℝ² → ℝ²) (A : Fc R.β R.A a₀ → ℝ² →L[ℝ] ℝ²) (h : Dart N x Y)
    (O : ℝ²) : ℝ² := V (Y.S h.q 0) + A h.q (O - Y.S h.q 0)

lemma valZ_add (hA : ∀ q d, ⟪A q d, d⟫ = ⟪g q, d⟫ ^ 2) (h : Dart N x Y) (O z : ℝ²) :
    h.valZ V A (O + z) = h.valZ V A O + ⟪g h.q, z⟫ • g h.q + h.rot g A • J z := by
  rw [valZ, valZ, add_sub_right_comm, map_add, exact_linear (hA h.q) z, rot]
  module

/-- The direction of the edge. -/
noncomputable def dir (e : Dart N x Y) : ℝ² := ‖e.vec‖⁻¹ • e.vec

section

variable (M : MeshOK κ K N x Y)

/-- The mean value of the slopes on the two sides, half the jump, and the mean value of the
rotations. -/
noncomputable def slp (g : Fc R.β R.A a₀ → ℝ²) (e : Dart N x Y) : ℝ² :=
  (1 / 2 : ℝ) • (g e.q + g (e.op M).q)
noncomputable def jmp (g : Fc R.β R.A a₀ → ℝ²) (e : Dart N x Y) : ℝ :=
  ⟪J e.dir, g e.q - g (e.op M).q⟫ / 2
noncomputable def rtm (g : Fc R.β R.A a₀ → ℝ²) (A : Fc R.β R.A a₀ → ℝ² →L[ℝ] ℝ²)
    (e : Dart N x Y) : ℝ := (e.rot g A + (e.op M).rot g A) / 2

/-- The dart `h` belongs to the edge `e`, on the side `ν`. -/
def Side (e h : Dart N x Y) (ν : ℝ) : Prop := (ν = 1 ∧ h = e) ∨ (ν = -1 ∧ h = e.op M)

lemma Side.sq {e h : Dart N x Y} {ν : ℝ} (H : Side M e h ν) : ν ^ 2 = 1 := by
  rcases H with ⟨rfl, -⟩ | ⟨rfl, -⟩ <;> norm_num

include M in
lemma dir_spec (e : Dart N x Y) : 0 < ‖e.vec‖ ∧ ‖e.dir‖ = 1 ∧ ‖e.vec‖ • e.dir = e.vec := by
  have h := (e.len_vec M).1
  refine ⟨h, ?_, ?_⟩
  · rw [dir, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ h.ne']
  · rw [dir, smul_inv_smul₀ h.ne']

lemma vec_op (e : Dart N x Y) : (e.op M).vec = -e.vec := by
  rw [vec, vec, (e.op_spec M).1, (e.op_spec M).2.1, neg_sub]

/-- **The given pair on the two sides of an edge.** -/
theorem crease (S : ScalarOK B a₀ F R Y G g)
    (hZ : ∀ q, ∀ z ∈ tri (Y.S q), Z z = V (Y.S q 0) + A q (z - Y.S q 0))
    (hA : ∀ q d, ⟪A q d, d⟫ = ⟪g q, d⟫ ^ 2) {e h : Dart N x Y} {ν : ℝ} (H : Side M e h ν) :
    g h.q = slp M g e + (ν * jmp M g e) • J e.dir ∧ h.rot g A = rtm M g A e -
    ν * jmp M g e * ⟪slp M g e, e.dir⟫ ∧ (∀ m, h.val F g (e.cutPt m) = e.val F g (e.cutPt m)) ∧
    ∀ m, h.valZ V A (e.cutPt m) = e.valZ V A (e.cutPt m) := by
  obtain ⟨v0, v1, v2⟩ := e.dir_spec M
  obtain ⟨o1, o2, -⟩ := e.op_spec M
  -- the values at the two sites
  have g1 := (e.val_mem M S).1
  have g2 := (e.val_mem M S).2
  have g1' := ((e.op M).val_mem M S).2
  have g2' := ((e.op M).val_mem M S).1
  rw [o2] at g1'
  rw [o1] at g2'
  have z1 : e.valZ V A e.s₁ = Z e.s₁ := (hZ _ _ (mem_T₁ e M)).symm
  have z2 : e.valZ V A e.s₂ = Z e.s₂ := (hZ _ _ (mem_T₁ e.nxt M)).symm
  have z1' : (e.op M).valZ V A e.s₁ = Z e.s₁ := by
    have := (hZ _ _ (mem_T₁ (e.op M).nxt M)).symm
    change V _ + A (e.op M).q ((e.op M).s₂ - _) = Z (e.op M).s₂ at this
    rwa [o2] at this
  have z2' : (e.op M).valZ V A e.s₂ = Z e.s₂ := by
    have := (hZ _ _ (mem_T₁ (e.op M) M)).symm
    rwa [o1] at this
  have s2 : e.s₂ = e.s₁ + e.vec := by rw [vec]; abel
  have i1 : ⟪g e.q, e.vec⟫ = ⟪g (e.op M).q, e.vec⟫ := by
    have h1 := e.val_add (F := F) (g := g) e.s₁ e.vec
    have h2 := (e.op M).val_add (F := F) (g := g) e.s₁ e.vec
    rw [← s2] at h1 h2
    linarith
  have i2 : ⟪g e.q, e.vec⟫ • g e.q + e.rot g A • J e.vec =
      ⟪g e.q, e.vec⟫ • g (e.op M).q + (e.op M).rot g A • J e.vec := by
    have h1 := e.valZ_add (V := V) hA e.s₁ e.vec
    have h2 := (e.op M).valZ_add (V := V) hA e.s₁ e.vec
    rw [← s2] at h1 h2
    rw [z2, z1, add_assoc] at h1
    rw [z2', z1', ← i1, add_assoc] at h2
    exact add_left_cancel (h1.symm.trans h2)
  obtain ⟨t, ht⟩ : ∃ t, t = e.dir := ⟨_, rfl⟩
  obtain ⟨gp, hp⟩ : ∃ gp, gp = g e.q := ⟨_, rfl⟩
  obtain ⟨gm, hm⟩ : ∃ gm, gm = g (e.op M).q := ⟨_, rfl⟩
  have hs : slp M g e = (1 / 2 : ℝ) • (gp + gm) := by rw [slp, hp, hm]
  have hj : jmp M g e = ⟪J t, gp - gm⟫ / 2 := by rw [jmp, ht, hp, hm]
  have hr : rtm M g A e = (e.rot g A + (e.op M).rot g A) / 2 := rfl
  have hu := unit_two (ht ▸ v1 : ‖t‖ = 1)
  rw [← hp, ← v2, ← ht, real_inner_smul_right] at i1 i2
  rw [← hm, real_inner_smul_right] at i1
  rw [← hm] at i2
  have i1' : ⟪gp, t⟫ = ⟪gm, t⟫ := mul_left_cancel₀ v0.ne' i1
  have k1 : gp - gm = (2 * jmp M g e) • J t := by
    have h1 := un_fr (ht ▸ v1 : ‖t‖ = 1) (gp - gm)
    have h2 : ⟪t, gp - gm⟫ = 0 := by
      rw [inner_sub_right, real_inner_comm, real_inner_comm gm, i1', sub_self]
    rw [← h1, un, fr]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, h2, zero_smul, zero_add]
    rw [hj]
    congr 1
    ring
  have k2 : e.rot g A - (e.op M).rot g A = -(2 * jmp M g e * ⟪gp, t⟫) := by
    have hJ : J (‖e.vec‖ • t) = ‖e.vec‖ • J t := by
      ext i
      fin_cases i <;> simp [J]
    rw [hJ] at i2
    have h1 : (‖e.vec‖ * (2 * jmp M g e * ⟪gp, t⟫ + (e.rot g A - (e.op M).rot g A))) • J t = 0 := by
      have h2 : (‖e.vec‖ * ⟪gp, t⟫) • (gp - gm) + (‖e.vec‖ * (e.rot g A - (e.op M).rot g A)) • J t =
          0 := by
        rw [← sub_eq_zero] at i2
        rw [← i2]
        module
      rw [k1] at h2
      rw [← h2]
      module
    have h3 : J t ≠ 0 := by
      rw [← norm_ne_zero_iff, norm_J, ht, v1]
      exact one_ne_zero
    have h4 := (smul_eq_zero.1 h1).resolve_right h3
    have h5 := (mul_eq_zero.1 h4).resolve_left v0.ne'
    linarith
  have k3 : ⟪slp M g e, t⟫ = ⟪gp, t⟫ := by
    rw [hs, real_inner_smul_left, inner_add_left, ← i1']
    ring
  have k4 : gp = slp M g e + jmp M g e • J t := by
    have : jmp M g e • J t = (1 / 2 : ℝ) • (gp - gm) := by rw [k1]; module
    rw [this, hs]
    module
  have k5 : gm = slp M g e - jmp M g e • J t := by
    have : jmp M g e • J t = (1 / 2 : ℝ) • (gp - gm) := by rw [k1]; module
    rw [this, hs]
    module
  rw [← ht, k3]
  rcases H with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · refine ⟨by rw [one_mul, ← hp]; exact k4, by rw [hr]; linarith, fun m ↦ rfl, fun m ↦ rfl⟩
  · refine ⟨?_, by rw [hr]; linarith, fun m ↦ ?_, fun m ↦ ?_⟩
    · rw [← hm]
      refine k5.trans ?_
      module
    · rw [cutPt, val_add, val_add, g1, g1', real_inner_smul_right, real_inner_smul_right, ← hp,
        ← hm, ← v2, ← ht, real_inner_smul_right, real_inner_smul_right, i1']
    · have hJ : ∀ c : ℝ, J (c • e.vec) = c • J e.vec := fun c ↦ by
        ext i
        fin_cases i <;> simp [J]
      have hJ' : J (‖e.vec‖ • t) = J e.vec := by rw [ht, v2]
      rw [cutPt, valZ_add hA, valZ_add hA, z1, z1', hJ,
        real_inner_smul_right, real_inner_smul_right, ← hp, ← hm, ← v2, ← ht,
        real_inner_smul_right, real_inner_smul_right, ← i1', hJ', add_assoc, add_assoc]
      congr 1
      rw [hJ'] at i2
      have := congrArg (fun z ↦ (1 / 2 + m) • z) i2
      simp only [smul_add, smul_smul] at this
      simp only [smul_smul]
      rw [mul_comm (e.rot g A), mul_comm ((e.op M).rot g A)]
      exact this.symm

end

end Dyadic.Dart

end Confinement
