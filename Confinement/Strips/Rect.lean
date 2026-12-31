/-
Copyright (c) 2026 Sergio Conti, Francesco Maggi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sergio Conti, Francesco Maggi
-/
import Confinement.Filling.Polygon

/-!
# Rectangles, and coordinates in them

The reference boxes of [CM], Section 6.1, are the rectangles `(-1, 1) × (h₀, 3)`, with `h₀ = 0` or
`h₀ = -3`.
-/

open Set Metric Filter Topology

namespace Confinement

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)

namespace Rect

/-- The open rectangle. -/
def Ω (h₀ : ℝ) : Set ℝ² := {z | (-1 < z 0 ∧ z 0 < 1) ∧ h₀ < z 1 ∧ z 1 < 3}

/-- The closed rectangle. -/
def Ωc (h₀ : ℝ) : Set ℝ² := {z | (-1 ≤ z 0 ∧ z 0 ≤ 1) ∧ h₀ ≤ z 1 ∧ z 1 ≤ 3}

variable {h₀ : ℝ}

lemma cts (i : Fin 2) : Continuous fun z : ℝ² ↦ z i := (co i).continuous

lemma isOpen : IsOpen (Ω h₀) := by
  change IsOpen (({z : ℝ² | -1 < z 0} ∩ {z | z 0 < 1}) ∩ ({z | h₀ < z 1} ∩ {z | z 1 < 3}))
  exact ((isOpen_lt continuous_const (cts 0)).inter (isOpen_lt (cts 0) continuous_const)).inter
    ((isOpen_lt continuous_const (cts 1)).inter (isOpen_lt (cts 1) continuous_const))

lemma isClosed : IsClosed (Ωc h₀) := by
  change IsClosed (({z : ℝ² | -1 ≤ z 0} ∩ {z | z 0 ≤ 1}) ∩ ({z | h₀ ≤ z 1} ∩ {z | z 1 ≤ 3}))
  exact ((isClosed_le continuous_const (cts 0)).inter (isClosed_le (cts 0) continuous_const)).inter
    ((isClosed_le continuous_const (cts 1)).inter (isClosed_le (cts 1) continuous_const))

lemma convex : Convex ℝ (Ω h₀) := by
  intro p ⟨⟨h1, h2⟩, h3, h4⟩ q ⟨⟨k1, k2⟩, k3, k4⟩ a b ha hb hab
  obtain rfl : b = 1 - a := by linarith
  refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] <;>
    rcases eq_or_lt_of_le ha with rfl | ha <;> nlinarith

lemma closure_eq (h : h₀ < 3) : closure (Ω h₀) = Ωc h₀ := by
  refine Subset.antisymm (closure_minimal (fun z hz ↦
    ⟨⟨hz.1.1.le, hz.1.2.le⟩, hz.2.1.le, hz.2.2.le⟩) isClosed) fun z hz ↦ ?_
  have hc :
      ContinuousWithinAt (fun t : ℝ ↦ z + t • ((!₂[0, (h₀ + 3) / 2] : ℝ²) - z)) (Ioo 0 1) 0 := by
    refine Continuous.continuousWithinAt ?_
    fun_prop
  have h0 : (0 : ℝ) ∈ closure (Ioo (0 : ℝ) 1) := by
    rw [closure_Ioo (by norm_num)]
    simp
  have := hc.mem_closure h0 (t := Ω h₀) fun t ht ↦ ?_
  · simpa using this
  · obtain ⟨⟨h1, h2⟩, h3, h4⟩ := hz
    obtain ⟨t0, t1⟩ := ht
    refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> simp <;> nlinarith

lemma frontier_eq (h : h₀ < 3) :
    frontier (Ω h₀) = {z | z ∈ Ωc h₀ ∧ (z 0 = -1 ∨ z 0 = 1 ∨ z 1 = h₀ ∨ z 1 = 3)} := by
  rw [isOpen.frontier_eq, closure_eq h]
  ext z
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨h1, ?_⟩
    by_contra h3
    simp only [not_or] at h3
    exact h2 ⟨⟨lt_of_le_of_ne h1.1.1 (Ne.symm h3.1), lt_of_le_of_ne h1.1.2 h3.2.1⟩,
      lt_of_le_of_ne h1.2.1 (Ne.symm h3.2.2.1), lt_of_le_of_ne h1.2.2 h3.2.2.2⟩
  · rintro ⟨h1, h2⟩
    refine ⟨h1, fun h3 ↦ ?_⟩
    rcases h2 with h2 | h2 | h2 | h2
    · linarith [h3.1.1]
    · linarith [h3.1.2]
    · linarith [h3.2.1]
    · linarith [h3.2.2]

lemma isCompact : IsCompact (Ωc h₀) := by
  refine isCompact_of_isClosed_isBounded isClosed ((isBounded_closedBall (x := (0 : ℝ²))
      (r := 4 + |h₀|)).subset fun z hz ↦ ?_)
  rw [mem_closedBall, dist_zero_right]
  refine (vec_norm_le z).trans ?_
  have h1 : |z 0| ≤ 1 := abs_le.2 hz.1
  have h2 : |z 1| ≤ 3 + |h₀| :=
    abs_le.2 ⟨by linarith [neg_abs_le h₀, hz.2.1], by linarith [abs_nonneg h₀, hz.2.2]⟩
  linarith

lemma diam (hh : -3 ≤ h₀) {q q' : ℝ²} (h : q ∈ Ωc h₀) (h' : q' ∈ Ωc h₀) : ‖q - q'‖ ≤ 8 := by
  refine (vec_norm_le _).trans ?_
  have h1 : |(q - q') 0| ≤ 2 :=
    abs_le.2 ⟨by simp; linarith [h.1.1, h'.1.2], by simp; linarith [h.1.2, h'.1.1]⟩
  have h2 : |(q - q') 1| ≤ 6 :=
    abs_le.2 ⟨by simp; linarith [h.2.1, h'.2.2], by simp; linarith [h.2.2, h'.2.1]⟩
  linarith

/-! ### The frames -/

/-- The reflections `(x, y) ↦ (-x, y)`, `(x, -y)`, `(y, x)`. -/
noncomputable def nx : ℝ² ≃ₗᵢ[ℝ] ℝ² := refR Real.pi
noncomputable def ny : ℝ² ≃ₗᵢ[ℝ] ℝ² := refR 0
noncomputable def sw : ℝ² ≃ₗᵢ[ℝ] ℝ² := refR (Real.pi / 2)

lemma nx_c (q : ℝ²) : nx q 0 = -q 0 ∧ nx q 1 = q 1 := by
  rw [nx, refR_zero, refR_one]
  simp

lemma ny_c (q : ℝ²) : ny q 0 = q 0 ∧ ny q 1 = -q 1 := by
  rw [ny, refR_zero, refR_one]
  simp

lemma sw_c (q : ℝ²) : sw q 0 = q 1 ∧ sw q 1 = q 0 := by
  rw [sw, refR_zero, refR_one]
  simp

/-- The frames of the pieces: the upper and the lower part of the left and of the right seam, and
three parts of the end. -/
inductive Pc
  | lu | ll | ru | rl | e₁ | e₂ | e₃
  deriving DecidableEq

open Pc

/-- The rotations. -/
noncomputable def rot : Pc → ℝ² ≃ₗᵢ[ℝ] ℝ²
  | lu => sw
  | ll => ny.trans sw
  | ru => nx.trans sw
  | rl => (nx.trans ny).trans sw
  | e₁ => LinearIsometryEquiv.refl ℝ ℝ²
  | e₂ => LinearIsometryEquiv.refl ℝ ℝ²
  | e₃ => nx

/-- The origins, which are on the line `η = 0`. -/
noncomputable def org : Pc → ℝ
  | lu => -1
  | ll => -1
  | ru => 1
  | rl => 1
  | e₁ => -1
  | e₂ => -(1 / 2)
  | e₃ => 1

noncomputable def fr (i : Pc) : Frame := ⟨!₂[org i, 0], rot i⟩

lemma loc_eq (z : ℝ²) : ((fr lu).loc z 0 = z 1 ∧ (fr lu).loc z 1 = z 0 + 1) ∧
    ((fr ll).loc z 0 = -z 1 ∧ (fr ll).loc z 1 = z 0 + 1) ∧ ((fr ru).loc z 0 = z 1 ∧
    (fr ru).loc z 1 = 1 - z 0) ∧ ((fr rl).loc z 0 = -z 1 ∧ (fr rl).loc z 1 = 1 - z 0) ∧
    ((fr e₁).loc z 0 = z 0 + 1 ∧ (fr e₁).loc z 1 = z 1) ∧ ((fr e₂).loc z 0 = z 0 + 1 / 2 ∧
    (fr e₂).loc z 1 = z 1) ∧ ((fr e₃).loc z 0 = 1 - z 0 ∧ (fr e₃).loc z 1 = z 1) := by
  simp only [Frame.loc, fr, rot, org, LinearIsometryEquiv.trans_apply, LinearIsometryEquiv.coe_refl,
    id_eq, (sw_c _).1, (sw_c _).2, (nx_c _).1, (nx_c _).2, (ny_c _).1, (ny_c _).2]
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;> simp

end Rect

end Confinement
