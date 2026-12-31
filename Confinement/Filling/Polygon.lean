/-
Copyright (c) 2026 Sergio Conti, Francesco Maggi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sergio Conti, Francesco Maggi
-/
import Confinement.Filling.Free
import Confinement.Filling.Reverse
import Confinement.Filling.VModel
import Confinement.Filling.Assemble

/-!
# The filling lemma: assumptions, and the geometry close to the boundary

[CM], Section 5.1. The boundary of the convex set `Ω` consists of the pieces of the exact sides and
of a set `Φ`, the free part. Each piece has two ends. An end is either in the free part or at a
vertex, where exactly two pieces meet.
-/

open Set Metric Filter Topology
open scoped NNReal

namespace Confinement

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)

/-- The data of [CM], Lemma 5.1. In the frame of a piece the piece is `[0,ℓ] × {0}` and `Ω` is in
the upper half plane. The exact pair of a piece is given in the coordinates of its frame. -/
structure PolyData (ι ν : Type) where
  /-- the polygon -/
  Ω : Set ℝ²
  /-- the coordinates of the pieces -/
  F : ι → Frame
  /-- the lengths of the pieces -/
  ℓ : ι → ℝ
  /-- the scalars of the exact pairs -/
  g : ι → ℝ² → ℝ
  /-- the vector fields of the exact pairs -/
  V : ι → ℝ² → ℝ²
  /-- the curvatures -/
  κ : ι → ℝ → ℝ
  /-- the slopes of the kernel of the Hessian with respect to the normal -/
  m : ι → ℝ → ℝ
  /-- the free part of the boundary -/
  Φ : Set ℝ²
  /-- the scalar given close to the free part -/
  GF : ℝ² → ℝ
  /-- the vector field given close to the free part -/
  VF : ℝ² → ℝ²
  /-- the boundary values of the scalar -/
  Gb : ℝ² → ℝ
  /-- the boundary values of the vector field -/
  Vb : ℝ² → ℝ²
  /-- the first of the two ends which meet at a vertex -/
  fst : ν → ι × Bool
  /-- the second one -/
  snd : ν → ι × Bool
  /-- the angle at a vertex -/
  γ : ν → ℝ
  /-- the sign at a vertex: `-1` if the curvature changes sign -/
  ς : ν → ℝ

namespace PolyData

variable {ι ν : Type} (D : PolyData ι ν)

/-- The frame of an end: the origin is the end point, and the piece is on the positive axis. -/
noncomputable def fr (e : ι × Bool) : Frame := bif e.2 then (D.F e.1).rev (D.ℓ e.1) else D.F e.1

/-- The curvature, as a function of the distance to the end point. -/
def κe (e : ι × Bool) : ℝ → ℝ := bif e.2 then fun x ↦ D.κ e.1 (D.ℓ e.1 - x) else D.κ e.1

/-- The slope of the kernel in the frame of the end. -/
def me (e : ι × Bool) : ℝ → ℝ := bif e.2 then fun x ↦ -D.m e.1 (D.ℓ e.1 - x) else D.m e.1

/-- A piece. -/
def side (i : ι) : Set ℝ² :=
  {z | (D.F i).loc z 1 = 0 ∧ 0 ≤ (D.F i).loc z 0 ∧ (D.F i).loc z 0 ≤ D.ℓ i}

/-- The exact part of the boundary. -/
def ex : Set ℝ² := ⋃ i, D.side i

/-- The distance to the exact part of the boundary. -/
noncomputable def h (z : ℝ²) : ℝ := infDist z D.ex

/-- The scalar of the exact pair. -/
noncomputable def gw (i : ι) (z : ℝ²) : ℝ := D.g i ((D.F i).loc z)

/-- The vector field of the exact pair. -/
noncomputable def Vw (i : ι) : ℝ² → ℝ² := (D.F i).pull (D.V i)

/-- The points close to the free part. -/
def nearΦ (r : ℝ) : Set ℝ² := {z | ∃ q ∈ D.Φ, ‖z - q‖ < r}

/-- **The assumptions of [CM], Lemma 5.1.** All constants are controlled by `M`, which also bounds
the inverse lengths and angles. The diameter is bounded by a separate constant `Λ`, since the
smallness of `μ` does not depend on it; this is [CM], Remark 5.2. The separation of the sides is
stated in the form: two points on different pieces have distance at least `1/M`, or there is a
common end point `p` and the distance is at least `1/M` times the distance to `p`. For a convex
polygon this holds for some `M`. -/
structure Admissible (M Λ μ r₁ m₀ : ℝ) : Prop where
  isOpen : IsOpen D.Ω
  conv : Convex ℝ D.Ω
  diam : ∀ q ∈ closure D.Ω, ∀ q' ∈ closure D.Ω, ‖q - q'‖ ≤ Λ
  nonempty : Nonempty ι
  inside : ∀ i, ∀ z ∈ D.Ω, 0 < (D.F i).loc z 1
  length : ∀ i, 1 / M ≤ D.ℓ i
  bdry : frontier D.Ω = D.ex ∪ D.Φ
  sep : ∀ i j, i ≠ j → ∀ q ∈ D.side i, ∀ q' ∈ D.side j, 1 / M ≤ ‖q - q'‖ ∨
    ∃ a b, (D.fr (i, a)).p = (D.fr (j, b)).p ∧ ‖q - (D.fr (i, a)).p‖ ≤ M * ‖q - q'‖
  sepΦ : ∀ i, ∀ q ∈ D.side i, ∀ q' ∈ D.Φ, 1 / M ≤ ‖q - q'‖ ∨
    ∃ a, (D.fr (i, a)).p ∈ D.Φ ∧ ‖q - (D.fr (i, a)).p‖ ≤ M * ‖q - q'‖
  ends : ∀ e, (D.fr e).p ∈ D.Φ ∨ ∃ v, e = D.fst v ∨ e = D.snd v
  /-- there is no vertex on the free part -/
  vertex_free : ∀ v, (D.fr (D.fst v)).p ∉ D.Φ
  /-- only two pieces meet at a vertex -/
  vertex_inj : ∀ v v', (D.fr (D.fst v)).p = (D.fr (D.fst v')).p → v = v'
  angle : ∀ v z, (D.fr (D.snd v)).loc z = refR (D.γ v) ((D.fr (D.fst v)).loc z)
  type : ∀ v, VType (1 / M) (D.γ v) (D.ς v)
  /-- (H1), the exact pairs -/
  exact : ∀ i, Side M (D.ℓ i) (D.g i) (D.V i) (D.κ i) (D.m i)
  /-- (H1), the gradients at a vertex -/
  grad : ∀ v, fderiv ℝ (D.gw (D.fst v).1) (D.fr (D.fst v)).p =
      fderiv ℝ (D.gw (D.snd v).1) (D.fr (D.fst v)).p ∧
    fderiv ℝ (D.Vw (D.fst v).1) (D.fr (D.fst v)).p = fderiv ℝ (D.Vw (D.snd v).1) (D.fr (D.fst v)).p
  /-- (H2), the curvatures at a vertex -/
  curv : ∀ v, |D.κe (D.fst v) 0 - D.ς v * D.κe (D.snd v) 0| ≤ μ
  /-- (H2), the kernels at a vertex -/
  kernel : ∀ v, |D.me (D.fst v) 0| ≤ μ ∧ |D.me (D.snd v) 0| ≤ μ
  /-- (H3), the pair given close to the free part -/
  free : ∀ z ∈ D.Ω, z ∈ D.nearΦ (1 / M) → Germ (1 / M) M M M (D.h z) D.GF D.VF z
  /-- (H3), next to the exact sides -/
  free_side : ∀ i, ∀ z ∈ D.Ω, z ∈ D.nearΦ (1 / M) → 0 ≤ (D.F i).loc z 0 → (D.F i).loc z 0 ≤ D.ℓ i →
    (D.F i).loc z 1 < 1 / M →
    |D.GF z - D.gw i z| ≤ M * (D.F i).loc z 1 ^ 2 ∧
    ‖fderiv ℝ D.GF z - fderiv ℝ (D.gw i) z‖ ≤ M * (D.F i).loc z 1 ∧
    ‖D.VF z - D.Vw i z - (2 * (D.GF z - D.gw i z)) • gradv (fderiv ℝ (D.gw i) z)‖ ≤
      M * (D.F i).loc z 1 ^ 3
  free_bdry : ∀ z ∈ D.Ω, z ∈ D.nearΦ (1 / M) → ∀ q ∈ frontier D.Ω, ‖z - q‖ < 1 / M →
    |D.GF z - D.Gb q| ≤ M * ‖z - q‖ ∧ ‖D.VF z - D.Vb q‖ ≤ M * ‖z - q‖
  /-- the boundary values on the exact sides -/
  bd_exact : ∀ i, ∀ q ∈ D.side i, D.Gb q = D.gw i q ∧ D.Vb q = D.Vw i q
  bd_lip : ∀ p ∈ frontier D.Ω, ∀ p' ∈ frontier D.Ω, |D.Gb p - D.Gb p'| ≤ M * ‖p - p'‖ ∧
    ‖D.Vb p - D.Vb p'‖ ≤ M * ‖p - p'‖
  /-- (H4) -/
  chord : ∀ p ∈ frontier D.Ω, ∀ p' ∈ frontier D.Ω, r₁ ≤ ‖p - p'‖ → m₀ ≤ Gam D.Gb (comps D.Vb) p p'

variable {D}

/-! ### Coordinates -/

lemma fr_loc (e : ι × Bool) (z : ℝ²) : (D.fr e).loc z 1 = (D.F e.1).loc z 1 ∧
    (D.fr e).loc z 0 = bif e.2 then D.ℓ e.1 - (D.F e.1).loc z 0 else (D.F e.1).loc z 0 := by
  obtain ⟨i, b⟩ := e
  cases b
  · exact ⟨rfl, rfl⟩
  · change ((D.F i).rev (D.ℓ i)).loc z 1 = _ ∧ ((D.F i).rev (D.ℓ i)).loc z 0 = _
    rw [Frame.rev_loc]
    exact ⟨(rv_loc _ _).2, (rv_loc _ _).1⟩

lemma fr_other (i : ι) {a b : Bool} (h : a ≠ b) (z : ℝ²) :
    (D.fr (i, a)).loc z 0 = D.ℓ i - (D.fr (i, b)).loc z 0 := by
  rw [(fr_loc _ z).2, (fr_loc _ z).2]
  cases a <;> cases b <;> simp at h ⊢

lemma mem_side {e : ι × Bool} {z : ℝ²} : z ∈ D.side e.1 ↔
    (D.fr e).loc z 1 = 0 ∧ 0 ≤ (D.fr e).loc z 0 ∧ (D.fr e).loc z 0 ≤ D.ℓ e.1 := by
  obtain ⟨i, b⟩ := e
  rw [(fr_loc _ z).1, (fr_loc _ z).2]
  cases b
  · exact Iff.rfl
  · simp only [side, mem_ofPred_eq, Bool.cond_true, sub_nonneg, sub_le_self_iff]
    tauto

lemma dist_loc (e : ι × Bool) (z z' : ℝ²) :
    |(D.fr e).loc z 0 - (D.fr e).loc z' 0| ≤ ‖z - z'‖ ∧
    |(D.fr e).loc z 1 - (D.fr e).loc z' 1| ≤ ‖z - z'‖ ∧
    ‖z - z'‖ ≤ |(D.fr e).loc z 0 - (D.fr e).loc z' 0| + |(D.fr e).loc z 1 - (D.fr e).loc z' 1| := by
  rw [← Frame.norm_loc_sub (F := D.fr e)]
  exact ⟨abs_coord_le _ 0, abs_coord_le _ 1, vec_norm_le _⟩

lemma loc_p (e : ι × Bool) : (D.fr e).loc (D.fr e).p 0 = 0 ∧ (D.fr e).loc (D.fr e).p 1 = 0 := by
  rw [Frame.loc_p]
  exact ⟨rfl, rfl⟩

/-- The point of the piece with the same first coordinate. -/
noncomputable def foot (D : PolyData ι ν) (e : ι × Bool) (z : ℝ²) : ℝ² :=
  (D.fr e).pt !₂[(D.fr e).loc z 0, 0]

lemma foot_loc (e : ι × Bool) (z : ℝ²) : (D.fr e).loc (D.foot e z) 0 = (D.fr e).loc z 0 ∧
    (D.fr e).loc (D.foot e z) 1 = 0 := by
  rw [foot, Frame.loc_pt]
  simp

variable {M Λ μ r₁ m₀ θ σ₁ : ℝ}

/-- The region close to one half of a piece. -/
def cone (D : PolyData ι ν) (θ σ₁ : ℝ) (e : ι × Bool) : Set ℝ² :=
  {z | 0 < (D.fr e).loc z 0 ∧ (D.fr e).loc z 0 < 2 / 3 * D.ℓ e.1 ∧
    (D.fr e).loc z 1 < 3 * θ * (D.fr e).loc z 0 ∧ (D.fr e).loc z 1 < σ₁}

/-- The region close to a vertex and away from the pieces. -/
def mid (D : PolyData ι ν) (θ σ₁ : ℝ) (v : ν) : Set ℝ² :=
  {z | ‖z - (D.fr (D.fst v)).p‖ < σ₁ ∧
    2 * θ * (D.fr (D.fst v)).loc z 0 < (D.fr (D.fst v)).loc z 1 ∧
    2 * θ * (D.fr (D.snd v)).loc z 0 < (D.fr (D.snd v)).loc z 1}

lemma continuous_xy (e : ι × Bool) (j : Fin 2) : Continuous fun z ↦ (D.fr e).loc z j :=
  (co j).continuous.comp (Frame.continuous_loc (F := D.fr e))

lemma isOpen_cone (e : ι × Bool) : IsOpen (D.cone θ σ₁ e) := by
  have c0 := continuous_xy (D := D) e 0
  have c1 := continuous_xy (D := D) e 1
  have c2 : Continuous fun z ↦ 3 * θ * (D.fr e).loc z 0 := continuous_const.mul c0
  change IsOpen ({z | 0 < (D.fr e).loc z 0} ∩ ({z | (D.fr e).loc z 0 < 2 / 3 * D.ℓ e.1} ∩
    ({z | (D.fr e).loc z 1 < 3 * θ * (D.fr e).loc z 0} ∩ {z | (D.fr e).loc z 1 < σ₁})))
  exact (isOpen_lt continuous_const c0).inter ((isOpen_lt c0 continuous_const).inter
    ((isOpen_lt c1 c2).inter (isOpen_lt c1 continuous_const)))

lemma isOpen_mid (v : ν) : IsOpen (D.mid θ σ₁ v) := by
  have c : ∀ e, Continuous fun z ↦ 2 * θ * (D.fr e).loc z 0 := fun e ↦
    continuous_const.mul (continuous_xy (D := D) e 0)
  change IsOpen ({z | ‖z - (D.fr (D.fst v)).p‖ < σ₁} ∩
    ({z | 2 * θ * (D.fr (D.fst v)).loc z 0 < (D.fr (D.fst v)).loc z 1} ∩
      {z | 2 * θ * (D.fr (D.snd v)).loc z 0 < (D.fr (D.snd v)).loc z 1}))
  exact (isOpen_lt (continuous_id.sub continuous_const).norm continuous_const).inter
    ((isOpen_lt (c _) (continuous_xy (D := D) _ 1)).inter
      (isOpen_lt (c _) (continuous_xy (D := D) _ 1)))

lemma isOpen_nearΦ (r : ℝ) : IsOpen (D.nearΦ r) := by
  have : D.nearΦ r = ⋃ q ∈ D.Φ, ball q r := by
    ext z
    simp [nearΦ, mem_ball, dist_eq_norm]
  rw [this]
  exact isOpen_biUnion fun _ _ ↦ isOpen_ball

section

variable (H : D.Admissible M Λ μ r₁ m₀) (hM : 1 ≤ M) (hσ₁ : 0 < σ₁) (hσM : σ₁ * (8 * M ^ 2) ≤ 1)
  (hθ : 0 < θ) (hθM : θ * (24 * M) ≤ 1)

include H hM

lemma len_pos (i : ι) : 0 < D.ℓ i := lt_of_lt_of_le (by positivity) (H.length i)

lemma p_mem (e : ι × Bool) : (D.fr e).p ∈ D.side e.1 := mem_side.2 ⟨(loc_p (D := D) e).2,
    (loc_p (D := D) e).1.ge, (loc_p (D := D) e).1.trans_le (len_pos H hM _).le⟩

omit hM in
lemma y_pos (e : ι × Bool) {z : ℝ²} (hz : z ∈ D.Ω) : 0 < (D.fr e).loc z 1 := by
  rw [(fr_loc e z).1]
  exact H.inside _ z hz

omit hM in
lemma side_frontier {i : ι} {q : ℝ²} (hq : q ∈ D.side i) : q ∈ frontier D.Ω := by
  rw [H.bdry]
  exact .inl (mem_iUnion.2 ⟨i, hq⟩)

omit hM in
/-- Different ends of a piece have distance `ℓ`. -/
lemma dist_ends (i : ι) {a b : Bool} (h : a ≠ b) :
    1 / M ≤ ‖(D.fr (i, a)).p - (D.fr (i, b)).p‖ := by
  refine (H.length i).trans ?_
  have h1 := (dist_loc (D := D) (i, b) (D.fr (i, a)).p (D.fr (i, b)).p).1
  rw [(loc_p (D := D) (i, b)).1, sub_zero, fr_other (D := D) i h.symm, (loc_p (D := D) (i, a)).1,
      sub_zero] at h1
  exact (le_abs_self _).trans h1

include hσM hθM hθ in
/-- In the region close to a piece the other parts of the boundary are far. -/
lemma cone_far {e : ι × Bool} {z : ℝ²} (hz : z ∈ D.Ω) (hc : z ∈ D.cone θ σ₁ e) :
    D.foot e z ∈ D.side e.1 ∧ ‖z - D.foot e z‖ = (D.fr e).loc z 1 ∧
    (∀ j, j ≠ e.1 → ∀ q ∈ D.side j, 3 * (D.fr e).loc z 1 ≤ ‖z - q‖) ∧
    ∀ q ∈ D.Φ, 3 * (D.fr e).loc z 1 ≤ ‖z - q‖ := by
  obtain ⟨c1, c2, c3, c4⟩ := hc
  have hy := y_pos H e hz
  obtain ⟨f0, f1⟩ := foot_loc (D := D) e z
  have hf : D.foot e z ∈ D.side e.1 := mem_side.2 ⟨f1, by rw [f0]; exact c1.le, by
    rw [f0]; linarith⟩
  have hn : ‖z - D.foot e z‖ = (D.fr e).loc z 1 := by
    obtain ⟨-, h2, h3⟩ := dist_loc (D := D) e z (D.foot e z)
    rw [f0, f1, sub_self, abs_zero, zero_add, sub_zero, abs_of_pos hy] at h3
    rw [f1, sub_zero, abs_of_pos hy] at h2
    exact le_antisymm h3 h2
  set y := (D.fr e).loc z 1
  set x := (D.fr e).loc z 0
  have hM0 : 0 < M := by linarith
  have big : ∀ q, 4 * y ≤ ‖D.foot e z - q‖ → 3 * y ≤ ‖z - q‖ := fun q hq ↦ by
    have : ‖D.foot e z - q‖ ≤ ‖z - q‖ + ‖z - D.foot e z‖ := by
      rw [show D.foot e z - q = (z - q) - (z - D.foot e z) by abel]
      exact norm_sub_le _ _
    linarith
  -- the end points of the piece are at distance at least `x / 2`
  have hend : ∀ a, x / 2 ≤ ‖D.foot e z - (D.fr (e.1, a)).p‖ := fun a ↦ by
    have h1 := (dist_loc (D := D) (e.1, a) (D.foot e z) (D.fr (e.1, a)).p).1
    rw [(loc_p (D := D) (e.1, a)).1, sub_zero] at h1
    refine le_trans ?_ ((le_abs_self _).trans h1)
    by_cases hb : a = e.2
    · rw [hb, f0]
      linarith
    · rw [fr_other (D := D) e.1 hb, f0]
      linarith
  have hfar : ∀ q, (1 / M ≤ ‖D.foot e z - q‖ ∨ ∃ a, ‖D.foot e z - (D.fr (e.1, a)).p‖ ≤
      M * ‖D.foot e z - q‖) → 3 * y ≤ ‖z - q‖ := fun q hq ↦ big q <| by
    rcases hq with hq | ⟨a, ha⟩
    · refine le_trans ?_ hq
      rw [le_div_iff₀ hM0]
      nlinarith
    · have h1 := (hend a).trans ha
      have h2 : y * (24 * M) ≤ 3 * θ * x * (24 * M) := by gcongr
      have h3 : 3 * x * (θ * (24 * M)) ≤ 3 * x * 1 := by gcongr
      have h4 : M * (4 * y) ≤ M * ‖D.foot e z - q‖ := by linarith
      exact le_of_mul_le_mul_left h4 hM0
  refine ⟨hf, hn, fun j hj q hq ↦ hfar q ?_, fun q hq ↦ hfar q ?_⟩
  · rcases H.sep _ _ hj.symm _ hf q hq with h | ⟨a, -, -, h⟩
    · exact .inl h
    · exact .inr ⟨a, h⟩
  · rcases H.sepΦ _ _ hf q hq with h | ⟨a, -, h⟩
    · exact .inl h
    · exact .inr ⟨a, h⟩

include hσM hθM hθ in
/-- The distance to all points of the boundary. -/
lemma cone_dist {e : ι × Bool} {z : ℝ²} (hz : z ∈ D.Ω) (hc : z ∈ D.cone θ σ₁ e) :
    ∀ q ∈ frontier D.Ω, (D.fr e).loc z 1 ≤ ‖z - q‖ := by
  obtain ⟨-, -, h1, h2⟩ := cone_far H hM hσM hθ hθM hz hc
  have hy := y_pos H e hz
  intro q hq
  rw [H.bdry] at hq
  rcases hq with hq | hq
  · obtain ⟨j, hj⟩ := mem_iUnion.1 hq
    by_cases hje : j = e.1
    · subst hje
      have h3 := (dist_loc (D := D) e z q).2.1
      rw [(mem_side.1 hj).1, sub_zero] at h3
      exact (le_abs_self _).trans h3
    · linarith [h1 j hje q hj]
  · linarith [h2 q hq]

lemma ex_nonempty : D.ex.Nonempty := by
  obtain ⟨i⟩ := H.nonempty
  exact ⟨_, mem_iUnion.2 ⟨i, p_mem H hM (i, false)⟩⟩

include hσM hθM hθ in
lemma cone_h {e : ι × Bool} {z : ℝ²} (hz : z ∈ D.Ω) (hc : z ∈ D.cone θ σ₁ e) :
    D.h z = (D.fr e).loc z 1 := by
  obtain ⟨h1, h2, -, -⟩ := cone_far H hM hσM hθ hθM hz hc
  refine le_antisymm ?_ ?_
  · rw [← h2, ← dist_eq_norm]
    exact infDist_le_dist_of_mem (mem_iUnion.2 ⟨_, h1⟩)
  · refine (le_infDist ⟨_, mem_iUnion.2 ⟨_, h1⟩⟩).2 fun q hq ↦ ?_
    rw [dist_eq_norm]
    refine cone_dist H hM hσM hθ hθM hz hc q ?_
    rw [H.bdry]
    exact .inl hq

include hσM hθM hθ in
/-- The regions of different pieces are disjoint. -/
lemma cone_cone {e e' : ι × Bool} {z : ℝ²} (hz : z ∈ D.Ω) (hc : z ∈ D.cone θ σ₁ e)
    (hc' : z ∈ D.cone θ σ₁ e') : e.1 = e'.1 := by
  by_contra hne
  obtain ⟨a1, a2, a3, -⟩ := cone_far H hM hσM hθ hθM hz hc
  obtain ⟨b1, b2, b3, -⟩ := cone_far H hM hσM hθ hθM hz hc'
  have h1 := a3 _ (Ne.symm hne) _ b1
  have h2 := b3 _ hne _ a1
  rw [b2] at h1
  rw [a2] at h2
  linarith [y_pos H e hz, y_pos H e' hz]

omit hM in
lemma snd_p (v : ν) : (D.fr (D.snd v)).p = (D.fr (D.fst v)).p := by
  have h1 := H.angle v (D.fr (D.fst v)).p
  rw [Frame.loc_p, map_zero] at h1
  have h2 := Frame.norm_loc (D.fr (D.snd v)) (D.fr (D.fst v)).p
  rw [h1, norm_zero] at h2
  exact (sub_eq_zero.1 (norm_eq_zero.1 h2.symm)).symm

/-- Only the two pieces which meet at a vertex are close to it. -/
lemma near_vertex (v : ν) {j : ι} {q : ℝ²} (hq : q ∈ D.side j)
    (h : ‖(D.fr (D.fst v)).p - q‖ < 1 / M ^ 2) :
    ∃ b, (j, b) = D.fst v ∨ (j, b) = D.snd v := by
  have hM0 : 0 < M := by linarith
  have hMM : 1 / M ^ 2 ≤ 1 / M := one_div_le_one_div_of_le hM0 (by nlinarith)
  by_cases hj : j = (D.fst v).1
  · exact ⟨(D.fst v).2, .inl (by rw [hj])⟩
  have key : ∃ b, (D.fr (j, b)).p = (D.fr (D.fst v)).p := by
    rcases H.sep _ _ (Ne.symm hj) _ (p_mem H hM _) q hq with h1 | ⟨a, b, hab, h1⟩
    · linarith
    · refine ⟨b, hab.symm.trans ?_⟩
      by_cases ha : a = (D.fst v).2
      · rw [ha]
      · have h2 := dist_ends H (D.fst v).1 (Ne.symm ha)
        have h3 : M * ‖(D.fr (D.fst v)).p - q‖ < M * (1 / M ^ 2) := by gcongr
        have h4 : M * (1 / M ^ 2) = 1 / M := by field_simp
        exact absurd (h2.trans h1) (by linarith)
  obtain ⟨b, hb⟩ := key
  refine ⟨b, ?_⟩
  rcases H.ends (j, b) with h1 | ⟨v', h1 | h1⟩
  · rw [hb] at h1
    exact absurd h1 (H.vertex_free v)
  · have h2 := H.vertex_inj v v' (by rw [← hb, h1])
    rw [h2]
    exact .inl h1
  · have h2 := H.vertex_inj v v' (by rw [← hb, h1, snd_p H])
    rw [h2]
    exact .inr h1

/-- The free part is far from the vertices. -/
lemma free_vertex (v : ν) {q : ℝ²} (hq : q ∈ D.Φ) : 1 / M ^ 2 ≤ ‖(D.fr (D.fst v)).p - q‖ := by
  have hM0 : 0 < M := by linarith
  have hMM : 1 / M ^ 2 ≤ 1 / M := one_div_le_one_div_of_le hM0 (by nlinarith)
  by_contra h
  rw [not_le] at h
  rcases H.sepΦ _ _ (p_mem H hM (D.fst v)) q hq with h1 | ⟨a, ha, h1⟩
  · linarith
  · by_cases hb : a = (D.fst v).2
    · rw [hb] at ha
      exact H.vertex_free v ha
    · have h2 := dist_ends H (D.fst v).1 (Ne.symm hb)
      have h3 : M * ‖(D.fr (D.fst v)).p - q‖ < M * (1 / M ^ 2) := by gcongr
      have h4 : M * (1 / M ^ 2) = 1 / M := by field_simp
      exact absurd (h2.trans h1) (by linarith)

/-- Different vertices are far. -/
lemma vertex_vertex {v v' : ν} (h : ‖(D.fr (D.fst v)).p - (D.fr (D.fst v')).p‖ < 1 / M ^ 2) :
    v = v' := by
  have hM0 : 0 < M := by linarith
  have hMM : 1 / M ^ 2 ≤ 1 / M := one_div_le_one_div_of_le hM0 (by nlinarith)
  obtain ⟨b, hb⟩ := near_vertex H hM v (p_mem H hM (D.fst v')) h
  refine H.vertex_inj v v' ?_
  have h1 : (D.fr ((D.fst v').1, b)).p = (D.fr (D.fst v)).p := by
    rcases hb with hb | hb
    · rw [hb]
    · rw [hb, snd_p H]
  by_cases h2 : b = (D.fst v').2
  · rw [← h1, h2]
  · have h3 := dist_ends H (D.fst v').1 h2
    rw [h1] at h3
    linarith

include hσM hθM hθ hσ₁ in
/-- The region close to a piece meets the neighborhood of a vertex only if the piece ends there. -/
lemma cone_vertex {e : ι × Bool} {v : ν} {z : ℝ²} (hz : z ∈ D.Ω) (hc : z ∈ D.cone θ σ₁ e)
    (hv : ‖z - (D.fr (D.fst v)).p‖ < σ₁) : e = D.fst v ∨ e = D.snd v := by
  have hM0 : 0 < M := by linarith
  obtain ⟨a1, a2, -, -⟩ := cone_far H hM hσM hθ hθM hz hc
  have h0 : 8 * σ₁ ≤ 1 / M ^ 2 := by
    rw [le_div_iff₀ (by positivity)]
    linarith
  have hMM : 1 / M ^ 2 ≤ 1 / M := one_div_le_one_div_of_le hM0 (by nlinarith)
  have h1 : ‖(D.fr (D.fst v)).p - D.foot e z‖ < 1 / M ^ 2 := by
    rw [show (D.fr (D.fst v)).p - D.foot e z =
      (z - D.foot e z) - (z - (D.fr (D.fst v)).p) by abel]
    refine (norm_sub_le _ _).trans_lt ?_
    rw [a2]
    linarith [hc.2.2.2]
  obtain ⟨b, hb⟩ := near_vertex H hM v a1 h1
  by_cases h2 : b = e.2
  · rwa [h2] at hb
  · exfalso
    have hp : (D.fr (e.1, b)).p = (D.fr (D.fst v)).p := by
      rcases hb with hb | hb
      · rw [hb]
      · rw [hb, snd_p H]
    have h3 := (dist_loc (D := D) (e.1, b) z (D.fr (e.1, b)).p).1
    rw [(loc_p (D := D) (e.1, b)).1, sub_zero, hp, fr_other (D := D) e.1 h2] at h3
    have h4 := (le_abs_self _).trans h3
    have h5 := hc.2.1
    have h6 := H.length e.1
    change D.ℓ e.1 - (D.fr e).loc z 0 ≤ _ at h4
    linarith

include hσM hθM hθ in
/-- The region close to a piece meets a neighborhood of the free part only close to a free end. -/
lemma cone_free {e : ι × Bool} {z : ℝ²} {r : ℝ} (hz : z ∈ D.Ω) (hc : z ∈ D.cone θ σ₁ e)
    (hv : z ∈ D.nearΦ r) (hr : M * (r + σ₁) < 1 / (4 * M)) :
    (D.fr e).p ∈ D.Φ ∧ (D.fr e).loc z 0 ≤ M * (r + σ₁) := by
  have hM0 : 0 < M := by linarith
  obtain ⟨a1, a2, -, -⟩ := cone_far H hM hσM hθ hθM hz hc
  obtain ⟨q, hq, hqr⟩ := hv
  have h1 : ‖D.foot e z - q‖ < r + σ₁ := by
    rw [show D.foot e z - q = (z - q) - (z - D.foot e z) by abel]
    refine (norm_sub_le _ _).trans_lt ?_
    rw [a2]
    linarith [hc.2.2.2]
  have hM4 : 1 / (4 * M) ≤ 1 / M / 4 := by rw [div_div, mul_comm]
  have h0 : 0 < 1 / M := by positivity
  have hrσ : r + σ₁ ≤ M * (r + σ₁) := by
    have : 0 ≤ r + σ₁ := (norm_nonneg _).trans h1.le
    nlinarith
  rcases H.sepΦ _ _ a1 q hq with h2 | ⟨a, ha, h2⟩
  · linarith
  have h3 := (dist_loc (D := D) (e.1, a) (D.foot e z) (D.fr (e.1, a)).p).1
  rw [(loc_p (D := D) (e.1, a)).1, sub_zero] at h3
  have h4 : M * ‖D.foot e z - q‖ ≤ M * (r + σ₁) := by gcongr
  have h5 := ((le_abs_self _).trans h3).trans (h2.trans h4)
  by_cases hb : a = e.2
  · rw [hb] at ha h5
    change (D.fr e).loc _ 0 ≤ _ at h5
    rw [(foot_loc e z).1] at h5
    exact ⟨ha, h5⟩
  · exfalso
    rw [fr_other (D := D) e.1 hb] at h5
    change D.ℓ e.1 - (D.fr e).loc _ 0 ≤ _ at h5
    rw [(foot_loc e z).1] at h5
    linarith [hc.2.1, H.length e.1]

end

end PolyData

end Confinement
