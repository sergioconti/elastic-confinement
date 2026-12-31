/-
Copyright (c) 2026 Sergio Conti, Francesco Maggi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sergio Conti, Francesco Maggi
-/
import Confinement.Junction.Main
import Confinement.Regions.Outer

/-!
# The outermost rulings for all edges of the mesh

Every edge has one orientation `e`. The lines `fA = 0`, `fB = 0` are the outermost rulings of its
strip on the side `ν`. For an artificial edge they do not depend on `ν`. The result is `edge_ok`: up
to errors of the order of `δ + a₀` they are the lines orthogonal to the edge at the distance `W`
from the axis, in units of the edge.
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

section

variable (M : MeshOK κ K N x Y) (F : ℝ² → ℝ) (V : ℝ² → ℝ²) (g : Fc R.β R.A a₀ → ℝ²) (r : ℝ)
  (m s : Dart N x Y → ℝ) (K₀ : ℝ)

/-- The slope of the last ruling. -/
noncomputable def mB (e : Dart N x Y) (ν : ℝ) : ℝ :=
  let E := nums M F V g r m s e
  Lift.mR (dd M g r e) (E.p 0) (E.p 1) E.ω (E.b 0) (E.b 1) E.c ν

/-- The coefficient of the first coordinate in the last ruling. -/
noncomputable def tB (e : Dart N x Y) : ℝ :=
  let E := nums M F V g r m s e
  Lift.T₀ (E.p 0) (E.b 0) E.c ^ 2

/-- The normals of the outermost rulings. -/
noncomputable def nA (e : Dart N x Y) (ν : ℝ) : ℝ² := e.dir + mm M F V g r m s e ν • J e.dir
noncomputable def nB (e : Dart N x Y) (ν : ℝ) : ℝ² :=
  tB M F V g r m s e • e.dir + mB M F V g r m s e ν • J e.dir

/-- **The first ruling**, positive on the side of the strip. -/
noncomputable def fA (e : Dart N x Y) (ν : ℝ) (z : ℝ²) : ℝ :=
  ⟪nA M F V g r m s e ν, z - e.cut m⟫ + Unit.W K₀ ((nums M F V g r m s e).b 0) * ‖e.vec‖

/-- **The last ruling**, negative on the side of the strip. -/
noncomputable def fB (e : Dart N x Y) (ν : ℝ) (z : ℝ²) : ℝ :=
  let E := nums M F V g r m s e
  ⟪nB M F V g r m s e ν, z - e.cut m⟫ - (Unit.W K₀ (E.b 0) + Lift.D₀ (E.b 0) E.c) * ‖e.vec‖

/-- The estimates for one side of an edge. -/
structure EdgeOK (T ε σ : ℝ) (P : Dart N x Y → ℝ²) (e h : Dart N x Y) (ν : ℝ) : Prop where
  nA : ‖nA M F V g r m s e ν - e.dir‖ ≤ T * ε
  nB : ‖nB M F V g r m s e ν - e.dir‖ ≤ T * ε
  fA : |fA M F V g r m s K₀ e ν (h.z + P h) - σ * ‖e.vec‖| ≤ T * ε * σ * ‖e.vec‖
  fB : |fB M F V g r m s K₀ e ν (h.z + P h) + σ * ‖e.vec‖| ≤ T * ε * σ * ‖e.vec‖
  sep : ∀ z ∈ tri (Y.S h.q), 0 ≤ Dart.fB M F V g r m s K₀ e ν z → 0 < Dart.fA M F V g r m s K₀ e ν z

end

/-- The point in edge units. -/
noncomputable def eu (m : Dart N x Y → ℝ) (e : Dart N x Y)
    (z : ℝ²) : ℝ² := ‖e.vec‖⁻¹ • fr e.dir (z - e.cut m)

lemma line_eq (M : MeshOK κ K N x Y) {r : ℝ} {m s : Dart N x Y → ℝ} {K₀ : ℝ}
    (e : Dart N x Y) (ν : ℝ) (z : ℝ²) : fA M F V g r m s K₀ e ν z = ‖e.vec‖ *
    (eu m e z 0 + mm M F V g r m s e ν * eu m e z 1 + Unit.W K₀ ((nums M F V g r m s e).b 0)) ∧
    fB M F V g r m s K₀ e ν z = ‖e.vec‖ * (tB M F V g r m s e * eu m e z 0 +
    mB M F V g r m s e ν * eu m e z 1 - Unit.W K₀ ((nums M F V g r m s e).b 0) -
    Lift.D₀ ((nums M F V g r m s e).b 0) (nums M F V g r m s e).c) := by
  have v0' := (e.dir_spec M).1.ne'
  constructor
  · rw [fA, Dart.nA, inner_add_left, real_inner_smul_left]
    simp only [eu, fr, PiLp.smul_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one, smul_eq_mul]
    field_simp
  · rw [fB, Dart.nB, inner_add_left, real_inner_smul_left, real_inner_smul_left]
    simp only [eu, fr, PiLp.smul_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one, smul_eq_mul]
    field_simp
    ring

/-- The points of the triangle in edge units. -/
lemma eu_le (M : MeshOK κ K N x Y) {m : Dart N x Y → ℝ} {e h : Dart N x Y} {ν : ℝ}
    (hS : Side M e h ν) (hm : |m e| ≤ 1 / 2) {z : ℝ²} (hz : z ∈ tri (Y.S h.q))
    (i : Fin 2) : |eu m e z i| ≤ 2 * cQ κ K + 1 := by
  obtain ⟨v0, v1, v2⟩ := e.dir_spec M
  have hv : ‖h.vec‖ = ‖e.vec‖ ∧ e.s₁ ∈ tri (Y.S h.q) := by
    rcases hS with ⟨-, rfl⟩ | ⟨-, rfl⟩
    · exact ⟨rfl, mem_T₁ _ M⟩
    · obtain ⟨o1, o2, -⟩ := e.op_spec M
      refine ⟨by rw [vec, vec, o1, o2, norm_sub_rev], ?_⟩
      rw [← o2]
      exact mem_T₁ (e.op M).nxt M
  have hQ := cQ_pos M
  have h1 : ‖z - e.cut m‖ ≤ ‖e.vec‖ * (2 * cQ κ K + 1) := by
    have a1 : ‖z - e.s₁‖ ≤ cQ κ K * ‖e.vec‖ := by
      rw [← hv.1, ← dist_eq_norm]
      exact (M.diam h.q _ hz _ hv.2).trans (h.len_vec M).2
    have a3 : ‖(1 / 2 + m e) • e.vec‖ ≤ 1 * ‖e.vec‖ := by
      rw [norm_smul, Real.norm_eq_abs]
      gcongr
      obtain ⟨b1, b2⟩ := abs_le.1 hm
      exact abs_le.2 ⟨by linarith, by linarith⟩
    have e' : z - e.cut m = (z - e.s₁) - (1 / 2 + m e) • e.vec := by
      rw [cut, cutPt]
      abel
    rw [e']
    have : 0 < cQ κ K * ‖e.vec‖ := by positivity
    refine (norm_sub_le _ _).trans ?_
    linarith
  have a1 : ∀ d : ℝ², ‖d‖ = 1 → |‖e.vec‖⁻¹ * ⟪d, z - e.cut m⟫| ≤ 2 * cQ κ K + 1 := fun d hd ↦ by
    rw [abs_mul, abs_of_pos (inv_pos.2 v0), inv_mul_le_iff₀ v0]
    refine (abs_real_inner_le_norm _ _).trans ?_
    rwa [hd, one_mul]
  revert i
  refine Fin.forall_fin_two.2 ⟨?_, ?_⟩
  · simpa [eu, fr] using a1 _ v1
  · simpa [eu, fr] using a1 _ (by rw [Confinement.norm_J, v1])

/-- The estimates in edge units. -/
lemma edge_num {B Y₀ Cq ζ ε τ σ W μ μ' β D₀ : ℝ} (hB : 1 ≤ B) (hY0 : 0 < Y₀) (hCq : 0 < Cq)
    (ζ0 : 0 < ζ) (ζ1 : ζ ≤ 1 / 4) (ε0 : 0 < ε) (ε1 : ε ≤ 1) (hτ : 0 < τ) (hτ1 : τ ≤ 1)
    (hσ : τ ≤ σ) (hW : τ ≤ W) (w9 : |W - σ| ≤ ζ * σ) (l1 : |μ| ≤ (2 + 15 * B) * ζ)
    (l2 : |β - 1| ≤ ζ * τ) (l3 : |D₀| ≤ ζ * τ) (l4 : |μ' - μ| ≤ (2 + 5 * B) * (ζ * τ)) :
    (∀ X₀ X₁ : ℝ, |X₁| ≤ Y₀ → |X₀ + μ * X₁| ≤ Cq * ε * τ →
    |X₀ + μ * X₁ + W - σ| ≤ (ζ + Cq * ε) * σ ∧ |β * X₀ + μ' * X₁ - W - D₀ + σ| ≤
    (Cq * ε + ζ * ((2 + 15 * B) * Y₀ + Cq) + (2 + 5 * B) * ζ * Y₀ + 2 * ζ) * σ) ∧
    (ζ * ((3 + 5 * B) * Y₀ + 1) ≤ 1 →
    ∀ X₀ X₁ : ℝ, |X₀| ≤ Y₀ → |X₁| ≤ Y₀ → 0 ≤ β * X₀ + μ' * X₁ - W - D₀ → 0 < X₀ + μ * X₁ + W) := by
  have zt0 : 0 < ζ * τ := by positivity
  have σ0 : 0 < σ := hτ.trans_le hσ
  constructor
  · intro X₀ X₁ h1 h2
    obtain ⟨Z₀, hZ₀⟩ : ∃ Z₀, Z₀ = (2 + 15 * B) * Y₀ + Cq := ⟨_, rfl⟩
    have z0 : 0 < Z₀ := by rw [hZ₀]; positivity
    rw [← hZ₀]
    have a5 : Cq * ε * τ ≤ Cq * ε * σ := by gcongr
    have a6 : ζ * τ ≤ ζ * σ := by gcongr
    have y4 : |X₀| ≤ Z₀ := by
      have a1 : |μ * X₁| ≤ (2 + 15 * B) * 1 * Y₀ := by
        rw [abs_mul]
        gcongr
        exact l1.trans (by gcongr; linarith)
      have a2 : Cq * ε * τ ≤ Cq * 1 * 1 := by gcongr
      have a3 : X₀ = (X₀ + μ * X₁) - μ * X₁ := by ring
      rw [a3, hZ₀]
      refine (abs_sub _ _).trans ?_
      linarith
    constructor
    · rw [show X₀ + μ * X₁ + W - σ = (X₀ + μ * X₁) + (W - σ) by ring]
      refine (abs_add_le _ _).trans ?_
      linarith
    · have e' : β * X₀ + μ' * X₁ - W - D₀ + σ =
          (X₀ + μ * X₁) + (β - 1) * X₀ + (μ' - μ) * X₁ - (W - σ) - D₀ := by ring
      have a1 : |(β - 1) * X₀| ≤ ζ * τ * Z₀ := by
        rw [abs_mul]
        gcongr
      have a2 : |(μ' - μ) * X₁| ≤ (2 + 5 * B) * (ζ * τ) * Y₀ := by
        rw [abs_mul]
        gcongr
      have a3 : ζ * τ * Z₀ ≤ ζ * σ * Z₀ := by gcongr
      have a4 : (2 + 5 * B) * (ζ * τ) * Y₀ ≤ (2 + 5 * B) * (ζ * σ) * Y₀ := by gcongr
      rw [e']
      refine (abs_sub _ _).trans ?_
      refine (add_le_add (abs_sub _ _) le_rfl).trans ?_
      refine (add_le_add (add_le_add ((abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl))
        le_rfl) le_rfl).trans ?_
      linarith
  · intro h3 X₀ X₁ h1 h2 h0
    have a1 : |(β - 1) * X₀| ≤ ζ * τ * Y₀ := by
      rw [abs_mul]
      exact mul_le_mul l2 h1 (abs_nonneg _) zt0.le
    have a2 : |(μ' - μ) * X₁| ≤ (2 + 5 * B) * (ζ * τ) * Y₀ := by
      rw [abs_mul]
      exact mul_le_mul l4 h2 (abs_nonneg _) (by positivity)
    have a3 : ζ * ((3 + 5 * B) * Y₀ + 1) * τ ≤ 1 * τ := by gcongr
    linarith [(abs_le.1 a1).2, (abs_le.1 a2).2, (abs_le.1 l3).1]

/-- The widths of the strips. -/
lemma width_num {K₀ u τ ζ : ℝ} (hK₀ : 0 < K₀) (hu : 0 < u) (hτ : 0 < τ) (h : |u - τ| ≤ ζ * τ)
    (hζ : ζ ≤ 1 / 4) (h6 : 6 * K₀ * τ ≤ 1) : 0 < Unit.W K₀ τ ∧ τ ≤ Unit.W K₀ τ ∧
    τ ≤ Unit.W K₀ u ∧ |Unit.W K₀ u - Unit.W K₀ τ| ≤ ζ * Unit.W K₀ τ := by
  obtain ⟨t, -, -, w1, -, -, w2, -⟩ := Unit.compare hK₀ hu hτ h
  obtain ⟨-, -, -, -, -, w3, w4, -⟩ := Unit.spec hK₀ hτ 0
  obtain ⟨-, -, -, -, -, w5, w6, -⟩ := Unit.spec hK₀ hu 0
  have w7 := Unit.τ_le_w hK₀ hτ 0 h6 (by rw [sub_self, abs_zero]; positivity)
  have w8 := Unit.τ_le_w hK₀ hu 0 h6 (h.trans (by gcongr))
  rw [w3] at w7
  rw [w5] at w8
  refine ⟨w4, w7, w8, ?_⟩
  rw [w1, show t ^ 4 * Unit.W K₀ τ - Unit.W K₀ τ = (t ^ 4 - 1) * Unit.W K₀ τ by ring, abs_mul,
    abs_of_pos w4]
  gcongr

/-- The constant, and the conditions on `ε`. -/
lemma const_T {c5 c1 C Cq B Y₀ : ℝ} (h5 : 0 < c5) (h1 : 0 < c1) (hC : 0 < C) (hq : 0 < Cq)
    (hB : 1 ≤ B) (hY : 0 < Y₀) : ∃ T : ℝ, 0 < T ∧ C ≤ T ∧ ∀ ε, 0 < ε → T * ε ≤ 1 →
    (c5 * ε ≤ 1 / 4 ∧ c1 * ε ≤ 1 / 4 ∧ ε ≤ 1 ∧ C * ε ≤ 1 / 2) ∧ c5 * ε * ((3 + 5 * B) * Y₀ + 1) ≤
    1 ∧ (5 + 20 * B) * (c5 * ε) ≤ T * ε ∧ c5 * ε + Cq * ε ≤ T * ε ∧ Cq * ε +
    c5 * ε * ((2 + 15 * B) * Y₀ + Cq) + (2 + 5 * B) * (c5 * ε) * Y₀ + 2 * (c5 * ε) ≤ T * ε := by
  obtain ⟨S₁, hS₁⟩ : ∃ S₁, S₁ = (5 + 20 * B) * c5 := ⟨_, rfl⟩
  obtain ⟨S₃, hS₃⟩ :
      ∃ S₃, S₃ = Cq + c5 * ((2 + 15 * B) * Y₀ + Cq) + (2 + 5 * B) * c5 * Y₀ + 2 * c5 := ⟨_, rfl⟩
  obtain ⟨S₄, hS₄⟩ : ∃ S₄, S₄ = c5 * ((3 + 5 * B) * Y₀ + 1) := ⟨_, rfl⟩
  have p1 : 0 < S₁ := by rw [hS₁]; positivity
  have p3 : 0 < S₃ := by rw [hS₃]; positivity
  have p4 : 0 < S₄ := by rw [hS₄]; positivity
  obtain ⟨T, hT⟩ : ∃ T, T = 4 * c5 + 4 * c1 + 1 + 2 * C + S₁ + (c5 + Cq) + S₃ + S₄ := ⟨_, rfl⟩
  refine ⟨T, by linarith, by linarith, fun ε ε0 h ↦ ?_⟩
  have key : ∀ q, q ≤ T → q * ε ≤ T * ε := fun q hq ↦ mul_le_mul_of_nonneg_right hq ε0.le
  have a1 := key (4 * c5) (by linarith)
  have a2 := key (4 * c1) (by linarith)
  have a3 := key 1 (by linarith)
  have a4 := key (2 * C) (by linarith)
  have a5 := key S₁ (by linarith)
  have a6 := key (c5 + Cq) (by linarith)
  have a7 := key S₃ (by linarith)
  have a8 := key S₄ (by linarith)
  clear hT key
  refine ⟨⟨by linarith, by linarith, by linarith, by linarith⟩, le_trans (le_of_eq ?_) (a8.trans h),
    le_trans (le_of_eq ?_) a5, le_trans (le_of_eq ?_) a6, le_trans (le_of_eq ?_) a7⟩
  · rw [hS₄]; ring
  · rw [hS₁]; ring
  · ring
  · rw [hS₃]; ring

/-- From the estimates in edge units to the ones for the lines. -/
lemma edge_of_num (M : MeshOK κ K N x Y) {r : ℝ} {P : Dart N x Y → ℝ²} {m s : Dart N x Y → ℝ}
    {K₀ T ε ζ τ σ B Y₀ Cq : ℝ} {e h : Dart N x Y} {ν : ℝ} (hS : Side M e h ν)
    (hm : |m e| ≤ 1 / 2) (hY₀ : Y₀ = 2 * cQ κ K + 1) (hB : 1 ≤ B) (hCq : 0 < Cq)
    (ζ0 : 0 < ζ) (ζ1 : ζ ≤ 1 / 4) (ε0 : 0 < ε) (ε1 : ε ≤ 1) (hτ : 0 < τ) (hτ1 : τ ≤ 1)
    (hσ : τ ≤ σ) (hW : τ ≤ Unit.W K₀ ((nums M F V g r m s e).b 0))
    (w9 : |Unit.W K₀ ((nums M F V g r m s e).b 0) - σ| ≤ ζ * σ)
    (l1 : |mm M F V g r m s e ν| ≤ (2 + 15 * B) * ζ) (l2 : |tB M F V g r m s e - 1| ≤ ζ * τ)
    (l3 : |Lift.D₀ ((nums M F V g r m s e).b 0) (nums M F V g r m s e).c| ≤ ζ * τ)
    (l4 : |mB M F V g r m s e ν - mm M F V g r m s e ν| ≤ (2 + 5 * B) * (ζ * τ))
    (y1 : |ctr P m e h 1| ≤ Y₀)
    (y3 : |ctr P m e h 0 + mm M F V g r m s e ν * ctr P m e h 1| ≤ Cq * ε * τ)
    (t1 : ζ * ((3 + 5 * B) * Y₀ + 1) ≤ 1) (t2 : (5 + 20 * B) * ζ ≤ T * ε) (t3 : ζ + Cq * ε ≤ T * ε)
    (t4 : Cq * ε + ζ * ((2 + 15 * B) * Y₀ + Cq) + (2 + 5 * B) * ζ * Y₀ + 2 * ζ ≤ T * ε) :
    EdgeOK M F V g r m s K₀ T ε σ P e h ν := by
  have hQ := cQ_pos M
  obtain ⟨v0, v1, v2⟩ := e.dir_spec M
  obtain ⟨I1, I2⟩ :=
    edge_num hB (by rw [hY₀]; positivity : 0 < Y₀) hCq ζ0 ζ1 ε0 ε1 hτ hτ1 hσ hW w9 l1 l2 l3 l4
  obtain ⟨I3, I4⟩ := I1 _ _ y1 y3
  have σ0 : 0 < σ := hτ.trans_le hσ
  have n1' : ‖J e.dir‖ = 1 := by rw [Confinement.norm_J, v1]
  have hzt : ζ * τ ≤ ζ := mul_le_of_le_one_right ζ0.le hτ1
  have b0 : 0 < B * ζ := by positivity
  have eqs := line_eq (F := F) (V := V) (g := g) (r := r) (m := m) (s := s) (K₀ := K₀) M e ν
  have euc : eu m e (h.z + P h) = ctr P m e h := rfl
  clear I1 y1 y3
  refine ⟨?_, ?_, ?_, ?_, fun z hz h0 ↦ ?_⟩
  · rw [Dart.nA, add_sub_cancel_left, norm_smul, n1', mul_one, Real.norm_eq_abs]
    refine l1.trans (le_trans ?_ t2)
    linarith
  · have e' : Dart.nB M F V g r m s e ν - e.dir = (tB M F V g r m s e - 1) • e.dir +
        (mm M F V g r m s e ν + (mB M F V g r m s e ν - mm M F V g r m s e ν)) • J e.dir := by
      rw [Dart.nB]
      module
    rw [e']
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul, norm_smul, n1', v1, mul_one, mul_one, Real.norm_eq_abs, Real.norm_eq_abs]
    have a1 := (abs_add_le _ _).trans (add_le_add l1 l4)
    have a2 : (2 + 5 * B) * (ζ * τ) ≤ (2 + 5 * B) * ζ := by gcongr
    linarith
  · rw [(eqs _).1, euc, mul_comm σ, ← mul_sub, abs_mul, abs_norm, mul_comm (T * ε * σ)]
    gcongr
    exact I3.trans (by gcongr)
  · rw [(eqs _).2, euc, mul_comm σ, ← mul_add, abs_mul, abs_norm, mul_comm (T * ε * σ)]
    gcongr
    exact I4.trans (by gcongr)
  · rw [(eqs z).2] at h0
    rw [(eqs z).1]
    refine mul_pos v0 (I2 t1 _ _ ?_ ?_ (nonneg_of_mul_nonneg_right h0 v0))
    · rw [hY₀]; exact eu_le M hS hm hz 0
    · rw [hY₀]; exact eu_le M hS hm hz 1

/-- **Every side of an edge is admissible.** -/
theorem edge_ok (κ K B C : ℝ) (hκ : 0 < κ) (hK : 1 ≤ K) (hB : 1 ≤ B)
    (hC : 0 < C) : ∃ T : ℝ, 0 < T ∧ C ≤ T ∧ ∀ (δ Cδ a₀ K₀ r : ℝ) (F : ℝ² → ℝ) (V : ℝ² → ℝ²)
    (R : Region) (N : ℕ) (x : Key × ℕ → ℝ) (Y : Coord R.β R.A a₀) (G : ℝ² → ℝ) (Z : ℝ² → ℝ²)
    (g : Fc R.β R.A a₀ → ℝ²) (A : Fc R.β R.A a₀ → ℝ² →L[ℝ] ℝ²) (M : MeshOK κ K N x Y)
    (P : Dart N x Y → ℝ²) (m s : Dart N x Y → ℝ), Good δ Cδ a₀ F V R → ScalarOK B a₀ F R Y G g →
    (∀ q, ∀ z ∈ tri (Y.S q), Z z = V (Y.S q 0) + A q (z - Y.S q 0)) →
    (∀ q d, ⟪A q d, d⟫ = ⟪g q, d⟫ ^ 2) → 0 ≤ r → r < 1 → Junctions M F V G g r (C * (δ + a₀)) P
    m s → T * (δ + a₀) ≤ 1 → 1 ≤ K₀ → 6 * K₀ * (1 - r ^ 2) ≤ 1 → ∀ (e h : Dart N x Y) (ν : ℝ),
    Side M e h ν → EdgeOK M F V g r m s K₀ T (δ + a₀) (Unit.W K₀ (1 - r ^ 2)) P e h ν := by
  obtain ⟨hQ, k1, k2, k4, k5⟩ := const_pos hκ hK hB hC
  have hY0 : 0 < 2 * cQ κ K + 1 := by positivity
  have q0 : 0 < 8 * c₄ κ K B * (2 * cQ κ K + 1) * c₁ κ K B C := by positivity
  obtain ⟨T, T0, T1, HT⟩ := const_T k5 k1 hC q0 hB hY0
  refine ⟨T, T0, T1, ?_⟩
  intro δ Cδ a₀ K₀ r F V R N x Y G Z g A M P m s hG S hZ hA hr0 hr1 Ju hTε hK₁ hK₂ e h ν hS
  obtain ⟨ε0, -⟩ := sum_pos hG S M
  obtain ⟨⟨s5, e1, eε, eC⟩, t1, t2, t3, t4⟩ := HT _ ε0 hTε
  have hτ : 0 < 1 - r ^ 2 := by nlinarith
  have hτ1 : 1 - r ^ 2 ≤ 1 := by linarith [sq_nonneg r]
  obtain ⟨n1, n2, n3, n4, n5, n6, n7, n8⟩ := nums_small hG M S Ju hC hr0 hr1 s5 e
  obtain ⟨cr1, -, cr3, -⟩ := crease M S hZ hA hS
  obtain ⟨y1, y2⟩ := center_eq hG M S Ju hC hr0 hr1 s5 hS cr1 (cr3 (m e))
  have hν : |ν| = 1 := by rcases hS with ⟨rfl, -⟩ | ⟨rfl, -⟩ <;> simp
  have ζ0 : 0 < c₅ κ K B C * (δ + a₀) := by positivity
  obtain ⟨l1, l2, l3, l4⟩ := line_num ζ0.le s5 hτ hτ1 n1 n3 n4 n6 n2 n5 n8 hν
  obtain ⟨w4, w7, w8, w9⟩ := width_num (by linarith : 0 < K₀) ((half_pos hτ).trans n7) hτ n1 s5 hK₂
  refine edge_of_num M hS (((Ju.small e).2.1).trans eC) rfl hB q0 ζ0 s5 ε0 eε hτ hτ1 w7 w8 w9
    (l1.trans (le_of_eq (by ring))) l2 l3 l4 y1 (y2.trans ?_) t1 t2 t3 t4
  have : (c₁ κ K B C * (δ + a₀)) ^ 2 ≤ c₁ κ K B C * (δ + a₀) := by
    rw [pow_two]
    exact mul_le_of_le_one_left (by positivity) (by linarith)
  calc _ ≤ 8 * c₄ κ K B * (2 * cQ κ K + 1) * (c₁ κ K B C * (δ + a₀)) * (1 - r ^ 2) := by gcongr
    _ = _ := by ring

end Dyadic.Dart

end Confinement
