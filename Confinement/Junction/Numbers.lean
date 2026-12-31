/-
Copyright (c) 2026 Sergio Conti, Francesco Maggi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sergio Conti, Francesco Maggi
-/
import Confinement.Junction.Crease

/-!
# The numbers of an edge and the position of the junctions

[CM], Sections 6.1 and 6.4. The numbers `p₁, p₂, h, ω, u, u₂` of an edge are the coefficients of
`nums`. We have `u = τ (1 + O(ζ))`, and the other ones are bounded by `C ζ τ` (`nums_small`). The
centers of the junctions on both sides are on the axis of the strip, up to a term of order `ζ²`,
since the direction (4.5) is not symmetric in the two sites (`center_eq`).
-/

open Set Metric
open scoped RealInnerProductSpace

namespace Confinement

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)

open GFrame (J inner_two)

namespace Dyadic.Dart

variable {δ Cδ a₀ κ K B : ℝ} {F : ℝ² → ℝ} {V : ℝ² → ℝ²} {R : Region} {N : ℕ} {x : Key × ℕ → ℝ}
  {Y : Coord R.β R.A a₀} {G : ℝ² → ℝ} {g : Fc R.β R.A a₀ → ℝ²}

/-- The cut. -/
noncomputable def cut (m : Dart N x Y → ℝ) (e : Dart N x Y) : ℝ² := e.cutPt (m e)

/-- The pair of the second site relative to the one of the first site, at the cut. -/
noncomputable def relC (M : MeshOK κ K N x Y) (F : ℝ² → ℝ) (V : ℝ² → ℝ²)
    (g : Fc R.β R.A a₀ → ℝ²) (r : ℝ) (m s : Dart N x Y → ℝ) (e : Dart N x Y) : Aff :=
  SiteJet.rel r (e.ja K F V s) (e.nxt.ja K F V s) (e.cut m) (e.val F g (e.cut m)) (slp M g e)

/-- **The numbers of the edge**: `p = (p₁, p₂)`, `c = h`, `ω`, `b = (u, u₂)`. -/
noncomputable def nums (M : MeshOK κ K N x Y) (F : ℝ² → ℝ) (V : ℝ² → ℝ²)
    (g : Fc R.β R.A a₀ → ℝ²) (r : ℝ) (m s : Dart N x Y → ℝ) (e : Dart N x Y) : Aff :=
  eAff e.dir ‖e.vec‖ (R.β e.s₁) (relC M F V g r m s e)

/-- The slope of the crease in the units of the edge. It is zero for artificial edges. -/
noncomputable def dd (M : MeshOK κ K N x Y) (g : Fc R.β R.A a₀ → ℝ²) (r : ℝ)
    (e : Dart N x Y) : ℝ := r * jmp M g e / R.β e.s₁

/-- The slope `m_ν` of the axis on the side `ν`. -/
noncomputable def mm (M : MeshOK κ K N x Y) (F : ℝ² → ℝ) (V : ℝ² → ℝ²)
    (g : Fc R.β R.A a₀ → ℝ²) (r : ℝ) (m s : Dart N x Y → ℝ) (e : Dart N x Y) (ν : ℝ) : ℝ :=
  (nums M F V g r m s e).b 1 / (nums M F V g r m s e).b 0 -
    ν * Lift.cc ((nums M F V g r m s e).b 0) (nums M F V g r m s e).c * dd M g r e

/-- The constant in `SiteJet.At` for the cut. -/
noncomputable def c₄ (κ K B : ℝ) : ℝ := 12 * B * (1 + cQ κ K)

/-- The constant for the numbers of the edge. -/
noncomputable def c₅ (κ K B C : ℝ) : ℝ := 8 * c₄ κ K B ^ 2 * c₁ κ K B C

/-- The center of the junction in the coordinates of the edge. -/
noncomputable def ctr (P : Dart N x Y → ℝ²) (m : Dart N x Y → ℝ)
    (e h : Dart N x Y) : ℝ² := ‖e.vec‖⁻¹ • fr e.dir (h.z + P h - e.cut m)

section

variable (hG : Good δ Cδ a₀ F V R) (M : MeshOK κ K N x Y) (S : ScalarOK B a₀ F R Y G g) {r C : ℝ}
  {P : Dart N x Y → ℝ²} {m s : Dart N x Y → ℝ} (Ju : Junctions M F V G g r (C * (δ + a₀)) P m s)

include hG S M

lemma consts (hC : 0 < C) : 0 < δ + a₀ ∧ 0 < c₁ κ K B C ∧ C ≤ c₁ κ K B C ∧ 0 < cQ κ K ∧
    12 ≤ c₄ κ K B ∧ c₁ κ K B C ≤ c₅ κ K B C := by
  obtain ⟨p1, p2⟩ := sum_pos hG S M
  have hQ := cQ_pos M
  have hB := S.one_le
  have h1 : 0 < cE K B * (1 + cQ κ K) := by positivity
  have h2 : 0 < c₁ κ K B C := by rw [c₁]; positivity
  have h3 : 12 ≤ c₄ κ K B := by rw [c₄]; nlinarith [mul_pos (by linarith : 0 < B) hQ]
  refine ⟨p1, h2, by rw [c₁]; linarith, hQ, h3, ?_⟩
  rw [c₅]
  exact le_mul_of_one_le_left h2.le (by nlinarith)

include Ju

omit hG S in
/-- The two darts of an edge have the same sites. -/
lemma op_sites (e : Dart N x Y) : (e.op M).ja K F V s = e.nxt.ja K F V s ∧
    (e.op M).nxt.ja K F V s = e.ja K F V s ∧ (e.op M).cut m = e.cut m := by
  obtain ⟨o1, o2, -⟩ := e.op_spec M
  have s1 : s (e.op M) = s e.nxt := Ju.site _ _ o1
  have s2 : s (e.op M).nxt = s e := Ju.site _ _ o2
  refine ⟨?_, ?_, ?_⟩
  · change (sjet F V R _ (e.op M).s₁).rot (R.β (e.op M).s₁ ^ 2 * s (e.op M)) =
      (sjet F V R _ e.s₂).rot (R.β e.s₂ ^ 2 * s e.nxt)
    rw [o1, s1]
  · change (sjet F V R _ (e.op M).s₂).rot (R.β (e.op M).s₂ ^ 2 * s (e.op M).nxt) =
      (sjet F V R _ e.s₁).rot (R.β e.s₁ ^ 2 * s e)
    rw [o2, s2]
  · rw [cut, Ju.edge, cutPt_op, cut]

/-- The cut and the given pair there. -/
theorem at_cut (hC : 0 < C) (hs : c₁ κ K B C * (δ + a₀) ≤ 1 / 4) (e : Dart N x Y) :
    ‖e.cut m - e.s₁‖ ≤ ‖e.vec‖ ∧ |jmp M g e| ≤ 5 * B * R.β e.s₁ ∧
    SiteJet.At (c₄ κ K B) (R.β e.s₁) ‖e.vec‖ (e.ja K F V s) (e.nxt.ja K F V s) (e.cut m)
    (e.val F g (e.cut m)) (slp M g e) := by
  obtain ⟨p1, p2, p3, hQ, h12, -⟩ := consts (C := C) hG M S hC
  obtain ⟨v0, v1, v2⟩ := e.dir_spec M
  have hK := M.one_le
  have hB := S.one_le
  obtain ⟨-, l2⟩ := e.len_vec M
  have hl := e.len_pos
  have hm : |m e| ≤ 1 / 4 := (Ju.small e).2.1.trans ((mul_le_mul_of_nonneg_right p3 p1.le).trans hs)
  have hm' := abs_le.1 hm
  have n1 : ‖e.cut m - e.s₁‖ ≤ ‖e.vec‖ := by
    rw [cut, cutPt, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg (by linarith)]
    exact mul_le_of_le_one_left v0.le (by linarith)
  have n2 : ‖e.cut m - e.s₂‖ ≤ ‖e.vec‖ := by
    have : e.cut m - e.s₂ = (m e - 1 / 2) • e.vec := by
      rw [cut, cutPt, vec]
      module
    rw [this, norm_smul, Real.norm_eq_abs]
    refine mul_le_of_le_one_left v0.le ?_
    rw [abs_le]
    constructor <;> linarith
  have hv := e.edge_le M
  change ‖e.vec‖ ≤ _ at hv
  obtain ⟨d1, d2, d3, -⟩ := close hG M S Ju hC hs e
  obtain ⟨t1, t2⟩ := at_first hG M S hC hs e (s := s) (O := e.cut m)
      (n1.trans (hv.trans (by nlinarith [mul_pos (by linarith : 0 < K) hl])))
  obtain ⟨-, t3⟩ := at_first hG M S hC hs (e.op M) (s := s) (O := (e.op M).s₁) (by
    rw [sub_self, norm_zero]
    have := (e.op M).len_pos
    positivity)
  rw [(op_sites M Ju e).1, (e.op_spec M).1] at t3
  have hD2 : R.β e.s₂ ≤ 2 * R.β e.s₁ := by
    have h1 := (abs_le.1 d2).2
    have h2 : R.β e.s₂ / R.β e.s₁ ≤ 2 := by
      by_contra h3
      nlinarith
    rwa [div_le_iff₀ d1] at h2
  have t4 : ‖g (e.op M).q - (e.ja K F V s).p‖ ≤ 7 * B * R.β e.s₁ := by
    have k1 : ‖(e.nxt.ja K F V s).p - (e.ja K F V s).p‖ ≤ 1 * R.β e.s₁ :=
      d3.p.trans (by gcongr; linarith)
    have k2 : g (e.op M).q - (e.ja K F V s).p =
        (g (e.op M).q - (e.nxt.ja K F V s).p) + ((e.nxt.ja K F V s).p - (e.ja K F V s).p) := by abel
    rw [k2]
    refine (norm_add_le _ _).trans ?_
    have k3 : 3 * B * R.β e.s₂ ≤ 3 * B * (2 * R.β e.s₁) := by gcongr
    have k4 : 1 * R.β e.s₁ ≤ B * R.β e.s₁ := by gcongr
    linarith
  refine ⟨n1, ?_,
    ⟨by linarith, n2.trans (le_mul_of_one_le_left v0.le (by linarith)), t1.trans ?_, ?_⟩⟩
  · rw [jmp, abs_div, abs_two, div_le_iff₀ (by norm_num)]
    refine (abs_real_inner_le_norm _ _).trans ?_
    rw [norm_J, v1, one_mul]
    have k2 :
        g e.q - g (e.op M).q = (g e.q - (e.ja K F V s).p) - (g (e.op M).q - (e.ja K F V s).p) := by
      abel
    rw [k2]
    refine (norm_sub_le _ _).trans ?_
    linarith
  · calc _ ≤ 12 * B * R.β e.s₁ * (cQ κ K * ‖e.vec‖) := by gcongr
      _ = 12 * B * cQ κ K * (R.β e.s₁ * ‖e.vec‖) := by ring
      _ ≤ 12 * B * (1 + cQ κ K) * (R.β e.s₁ * ‖e.vec‖) := by gcongr; linarith
      _ = _ := by rw [c₄]; ring
  · have k2 : slp M g e - (e.ja K F V s).p =
        (1 / 2 : ℝ) • ((g e.q - (e.ja K F V s).p) + (g (e.op M).q - (e.ja K F V s).p)) := by
      rw [slp]
      module
    rw [k2, norm_smul, Real.norm_of_nonneg (by norm_num)]
    have k3 := norm_add_le (g e.q - (e.ja K F V s).p) (g (e.op M).q - (e.ja K F V s).p)
    have k4 : 5 * B * R.β e.s₁ ≤ c₄ κ K B * R.β e.s₁ := by
      gcongr
      rw [c₄]
      nlinarith [mul_pos (by linarith : 0 < B) hQ]
    linarith

/-- **The size of the numbers of the edge.** -/
theorem nums_small (hC : 0 < C) (hr0 : 0 ≤ r) (hr1 : r < 1) (hs : c₅ κ K B C * (δ + a₀) ≤ 1 / 4)
  (e : Dart N x Y) :
    let E := nums M F V g r m s e
    let η := c₅ κ K B C * (δ + a₀)
    |E.b 0 - (1 - r ^ 2)| ≤ η * (1 - r ^ 2) ∧ |E.b 1| ≤ η * (1 - r ^ 2) ∧
    |E.p 0| ≤ η * (1 - r ^ 2) ∧ |E.p 1| ≤ η * (1 - r ^ 2) ∧ |E.c| ≤ η * (1 - r ^ 2) ∧
    |E.ω| ≤ η * (1 - r ^ 2) ∧ (1 - r ^ 2) / 2 < E.b 0 ∧ |dd M g r e| ≤ 5 * B := by
  intro E η
  obtain ⟨p1, p2, p3, hQ, h12, h5⟩ := consts (C := C) hG M S hC
  obtain ⟨v0, v1, v2⟩ := e.dir_spec M
  have hs1 : c₁ κ K B C * (δ + a₀) ≤ 1 / 4 := (mul_le_mul_of_nonneg_right h5 p1.le).trans hs
  obtain ⟨d1, -, d3, -⟩ := close hG M S Ju hC hs1 e
  obtain ⟨-, t2, t3⟩ := at_cut hG M S Ju hC hs1 e
  have hτ : 0 < 1 - r ^ 2 := by nlinarith
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := eAff_small hr0 hr1 v1 d3 t3 v2.symm (E := E) rfl
  have eη : 8 * c₄ κ K B ^ 2 * (c₁ κ K B C * (δ + a₀)) = η := by
    change _ = c₅ κ K B C * (δ + a₀)
    rw [c₅]
    ring
  rw [eη] at h1 h2 h3 h4 h5 h6
  refine ⟨h1, h2, h3, h4, h5, h6, ?_, ?_⟩
  · have k1 := (abs_le.1 h1).1
    have k2 : η * (1 - r ^ 2) ≤ 1 / 4 * (1 - r ^ 2) := mul_le_mul_of_nonneg_right hs hτ.le
    linarith
  · rw [dd, abs_div, abs_of_pos d1, div_le_iff₀ d1, abs_mul, abs_of_nonneg hr0]
    exact (mul_le_of_le_one_left (abs_nonneg _) hr1.le).trans t2

/-- **The center of the junction is close to the axis of the strip**, [CM], Section 6.4. -/
theorem center_eq (hC : 0 < C) (hr0 : 0 ≤ r) (hr1 : r < 1) (hs : c₅ κ K B C * (δ + a₀) ≤ 1 / 4)
    {e h : Dart N x Y} {ν : ℝ} (H : Side M e h ν)
    (hc : g h.q = slp M g e + (ν * jmp M g e) • J e.dir)
    (hv : h.val F g (e.cut m) = e.val F g (e.cut m)) :
    |ctr P m e h 1| ≤ 2 * cQ κ K + 1 ∧ |ctr P m e h 0 + mm M F V g r m s e ν * ctr P m e h 1| ≤
    8 * c₄ κ K B * (2 * cQ κ K + 1) * (c₁ κ K B C * (δ + a₀)) ^ 2 * (1 - r ^ 2) := by
  obtain ⟨p1, p2, p3, hQ, h12, h5⟩ := consts (C := C) hG M S hC
  obtain ⟨v0, v1, v2⟩ := e.dir_spec M
  have hs1 : c₁ κ K B C * (δ + a₀) ≤ 1 / 4 := (mul_le_mul_of_nonneg_right h5 p1.le).trans hs
  have hCs : C * (δ + a₀) ≤ 1 :=
    (mul_le_mul_of_nonneg_right p3 p1.le).trans (hs1.trans (by norm_num))
  obtain ⟨d1, -, d3, -⟩ := close hG M S Ju hC hs1 e
  obtain ⟨-, -, t3⟩ := at_cut hG M S Ju hC hs1 e
  obtain ⟨-, -, -, -, -, -, n7, -⟩ := nums_small hG M S Ju hC hr0 hr1 hs e
  have hτ : 0 < 1 - r ^ 2 := by nlinarith
  have hcut : h.cut m = e.cut m := by
    rcases H with ⟨-, rfl⟩ | ⟨-, rfl⟩
    · rfl
    · exact (op_sites M Ju e).2.2
  have hvec : ‖h.vec‖ = ‖e.vec‖ := by
    rcases H with ⟨-, rfl⟩ | ⟨-, rfl⟩
    · rfl
    · rw [vec_op, norm_neg]
  -- the distance to the cut
  obtain ⟨y, hy⟩ : ∃ y, y = h.z + P h - e.cut m := ⟨_, rfl⟩
  have ny : ‖y‖ ≤ (2 * cQ κ K + 1) * ‖e.vec‖ := by
    have k1 := center M Ju hCs h
    have k2 := (at_cut hG M S Ju hC hs1 h).1
    have k3 := (h.len_vec M).2
    rw [hvec] at k2 k3
    rw [hcut] at k2
    have k4 : y = (h.z + P h - h.s₁) - (e.cut m - h.s₁) := by rw [hy]; abel
    rw [k4]
    refine (norm_sub_le _ _).trans ?_
    linarith
  -- the equation for the axis
  have ax : ⟪SiteJet.axis r (h.ja K F V s) (h.nxt.ja K F V s) (e.cut m) (e.val F g (e.cut m)) 0
      (g h.q), y⟫ = 0 := by
    have k1 := Ju.axis h
    have k2 : h.val F g (h.cut m) = G h.s₁ + (1 / 2 + m h) * ⟪g h.q, h.vec⟫ := by
      rw [cut, cutPt, val_add, (h.val_mem M S).1, real_inner_smul_right]
    rw [← hv, ← hcut, k2, hy, ← hcut]
    exact k1
  have key : ∃ η, |η| ≤ 4 * c₄ κ K B * (2 * cQ κ K + 1) * (c₁ κ K B C * (δ + a₀)) ^ 2 *
      (1 - r ^ 2) ^ 2 * (R.β e.s₁ ^ 2 * ‖e.vec‖ ^ 2) ∧ ⟪SiteJet.axis r (e.ja K F V s)
      (e.nxt.ja K F V s) (e.cut m) (e.val F g (e.cut m)) 0 (g h.q), y⟫ = η := by
    rcases H with ⟨-, rfl⟩ | ⟨-, rfl⟩
    · exact ⟨0, by rw [abs_zero]; positivity, ax⟩
    · refine ⟨_, ?_, rfl⟩
      rw [(op_sites M Ju e).1, (op_sites M Ju e).2.1, SiteJet.axis_symm, inner_add_left,
        inner_neg_left] at ax
      rw [neg_add_eq_zero.1 ax]
      obtain ⟨-, c2, -, -⟩ := SiteJet.rel_small r d3 t3 hr0 hr1.le
      change |(e.nxt.ja K F V s).fG r _ _ - (e.ja K F V s).fG r _ _| ≤ _ at c2
      have hζ := d3.ζ_nonneg
      rw [real_inner_smul_left, real_inner_smul_left, abs_mul, abs_mul, abs_mul, abs_two,
        abs_of_nonneg (by linarith : 0 ≤ 1 - r)]
      have k1 := (abs_real_inner_le_norm ((e.nxt.ja K F V s).p - (e.ja K F V s).p) y).trans
        (mul_le_mul d3.p ny (norm_nonneg _) (by positivity))
      have k2 : 1 - r ≤ 1 - r ^ 2 := by nlinarith
      have k3 : 0 ≤ 1 - r := by linarith
      calc
        _ ≤ 2 * ((1 - r ^ 2) * (2 * c₄ κ K B * (c₁ κ K B C * (δ + a₀)) * R.β e.s₁ * ‖e.vec‖)) *
            ((1 - r ^ 2) * (c₁ κ K B C * (δ + a₀) * R.β e.s₁ * ((2 * cQ κ K + 1) * ‖e.vec‖))) := by
          gcongr
        _ = _ := by ring
  obtain ⟨η, h1, h2⟩ := key
  rw [hc, hy] at h2
  have h3 :=
    axis_pos (δ := jmp M g e) (ν := ν) v1 v0 d1 (E := nums M F V g r m s e) rfl (by linarith) h2
  have ec : ctr P m e h = ‖e.vec‖⁻¹ • fr e.dir (h.z + P h - e.cut m) := rfl
  rw [← ec] at h3
  refine ⟨?_, ?_⟩
  · refine (PiLp.norm_apply_le (ctr P m e h) 1).trans ?_
    rw [ec, norm_smul, norm_fr v1, norm_inv, norm_norm, inv_mul_le_iff₀ v0, ← hy, mul_comm]
    exact ny
  · have e4 : ctr P m e h 0 + mm M F V g r m s e ν * ctr P m e h 1 =
        η / (R.β e.s₁ ^ 2 * ‖e.vec‖ ^ 2 * (nums M F V g r m s e).b 0) := by
      rw [h3, mm, dd]
      ring
    have u0 : 0 < (nums M F V g r m s e).b 0 := by linarith
    rw [e4, abs_div, abs_of_pos (by positivity :
      0 < R.β e.s₁ ^ 2 * ‖e.vec‖ ^ 2 * (nums M F V g r m s e).b 0), div_le_iff₀ (by positivity)]
    refine h1.trans ?_
    have k0 : 0 < c₄ κ K B := by linarith
    calc
      _ = 8 * c₄ κ K B * (2 * cQ κ K + 1) * (c₁ κ K B C * (δ + a₀)) ^ 2 * (1 - r ^ 2) *
          (R.β e.s₁ ^ 2 * ‖e.vec‖ ^ 2 * ((1 - r ^ 2) / 2)) := by ring
      _ ≤ _ := by gcongr

end

end Dyadic.Dart

end Confinement
