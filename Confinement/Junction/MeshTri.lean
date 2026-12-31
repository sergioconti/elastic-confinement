/-
Copyright (c) 2026 Sergio Conti, Francesco Maggi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sergio Conti, Francesco Maggi
-/
import Confinement.Junction.MeshStrip

/-!
# The triangles of the mesh

[CM], Section 7.1. The number of teeth of an edge is such that the size of a half tooth is close to
a fixed small multiple of `a₀ β / A`, which is the length scale of the mesh. Since `β` is almost
constant in a triangle, the triangles of the mesh are admissible references. At a corner the strips
of both sides agree to first order with the pair of the site.
-/

open Set Metric Filter Topology
open scoped RealInnerProductSpace

namespace Confinement

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)

open GFrame (J inner_two)

namespace Dyadic.Dart

variable {a₀ κ K B : ℝ} {F : ℝ² → ℝ} {V : ℝ² → ℝ²} {R : Region} {N : ℕ} {x : Key × ℕ → ℝ}
  {Y : Coord R.β R.A a₀} {G : ℝ² → ℝ} {Z : ℝ² → ℝ²} {g : Fc R.β R.A a₀ → ℝ²}
  {A : Fc R.β R.A a₀ → ℝ² →L[ℝ] ℝ²}

/-! ### The number of teeth -/

/-- The length scale of the mesh at the first site. -/
noncomputable def lu (e : Dart N x Y) : ℝ := a₀ * R.β e.s₁ / R.A

/-- The edge `e` has `2 n + 1` teeth, and the size of a half tooth is close to `d₀` in units of the
mesh. -/
def Teeth (d₀ d₁ : ℝ) (e : Dart N x Y) (n : ℕ) : Prop :=
  |‖e.vec‖ / (d₀ * e.lu) / (2 * n + 1) - 1| ≤ d₁

lemma lu_spec {δ Cδ : ℝ} (hG : Good δ Cδ a₀ F V R) (M : MeshOK κ K N x Y)
    (S : ScalarOK B a₀ F R Y G g) (e : Dart N x Y) :
    0 < e.lu ∧ e.len ≤ e.lu ∧ e.lu ≤ B * e.len := by
  have hA := M.hA
  have h1 := (size_S hG Y (e.mem_T₁ M)).2
  have h2 := S.size e.q _ (e.mem_T₁ M)
  have hl := e.len_pos
  have h3 : e.len ≤ e.lu := by rw [lu, le_div_iff₀ hA]; exact h1
  exact ⟨hl.trans_le h3, h3, by rw [lu, div_le_iff₀ hA]; exact h2⟩

/-- **The number of teeth.** It is bounded. -/
theorem exists_teeth {δ Cδ : ℝ} (hG : Good δ Cδ a₀ F V R) (M : MeshOK κ K N x Y)
    (S : ScalarOK B a₀ F R Y G g) {d₀ d₁ : ℝ} (h0 : 0 < d₀) (h1 : 0 < d₁) (h2 : d₁ ≤ 1)
    (h3 : 2 * K * B * d₀ ≤ κ * d₁) (e : Dart N x Y) : ∃ n : ℕ, n ≤ ⌈K / d₀⌉₊ ∧ Teeth d₀ d₁ e n := by
  obtain ⟨l0, l1, l2⟩ := lu_spec hG M S e
  have hK := M.one_le
  have hl := e.len_pos
  have v1 := e.edge_ge M
  have v2 := e.edge_le M
  change κ * e.len ≤ K * ‖e.vec‖ at v1
  change ‖e.vec‖ ≤ K * e.len at v2
  have hx : 2 / d₁ ≤ ‖e.vec‖ / (d₀ * e.lu) := by
    rw [div_le_div_iff₀ h1 (by positivity)]
    have k1 : K * (2 * (d₀ * e.lu)) ≤ K * (‖e.vec‖ * d₁) := by
      calc K * (2 * (d₀ * e.lu)) ≤ K * (2 * (d₀ * (B * e.len))) := by gcongr
        _ = 2 * K * B * d₀ * e.len := by ring
        _ ≤ κ * d₁ * e.len := by gcongr
        _ = κ * e.len * d₁ := by ring
        _ ≤ K * ‖e.vec‖ * d₁ := by gcongr
        _ = _ := by ring
    exact le_of_mul_le_mul_left k1 (by linarith)
  obtain ⟨n, hn, hn'⟩ := Jt.exists_teeth h1 h2 hx
  refine ⟨n, ?_, hn⟩
  have h4 : (n : ℝ) ≤ K / d₀ := by
    refine hn'.trans ?_
    rw [div_le_div_iff₀ (by positivity) h0]
    calc ‖e.vec‖ * d₀ ≤ K * e.lu * d₀ := by gcongr; exact v2.trans (by gcongr)
      _ = _ := by ring
  exact_mod_cast h4.trans (Nat.le_ceil _)

/-! ### The triangle -/

/-- The darts of a triangle. -/
def tr3 (h₀ : Dart N x Y) (i : Fin 3) : Dart N x Y := ![h₀, h₀.nxt, h₀.nxt.nxt] i

lemma tr3_succ (h₀ : Dart N x Y) (i : Fin 3) : tr3 h₀ (i + 1) = (tr3 h₀ i).nxt := by
  fin_cases i <;> rfl
lemma tr3_tri (h₀ : Dart N x Y) (i : Fin 3) : Tri h₀ (tr3 h₀ i) := by
  fin_cases i
  exacts [.inl rfl, .inr (.inl rfl), .inr (.inr rfl)]
lemma tr3_same (h₀ : Dart N x Y) (i : Fin 3) :
    (tr3 h₀ i).z = h₀.z ∧ (tr3 h₀ i).q = h₀.q ∧ (tr3 h₀ i).len = h₀.len := by
  fin_cases i <;> exact ⟨rfl, rfl, rfl⟩

/-- The corners. -/
def cor (h₀ : Dart N x Y) (i : Fin 3) : ℝ² := (tr3 h₀ i).s₁

lemma cor_succ (h₀ : Dart N x Y) (i : Fin 3) : cor h₀ (i + 1) = (tr3 h₀ i).s₂ := by
  rw [cor, tr3_succ]; rfl
lemma cor_vec (h₀ : Dart N x Y) (i : Fin 3) : cor h₀ (i + 1) - cor h₀ i = (tr3 h₀ i).vec := by
  rw [cor_succ]; rfl

/-- The edge of the side `i`, with one of the two orientations. -/
noncomputable def side (M : MeshOK κ K N x Y) (h₀ : Dart N x Y) (b : Fin 3 → Bool)
    (i : Fin 3) : Dart N x Y := bif b i then tr3 h₀ i else (tr3 h₀ i).op M

variable (M : MeshOK κ K N x Y)

lemma side_spec (h₀ : Dart N x Y) (b : Fin 3 → Bool)
    (i : Fin 3) : Side M (side M h₀ b i) (tr3 h₀ i) (bif b i then 1 else -1) := by
  rw [side]
  cases b i
  · exact .inr ⟨rfl, ((tr3 h₀ i).op_op M).symm⟩
  · exact .inl ⟨rfl, rfl⟩

lemma side_vec (h₀ : Dart N x Y) (b : Fin 3 → Bool)
    (i : Fin 3) : ‖(side M h₀ b i).vec‖ = ‖(tr3 h₀ i).vec‖ := by
  rw [side]
  cases b i
  · rw [Bool.cond_false, vec_op, norm_neg]
  · rfl

lemma side_mem (h₀ : Dart N x Y) (b : Fin 3 → Bool)
    (i : Fin 3) : (side M h₀ b i).s₁ ∈ tri (Y.S h₀.q) := by
  rw [side]
  cases b i
  · rw [Bool.cond_false, ((tr3 h₀ i).op_spec M).1]
    have := (tr3 h₀ i).nxt.mem_T₁ M
    change (tr3 h₀ i).s₂ ∈ tri (Y.S (tr3 h₀ i).q) at this
    rwa [(tr3_same h₀ i).2.1] at this
  · have := (tr3 h₀ i).mem_T₁ M
    rwa [(tr3_same h₀ i).2.1] at this

/-- The size of a half tooth in units of the junction. -/
noncomputable def ch (K d₀ : ℝ) (h₀ : Dart N x Y) : ℝ := d₀ * h₀.lu / (K * h₀.len)

/-- The parameters of the three strips are those of the reference. -/
lemma zM_eq (h₀ : Dart N x Y) (b : Fin 3 → Bool)
    (n : Fin 3 → ℕ) (c : ℝ) (ϑ : Fin 3 → Jn.P) (i : Fin 3) :
    zM K (n i) c h₀ (side M h₀ b i) (ϑ i) = Jt.zz b (Jt.yT (cor h₀) h₀.z (K * h₀.len) c n) ϑ i := by
  have e0 : cor h₀ 0 = h₀.s₁ := rfl
  rw [zM, side_vec]
  simp only [Jt.zz, Jt.yT, cor_vec, e0, side]
  cases b i
  · simp only [Bool.cond_false]
    rw [((tr3 h₀ i).op_spec M).1, ← cor_succ, dir, vec_op, norm_neg, smul_neg]
  · simp only [Bool.cond_true]
    rfl

/-- The lower bound for the angles. -/
noncomputable def gA (κ K : ℝ) : ℝ := κ ^ 3 / (2 * K ^ 6)

include M in
lemma angle (h : Dart N x Y) : gA κ K ≤ Jt.wd (‖h.vec‖⁻¹ • h.vec) (‖h.nxt.vec‖⁻¹ • h.nxt.vec) := by
  have hK : 0 < K := by linarith [M.one_le]
  have hκ := M.κ_pos
  have hl := h.len_pos
  have h1 := h.area_ge M
  have v1 := (h.dir_spec M).1
  have v2 := (h.nxt.dir_spec M).1
  have w1 : ‖h.vec‖ ≤ K * h.len := h.edge_le M
  have w2 : ‖h.nxt.vec‖ ≤ K * h.len := h.nxt.edge_le M
  have e1 : Jt.wd (‖h.vec‖⁻¹ • h.vec) (‖h.nxt.vec‖⁻¹ • h.nxt.vec) =
      cr (h.s₂ - h.s₁) (h.s₃ - h.s₁) / (‖h.vec‖ * ‖h.nxt.vec‖) := by
    rw [div_eq_inv_mul, mul_inv]
    obtain ⟨p, hp⟩ : ∃ p, p = ‖h.vec‖⁻¹ := ⟨_, rfl⟩
    obtain ⟨q, hq⟩ : ∃ q, q = ‖h.nxt.vec‖⁻¹ := ⟨_, rfl⟩
    rw [← hp, ← hq]
    simp only [Jt.wd, cr, vec, nxt, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul]
    ring
  have hc : 0 < cr (h.s₂ - h.s₁) (h.s₃ - h.s₁) := h.tr.or
  rw [e1, gA, div_le_div_iff₀ (by positivity) (by positivity)]
  calc κ ^ 3 * (‖h.vec‖ * ‖h.nxt.vec‖) ≤ κ ^ 3 * ((K * h.len) * (K * h.len)) := by gcongr
    _ = K ^ 2 * (κ ^ 3 * h.len ^ 2) := by ring
    _ ≤ K ^ 2 * (2 * K ^ 4 * cr (h.s₂ - h.s₁) (h.s₃ - h.s₁)) := by gcongr
    _ = _ := by ring

lemma cor_center (h₀ : Dart N x Y) (i : Fin 3) : ‖cor h₀ i - h₀.z‖ = ‖h₀.s₁ - h₀.z‖ := by
  have key : ∀ s t, Closest (sites N (Y.S h₀.q) (qt N x h₀.q)) h₀.z s →
      Closest (sites N (Y.S h₀.q) (qt N x h₀.q)) h₀.z t → ‖s - h₀.z‖ = ‖t - h₀.z‖ := by
    intro s t hs ht
    have h1 := hs.2 _ ht.1
    have h2 := ht.2 _ hs.1
    rw [dist_eq_norm, dist_eq_norm] at h1 h2
    rw [norm_sub_rev s, norm_sub_rev t]
    exact le_antisymm h1 h2
  fin_cases i
  exacts [rfl, key _ _ h₀.tr.v.c₂ h₀.tr.v.c₁, key _ _ h₀.tr.v.c₃ h₀.tr.v.c₁]

lemma ratio_close {t q d : ℝ} (hd : d ≤ 1) (h1 : |t - 1| ≤ d)
    (h2 : |q - 1| ≤ d) : |t * q - 1| ≤ 3 * d := by
  have hd0 : 0 ≤ d := (abs_nonneg _).trans h1
  have e : t * q - 1 = (t - 1) * (q - 1) + (t - 1) + (q - 1) := by ring
  have h3 : |(t - 1) * (q - 1)| ≤ d * 1 := by
    rw [abs_mul]
    exact mul_le_mul h1 (h2.trans hd) (abs_nonneg _) hd0
  rw [e]
  have := abs_add_le ((t - 1) * (q - 1) + (t - 1)) (q - 1)
  have := abs_add_le ((t - 1) * (q - 1)) (t - 1)
  linarith

variable {M}

/-- **The triangles of the mesh are admissible references.** -/
theorem refOK_mesh {δ Cδ : ℝ} (hG : Good δ Cδ a₀ F V R) (S : ScalarOK B a₀ F R Y G g) {d₀ d₁ ε : ℝ}
    (h0 : 0 < d₀) (h2 : d₁ ≤ 1) (h3 : 6 * d₁ ≤ ε) (hε : ε ≤ 1) (ha : K * a₀ ≤ d₁) (h₀ : Dart N x Y)
    {b : Fin 3 → Bool} {n : Fin 3 → ℕ} (hn : ∀ i, Teeth d₀ d₁ (side M h₀ b i) (n i)) :
    Jt.RefOK (gA κ K) (2 * K / d₀) ε n (Jt.yT (cor h₀) h₀.z (K * h₀.len) (ch K d₀ h₀) n) := by
  obtain ⟨l0, l1, l2⟩ := lu_spec hG M S h₀
  have hK : 0 < K := by linarith [M.one_le]
  have hκ := M.κ_pos
  have hl := h₀.len_pos
  have hA := M.hA
  have ha0 := hG.a_pos
  have hc : 0 < ch K d₀ h₀ := by rw [ch]; positivity
  have ec : K * h₀.len * ch K d₀ h₀ = d₀ * h₀.lu := by rw [ch]; field_simp
  refine Jt.refOK_tri (by positivity) hc (by rw [gA]; positivity) hε (cor_center h₀) ?_ (fun i ↦ ?_)
    (fun i ↦ ?_) fun i ↦ ?_
  · have h4 : ‖h₀.s₁ - h₀.z‖ ≤ K * h₀.len := by rw [norm_sub_rev]; exact h₀.radius_le M
    rw [ec, div_mul_eq_mul_div, le_div_iff₀ h0]
    calc 2 * ‖h₀.s₁ - h₀.z‖ * d₀ ≤ 2 * (K * h₀.lu) * d₀ := by gcongr; exact h4.trans (by gcongr)
      _ = _ := by ring
  · have := ((tr3 h₀ i).dir_spec M).1
    rw [← cor_vec, norm_pos_iff, sub_ne_zero] at this
    exact this
  · rw [cor_vec, cor_vec, tr3_succ]
    exact angle M _
  · -- the slope scale is almost constant in the triangle
    obtain ⟨e, he⟩ : ∃ e, e = side M h₀ b i := ⟨_, rfl⟩
    have hs : e.s₁ ∈ tri (Y.S h₀.q) := he ▸ side_mem M h₀ b i
    have b1 := M.hβ e.s₁ h₀.s₁
    have b2 : ‖e.s₁ - h₀.s₁‖ ≤ K * h₀.lu := by
      rw [← dist_eq_norm]
      exact (M.diam h₀.q _ hs _ (h₀.mem_T₁ M)).trans (by gcongr; exact l1)
    have b0 : 0 < R.β h₀.s₁ := by
      have : 0 < a₀ * R.β h₀.s₁ := by
        have := mul_pos l0 hA
        rwa [lu, div_mul_cancel₀ _ hA.ne'] at this
      exact pos_of_mul_pos_right this ha0.le
    have q1 : |e.lu / h₀.lu - 1| ≤ d₁ := by
      have e1 : e.lu / h₀.lu - 1 = (R.β e.s₁ - R.β h₀.s₁) / R.β h₀.s₁ := by
        rw [lu, lu]
        field_simp
      rw [e1, abs_div, abs_of_pos b0, div_le_iff₀ b0]
      calc _ ≤ R.A * (K * h₀.lu) := b1.trans (by gcongr)
        _ = K * a₀ * R.β h₀.s₁ := by rw [lu]; field_simp
        _ ≤ _ := by gcongr
    have q2 := hn i
    rw [Teeth, ← he] at q2
    have q3 := ratio_close h2 q2 q1
    have l0' := (lu_spec hG M S e).1
    have e2 : ‖cor h₀ (i + 1) - cor h₀ i‖ / ((2 * n i + 1) * (K * h₀.len)) /
        ch K d₀ h₀ = ‖e.vec‖ / (d₀ * e.lu) / (2 * n i + 1) * (e.lu / h₀.lu) := by
      rw [cor_vec, ← side_vec M h₀ b i, ← he, ch]
      field_simp
    rw [e2]
    linarith

end Dyadic.Dart

end Confinement
