/-
Copyright (c) 2026 Sergio Conti, Francesco Maggi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sergio Conti, Francesco Maggi
-/
import Confinement.Regions.Lines

/-!
# The regions of a triangle meet only at their common sides

[CM], Section 7.2, in one affine triangle, for small `ε`. Two cells are disjoint. A cell meets a
corridor only if its site belongs to the edge, and then on the outermost ruling. The corridors of
different edges meet only at a common corner. A corridor and a junction meet only in the side of the
junction, a cell and a junction only at the corner, and different junctions are disjoint. For the
proof we first find the sites which are almost closest to the point; if there are three of them the
point is close to a junction, and we use `Fan.lean`.
-/

open Set Metric
open scoped RealInnerProductSpace

namespace Confinement

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)

open GFrame (J inner_two)

namespace Dyadic.Dart

variable {a₀ κ K : ℝ} {R : Region} {N : ℕ} {x : Key × ℕ → ℝ} {Y : Coord R.β R.A a₀}

/-- The margin for the sites which are not closest. -/
noncomputable def mG (κ K : ℝ) : ℝ := κ ^ 3 / (8 * K ^ 4)

/-- The error is small. -/
structure Small (κ K ε : ℝ) : Prop where
  one : ε ≤ 1
  tied : tC κ K * ε < mG κ K
  far : 100 * K ^ 2 * ε < mG κ K
  fan : 200 * ε ≤ (gA κ K / 2) ^ 4
  ang : 4 * ε ≤ gA κ K
  ctr : 8 * K * ε ≤ κ

lemma exists_small (hκ : 0 < κ) (hK : 1 ≤ K) : ∃ ε₀, 0 < ε₀ ∧ ∀ ε, ε ≤ ε₀ → Small κ K ε := by
  have hm : 0 < mG κ K := by
    unfold mG
    positivity
  have hg : 0 < gA κ K := by
    unfold gA
    positivity
  have hc : 0 < tC κ K := by
    unfold tC
    positivity
  have key : ∀ {a b : ℝ}, 0 < a → 0 < b → ∃ ε₀, 0 < ε₀ ∧ ∀ ε, ε ≤ ε₀ → a * ε < b :=
    fun {a b} ha hb ↦ by
    refine ⟨b / (2 * a), by positivity, fun ε hε ↦ ?_⟩
    rw [le_div_iff₀ (by positivity)] at hε
    linarith
  obtain ⟨e₁, h₁, H₁⟩ := key hc hm
  obtain ⟨e₂, h₂, H₂⟩ := key (by positivity : 0 < 100 * K ^ 2) hm
  obtain ⟨e₃, h₃, H₃⟩ := key (by norm_num : (0 : ℝ) < 200) (by positivity : 0 < (gA κ K / 2) ^ 4)
  obtain ⟨e₄, h₄, H₄⟩ := key (by norm_num : (0 : ℝ) < 4) hg
  obtain ⟨e₅, h₅, H₅⟩ := key (by positivity : 0 < 8 * K) hκ
  refine ⟨min 1 (min e₁ (min e₂ (min e₃ (min e₄ e₅)))), by positivity, fun ε hε ↦ ?_⟩
  simp only [le_min_iff] at hε
  obtain ⟨k0, k1, k2, k3, k4, k5⟩ := hε
  exact ⟨k0, H₁ _ k1, H₂ _ k2, (H₃ _ k3).le, (H₄ _ k4).le, (H₅ _ k5).le⟩

/-! ### Three sites -/

/-- The sites of the triangle of `h`. -/
def IsSite (h : Dart N x Y) (s : ℝ²) : Prop := s = h.s₁ ∨ s = h.s₂ ∨ s = h.s₃

lemma tri_q {h e : Dart N x Y} (T : Tri h e) : e.q = h.q ∧ e.z = h.z ∧ e.len = h.len := by
  rcases T with rfl | rfl | rfl <;> exact ⟨rfl, rfl, rfl⟩

lemma site_of_tri {h e : Dart N x Y} (T : Tri h e) (s : ℝ²) : IsSite h s ↔ IsSite e s := by
  unfold IsSite
  rcases T with rfl | rfl | rfl
  · exact Iff.rfl
  · change _ ↔ s = h.s₂ ∨ s = h.s₃ ∨ s = h.s₁
    tauto
  · change _ ↔ s = h.s₃ ∨ s = h.s₁ ∨ s = h.s₂
    tauto

lemma exists_tri {h : Dart N x Y} {s : ℝ²} (hs : IsSite h s) : ∃ e, Tri h e ∧ e.s₁ = s := by
  rcases hs with rfl | rfl | rfl
  exacts [⟨h, .inl rfl, rfl⟩, ⟨h.nxt, .inr (.inl rfl), rfl⟩, ⟨h.nxt.nxt, .inr (.inr rfl), rfl⟩]

/-- Two sites of a triangle belong to an edge. -/
lemma exists_edge {h : Dart N x Y} {s u : ℝ²} (hs : IsSite h s) (hu : IsSite h u) (hne : s ≠ u) :
    ∃ e, Tri h e ∧ ((e.s₁ = s ∧ e.s₂ = u) ∨ (e.s₁ = u ∧ e.s₂ = s)) := by
  obtain ⟨e, he, rfl⟩ := exists_tri hs
  rw [site_of_tri he] at hu
  rcases hu with rfl | rfl | rfl
  · exact absurd rfl hne
  · exact ⟨e, he, .inl ⟨rfl, rfl⟩⟩
  · exact ⟨e.nxt.nxt, he.nxt.nxt, .inr ⟨rfl, rfl⟩⟩

lemma eq_or_op (M : MeshOK κ K N x Y) {h e : Dart N x Y}
    (H : (e.s₁ = h.s₁ ∧ e.s₂ = h.s₂) ∨ (e.s₁ = h.s₂ ∧ e.s₂ = h.s₁)) : h = e ∨ h = e.op M := by
  rcases H with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact .inl (unique M h1.symm h2.symm)
  · obtain ⟨e1, e2, -⟩ := e.op_spec M
    exact .inr (unique M (h2.symm.trans e1.symm) (h1.symm.trans e2.symm))

/-- The third site on the other side of an edge. -/
lemma op_third (M : MeshOK κ K N x Y) (h : Dart N x Y) : ¬ IsSite h (h.op M).s₃ := by
  obtain ⟨e1, e2, -⟩ := h.op_spec M
  have hv := (h.op M).tr
  have h1 := hv.v.n₁₃
  have h2 := hv.v.n₂₃
  have h3 := hv.or
  rw [e1] at h1 h3
  rw [e2] at h2 h3
  rintro (h4 | h4 | h4)
  · exact h2 h4.symm
  · exact h1 h4.symm
  · rw [h4, cr_flip] at h3
    linarith [h.tr.or]

section

variable (M : MeshOK κ K N x Y)

include M

/-- Close to a circumcenter all other sites are further away. -/
lemma center_far {h : Dart N x Y} {z s v : ℝ²} (hz : ‖z - h.z‖ ≤ κ / (4 * K) * h.len)
    (hs : IsSite h s) (hv : v ∈ sites N (Y.S h.q) (qt N x h.q))
    (hv' : ¬ IsSite h v) : κ / 2 * h.len ^ 2 ≤ gap s v z := by
  have hK := M.one_le
  have hκ := M.κ_pos
  have hl := h.len_pos
  obtain ⟨e, he, rfl⟩ := exists_tri hs
  rw [site_of_tri he] at hv'
  obtain ⟨q1, q2, q3⟩ := tri_q he
  rw [← q1] at hv
  rw [← q3, ← q2] at hz
  rw [← q3]
  have hl := e.len_pos
  unfold IsSite at hv'
  push Not at hv'
  have h1 := e.tr.v.gap_ge (M.sited _) hv hv'.1 hv'.2.1 hv'.2.2
  have h2 := gap_add e.s₁ v e.z (z - e.z)
  rw [add_sub_cancel] at h2
  have h3 : ⟪z - e.z, v - e.s₁⟫ ≤ κ / (4 * K) * e.len * (K * e.len) := by
    refine (real_inner_le_norm _ _).trans ?_
    have : ‖v - e.s₁‖ ≤ K * e.len := by
      rw [← dist_eq_norm]
      exact M.diam e.q _ (sites_subset (M.sited _) hv) _ (mem_T₁ e M)
    gcongr
  have h4 : κ / (4 * K) * e.len * (K * e.len) = κ / 4 * e.len ^ 2 := by field_simp
  change κ * e.len ^ 2 ≤ _ at h1
  linarith

lemma mG_le (h : Dart N x Y) : 0 < mG κ K ∧ mG κ K ≤ κ / 2 := by
  have hK := M.one_le
  have hκ := M.κ_pos
  have h1 := kap_le M h
  refine ⟨by unfold mG; positivity, ?_⟩
  rw [mG, div_le_div_iff₀ (by positivity) (by norm_num)]
  have h2 : κ ^ 2 ≤ K ^ 4 := by
    calc κ ^ 2 ≤ (K ^ 2) ^ 2 := by gcongr
      _ = _ := by ring
  nlinarith [mul_le_mul_of_nonneg_left h2 hκ.le, pow_pos (by linarith : 0 < K) 4]

lemma kap_q (q : Fc R.β R.A a₀) : κ ≤ K ^ 2 := by
  have hK := M.one_le
  have hl : 0 < edgeH (eA q.1) (eB q.1) := edgeH_e_pos q.1
  have hS := M.sited q
  have m1 := sp_mem hS 0 (Nat.zero_le (N + 1))
  have m2 := sp_mem hS 0 le_rfl
  have hne : sp (Y.S q) (qt N x q) 0 0 ≠ sp (Y.S q) (qt N x q) 0 (N + 1) := fun e ↦ by
    have := congrArg (lam (Y.S q) (0 + 2)) e
    rw [lam_sp hS, lam_sp hS, hS.zero, hS.one] at this
    exact zero_ne_one this
  have h1 := sites_sep hS (M.diam q) m1 m2 hne
  have h2 := M.diam q _ (sites_subset hS m1) _ (sites_subset hS m2)
  refine le_of_mul_le_mul_right (h1.trans ?_) (pow_pos hl 2)
  calc _ ≤ K * edgeH (eA q.1) (eB q.1) * (K * edgeH (eA q.1) (eB q.1)) := by gcongr
    _ = _ := by ring

/-- **The three cases** for a point of a triangle, in terms of the darts. -/
theorem near_cases {q : Fc R.β R.A a₀} {z : ℝ²}
    (hz : z ∈ tri (Y.S q)) : ∃ s, Closest (sites N (Y.S q) (qt N x q)) z s ∧
    ((∀ v ∈ sites N (Y.S q) (qt N x q), v ≠ s → mG κ K * edgeH (eA q.1) (eB q.1) ^ 2 ≤ gap s v z) ∨
    (∃ h : Dart N x Y, h.q = q ∧ (s = h.s₁ ∨ s = h.s₂) ∧ ∀ v ∈ sites N (Y.S q) (qt N x q),
    v ≠ h.s₁ → v ≠ h.s₂ → mG κ K * edgeH (eA q.1) (eB q.1) ^ 2 ≤ gap s v z) ∨
    ∃ h : Dart N x Y, h.q = q ∧ ‖z - h.z‖ ≤ κ / (4 * K) * h.len) := by
  have hK := M.one_le
  have hκ := M.κ_pos
  obtain ⟨l, hl⟩ : ∃ l, l = edgeH (eA q.1) (eB q.1) := ⟨_, rfl⟩
  have hl0 : 0 < l := hl ▸ edgeH_e_pos q.1
  have hS := M.sited q
  have hD := M.diam q
  rw [← hl] at hS hD ⊢
  -- the constants
  have hkK : κ ≤ K ^ 2 := kap_q M q
  have e0 : κ * l ^ 2 / (K * l) = κ / K * l := by field_simp
  obtain ⟨s, hs, H⟩ :=
    three_cases hS hD hz (r := κ / (8 * K) * l) (θ := κ / (8 * K ^ 2)) (by positivity) (by
      gcongr
      rw [div_le_iff₀ (by positivity)]
      nlinarith) (by positivity) (by
      rw [div_le_one (by positivity)]
      nlinarith)
  refine ⟨s, hs, ?_⟩
  rcases H with H | ⟨u, hu, hne, H⟩ | ⟨u, v, w, hv, hw⟩
  · refine .inl fun v hv hvs ↦ le_trans (le_of_eq ?_) (H v hv hvs)
    rw [e0, mG]
    field_simp
  · obtain ⟨h, hq, hh⟩ := exists_dart M hu.symm hne
    refine .inr
      (.inl ⟨h, hq, by rcases hh with ⟨a, b⟩ | ⟨a, b⟩ <;> simp [a, b], fun v hv h1 h2 ↦ ?_⟩)
    refine le_trans ?_ (H v hv ?_ ?_)
    · have b1 : κ ≤ K ^ 2 := hkK
      have hK2 : 1 ≤ K ^ 2 := one_le_pow₀ hK
      rw [e0, mG]
      refine le_min ?_ ?_
      · rw [mul_pow]
        gcongr
        rw [div_pow, div_le_div_iff₀ (by positivity) (by positivity)]
        nlinarith [mul_le_mul_of_nonneg_left b1 (by positivity : 0 ≤ κ ^ 2 * K ^ 2),
          pow_pos (by linarith : 0 < K) 4, mul_pos (pow_pos hκ 2) (pow_pos (by linarith : 0 < K) 4)]
      · have e1 : κ * l ^ 2 * (κ / (8 * K) * l) / (K * l) = κ ^ 2 / (8 * K ^ 2) * l ^ 2 := by
          field_simp
        have e2 : κ ^ 3 / (8 * K ^ 4) = κ ^ 2 / (8 * K ^ 2) * (κ / K ^ 2) := by field_simp
        rw [e1, e2]
        have b2 : κ / K ^ 2 ≤ 1 := (div_le_one (by positivity)).2 b1
        have b3 : κ ^ 2 / (8 * K ^ 2) * (κ / K ^ 2) ≤ κ ^ 2 / (8 * K ^ 2) :=
          mul_le_of_le_one_right (by positivity) b2
        gcongr
    · rcases hh with ⟨a, b⟩ | ⟨a, b⟩
      · rwa [← a]
      · rwa [← b]
    · rcases hh with ⟨a, b⟩ | ⟨a, b⟩
      · rwa [← b]
      · rwa [← a]
  · obtain ⟨h, hq, hhz⟩ := exists_dart_vtx hv
    refine .inr (.inr ⟨h, hq, ?_⟩)
    rw [hhz, ← dist_eq_norm]
    have e1 : h.len = l := by rw [len, hq, hl]
    rw [e1]
    refine hw.le.trans (le_of_eq ?_)
    field_simp
    ring

/-- **The almost closest sites.** They are the same site, or belong to an edge, or to a triangle
whose circumcenter is close. -/
theorem tied_cases {q : Fc R.β R.A a₀} {z : ℝ²} (hz : z ∈ tri (Y.S q))
    {η : ℝ} (hη : η < mG κ K) : (∃ s, ∀ u, Tied N x Y q η z u → u = s) ∨
    (∃ h : Dart N x Y, h.q = q ∧ ∀ u, Tied N x Y q η z u → u = h.s₁ ∨ u = h.s₂) ∨ ∃ h : Dart N x Y,
    h.q = q ∧ ‖z - h.z‖ ≤ κ / (4 * K) * h.len ∧ ∀ u, Tied N x Y q η z u → IsSite h u := by
  have hl2 : 0 < edgeH (eA q.1) (eB q.1) ^ 2 := pow_pos (edgeH_e_pos q.1) 2
  obtain ⟨s, hs, H⟩ := near_cases M hz
  have key : ∀ {s u : ℝ²} {m : ℝ}, s ∈ sites N (Y.S q) (qt N x q) → Tied N x Y q η z u →
      mG κ K ≤ m → m * edgeH (eA q.1) (eB q.1) ^ 2 ≤ gap s u z → False :=
    fun {s u m} hs hu hm h1 ↦ by
    have h2 := hu.2 s hs
    have h3 : gap u s z = -gap s u z := by
      simp only [gap]
      ring
    have h4 : η * edgeH (eA q.1) (eB q.1) ^ 2 < m * edgeH (eA q.1) (eB q.1) ^ 2 := by
      gcongr
      linarith
    linarith
  rcases H with H | ⟨h, hq, -, H⟩ | ⟨h, hq, hh⟩
  · refine .inl ⟨s, fun u hu ↦ ?_⟩
    by_contra hne
    exact key hs.1 hu le_rfl (H u hu.1 hne)
  · refine .inr (.inl ⟨h, hq, fun u hu ↦ ?_⟩)
    by_contra! hne
    exact key hs.1 hu le_rfl (H u hu.1 hne.1 hne.2)
  · refine .inr (.inr ⟨h, hq, hh, fun u hu ↦ ?_⟩)
    by_contra hne
    subst hq
    exact key h.tr.v.c₁.1 hu (mG_le M h).2 (center_far M hh (.inl rfl) hu.1 hne)

end

/-! ### The intersections -/

section

variable {M : MeshOK κ K N x Y} {ε : ℝ} {Q t na nb : Dart N x Y → ℝ²} {L : Dart N x Y → ℝ}
  (H : Lines M ε Q t na nb L) (hε : Small κ K ε)

include H hε

/-- The lines around a junction. -/
lemma Lines.fan (h : Dart N x Y) : Fan (gA κ K / 2) (2 * ε) (fun i ↦ Q (tr3 h i))
    (fun i ↦ t (tr3 h i)) (fun i ↦ na (tr3 h i)) (fun i ↦ nb (tr3 h i)) (fun i ↦ L (tr3 h i)) where
  c_pos := by
    have hK := M.one_le
    have hκ := M.κ_pos
    unfold gA
    positivity
  ε_nonneg := by linarith [H.ε_nonneg]
  ε_le := by linarith [hε.fan]
  L_pos i := H.L_pos _
  corner i := by
    rw [tr3_succ]
    exact H.corner _
  unit i := H.unit _
  angle i := by
    rw [tr3_succ]
    obtain ⟨e, he⟩ : ∃ e, e = tr3 h i := ⟨_, rfl⟩
    rw [← he]
    have h1 := angle M e
    rw [← Jt.wd_J] at h1
    change gA κ K ≤ ⟪J e.dir, e.nxt.dir⟫ at h1
    have h2 : |⟪J (t e), t e.nxt⟫ - ⟪J e.dir, e.nxt.dir⟫| ≤ ε * (1 + 1) := by
      refine perturb (A := 1) ?_ ?_ ?_ (H.unit _).le H.ε_nonneg
      · rw [J_sub, Confinement.norm_J]
        exact H.near_t e
      · rw [mul_one]
        exact H.near_t _
      · rw [Confinement.norm_J, (e.dir_spec M).2.1]
    linarith [(abs_le.1 h2).1, hε.ang]
  near_a i := by
    have h1 := H.near_a (tr3 h i)
    have h2 := H.near_t (tr3 h i)
    rw [norm_sub_rev] at h2
    calc _ ≤ _ := norm_sub_le_norm_sub_add_norm_sub _ (tr3 h i).dir _
      _ ≤ _ := by linarith
  near_b i := by
    have h1 := H.near_b (tr3 h i)
    have h2 := H.near_t (tr3 h i)
    rw [norm_sub_rev] at h2
    calc _ ≤ _ := norm_sub_le_norm_sub_add_norm_sub _ (tr3 h i).dir _
      _ ≤ _ := by linarith

omit H hε in lemma junction_tri {h e : Dart N x Y} (T : Tri h e)
    (z : ℝ²) : z ∈ junction Q t h ↔ z ∈ junction Q t e := by
  unfold junction
  rcases T with rfl | rfl | rfl
  · exact Iff.rfl
  · change _ ∧ _ ∧ _ ↔ _ ∧ _ ∧ 0 ≤ lh Q t h z
    tauto
  · change _ ∧ _ ∧ _ ↔ _ ∧ 0 ≤ lh Q t h z ∧ 0 ≤ lh Q t h.nxt z
    tauto

/-- A junction is close to the circumcenter. -/
lemma Lines.junction_near {h : Dart N x Y} {z : ℝ²}
    (hz : z ∈ junction Q t h) : ‖z - h.z‖ ≤ ε * h.len := by
  refine Fan.triangle_near (H.fan hε h) (x := z) (fun i ↦ ?_) fun i ↦ ?_
  · obtain ⟨h1, h2, h3⟩ := hz
    fin_cases i
    exacts [h1, h2, h3]
  · have h1 := H.near (tr3 h i)
    rwa [(tr3_same h i).1, (tr3_same h i).2.2] at h1

lemma Lines.junction_near' {h : Dart N x Y} {z : ℝ²}
    (hz : z ∈ junction Q t h) : ‖z - h.z‖ ≤ κ / (4 * K) * h.len := by
  have hK := M.one_le
  have hl := h.len_pos
  refine (H.junction_near hε hz).trans ?_
  gcongr
  rw [le_div_iff₀ (by positivity)]
  have := mul_nonneg H.ε_nonneg (by linarith : 0 ≤ K)
  linarith [hε.ctr]

include M in
omit H in
/-- Almost closest sites at a point close to a circumcenter. -/
lemma tied_center {h : Dart N x Y} {z u : ℝ²} (hz : ‖z - h.z‖ ≤ κ / (4 * K) * h.len)
    (hu : Tied N x Y h.q (tC κ K * ε) z u) : IsSite h u := by
  by_contra hne
  have hl2 : 0 < h.len ^ 2 := pow_pos h.len_pos 2
  have h1 := center_far M hz (.inl rfl) hu.1 hne
  have h2 := hu.2 _ h.tr.v.c₁.1
  change -(tC κ K * ε * h.len ^ 2) ≤ _ at h2
  have h3 : gap u h.s₁ z = -gap h.s₁ u z := by
    simp only [gap]
    ring
  have h4 : tC κ K * ε * h.len ^ 2 < κ / 2 * h.len ^ 2 := by
    gcongr
    linarith [hε.tied, (mG_le M h).2]
  linarith

include M in
omit H in
/-- Two almost closest sites belong to an edge. -/
lemma tied_pair {q : Fc R.β R.A a₀} {z s u : ℝ²} (hz : z ∈ tri (Y.S q))
    (hs : Tied N x Y q (tC κ K * ε) z s) (hu : Tied N x Y q (tC κ K * ε) z u) (hne : s ≠ u) :
    ∃ e : Dart N x Y, e.q = q ∧ ((e.s₁ = s ∧ e.s₂ = u) ∨ (e.s₁ = u ∧ e.s₂ = s)) := by
  rcases tied_cases M hz hε.tied with ⟨w, hw⟩ | ⟨h, hq, hw⟩ | ⟨h, hq, -, hw⟩
  · exact absurd ((hw _ hs).trans (hw _ hu).symm) hne
  · refine ⟨h, hq, ?_⟩
    rcases hw _ hs with rfl | rfl <;> rcases hw _ hu with rfl | rfl
    · exact absurd rfl hne
    · exact .inl ⟨rfl, rfl⟩
    · exact .inr ⟨rfl, rfl⟩
    · exact absurd rfl hne
  · obtain ⟨e, he, h1⟩ := exists_edge (hw _ hs) (hw _ hu) hne
    exact ⟨e, (tri_q he).1.trans hq, h1⟩

include M in
omit H in
/-- If three different sites are almost closest, the point is close to a junction. -/
lemma tied_three {h : Dart N x Y} {z u : ℝ²} (hz : z ∈ tri (Y.S h.q))
    (h1 : Tied N x Y h.q (tC κ K * ε) z h.s₁) (h2 : Tied N x Y h.q (tC κ K * ε) z h.s₂)
    (hu : Tied N x Y h.q (tC κ K * ε) z u) (n1 : u ≠ h.s₁) (n2 : u ≠ h.s₂) : ∃ e : Dart N x Y,
    e.q = h.q ∧ (h = e ∨ h = e.op M) ∧ ‖z - e.z‖ ≤ κ / (4 * K) * e.len ∧ u = e.s₃ := by
  have n3 := h.tr.v.n₁₂
  rcases tied_cases M hz hε.tied with ⟨w, hw⟩ | ⟨g, hq, hw⟩ | ⟨g, hq, hzg, hw⟩
  · exact absurd ((hw _ h1).trans (hw _ h2).symm) n3
  · exfalso
    rcases hw _ h1 with a | a <;> rcases hw _ h2 with b | b <;> rcases hw _ hu with c | c <;>
      simp_all
  · obtain ⟨e, he, h3⟩ := exists_edge (hw _ h1) (hw _ h2) n3
    obtain ⟨q1, q2, q3⟩ := tri_q he
    refine ⟨e, q1.trans hq, eq_or_op M h3, by rwa [q2, q3], ?_⟩
    have h4 := hw _ hu
    rw [site_of_tri he] at h4
    rcases h4 with h4 | h4 | h4
    · rcases h3 with ⟨a, b⟩ | ⟨a, b⟩
      · exact absurd (h4.trans a) n1
      · exact absurd (h4.trans a) n2
    · rcases h3 with ⟨a, b⟩ | ⟨a, b⟩
      · exact absurd (h4.trans b) n2
      · exact absurd (h4.trans b) n1
    · exact h4

/-- **Two cells** are disjoint. -/
theorem Lines.cell_cell {q : Fc R.β R.A a₀} {s u z : ℝ²}
    (hs : s ∈ sites N (Y.S q) (qt N x q)) (hu : u ∈ sites N (Y.S q) (qt N x q))
    (h1 : z ∈ cell Q na nb q s) (h2 : z ∈ cell Q na nb q u) : s = u := by
  by_contra hne
  have key : ∀ {e : Dart N x Y} {s u}, e.q = q → e.s₁ = s → e.s₂ = u → z ∈ cell Q na nb q s →
      z ∈ cell Q na nb q u → False := fun {e s u} hq a b h1 h2 ↦ by
      have c1 := (h1.2 e hq).1 a
      have c2 := (h2.2 e hq).2 b
      exact (H.sep e z (by rw [hq]; exact h1.1) c2).not_ge c1
  obtain ⟨e, hq, ⟨a, b⟩ | ⟨a, b⟩⟩ :=
    tied_pair (M := M) hε h1.1 (H.tied_cell hε.one hs h1) (H.tied_cell hε.one hu h2) hne
  · exact key hq a b h1 h2
  · exact key hq a b h2 h1

/-- **A cell and a corridor** meet only on the outermost rulings. -/
theorem Lines.cell_corridor {h : Dart N x Y} {s z : ℝ²} (hs : s ∈ sites N (Y.S h.q) (qt N x h.q))
    (h1 : z ∈ cell Q na nb h.q s) (h2 : z ∈ corridor M Q t na nb h) :
    (s = h.s₁ ∧ la Q na h z = 0) ∨ (s = h.s₂ ∧ lb Q nb h z = 0) := by
  by_cases n1 : s = h.s₁
  · exact .inl ⟨n1, le_antisymm ((h1.2 h rfl).1 n1.symm) h2.2.1⟩
  by_cases n2 : s = h.s₂
  · exact .inr ⟨n2, le_antisymm h2.2.2.1 ((h1.2 h rfl).2 n2.symm)⟩
  exfalso
  obtain ⟨t1, t2⟩ := H.tied_corridor hε.one h2
  obtain ⟨e, hq, he, -, h3⟩ := tied_three (M := M) hε h1.1 t1 t2 (H.tied_cell hε.one hs h1) n1 n2
  have h4 : z ∈ corridor M Q t na nb e := by
    rcases he with rfl | rfl
    · exact h2
    · have := H.corridor_op (op_q M hq.symm) h2
      rwa [op_op] at this
  have a1 := (h1.2 e.nxt.nxt hq).1 h3.symm
  have a2 := (h1.2 e.nxt hq).2 h3.symm
  exact Fan.corridor_sector (H.fan hε e) (i := 2) (j := 1) (x := z) rfl a1 a2 h4.2.1 h4.2.2.1
      h4.2.2.2.1

/-- **Two corridors** meet only at a common corner. -/
theorem Lines.corridor_corridor {h h' : Dart N x Y} {z : ℝ²} (hq : h'.q = h.q)
    (n1 : h' ≠ h) (n2 : h' ≠ h.op M) (h1 : z ∈ corridor M Q t na nb h)
    (h2 : z ∈ corridor M Q t na nb h') : ∃ e e' : Dart N x Y,
    e.q = h.q ∧ (h = e ∨ h = e.op M) ∧ (h' = e' ∨ h' = e'.op M) ∧ z ∈ corridor M Q t na nb e ∧
    z ∈ corridor M Q t na nb e' ∧ ((e' = e.nxt ∧ z = Q e') ∨ (e = e'.nxt ∧ z = Q e)) := by
  obtain ⟨t1, t2⟩ := H.tied_corridor hε.one h1
  obtain ⟨u1, u2⟩ := H.tied_corridor hε.one h2
  rw [hq] at u1 u2
  -- the corridors as corridors of a triangle
  have flip : ∀ {h e : Dart N x Y}, e.q = h.q → (h = e ∨ h = e.op M) → z ∈ corridor M Q t na nb h →
      z ∈ corridor M Q t na nb e := fun {h e} hq he h2 ↦ by
    rcases he with rfl | rfl
    · exact h2
    · have := H.corridor_op (op_q M hq.symm) h2
      rwa [op_op] at this
  have hz := h1.1
  rcases tied_cases M hz hε.tied with ⟨w, hw⟩ | ⟨g, hg, hw⟩ | ⟨g, hg, hzg, hw⟩
  · exact absurd ((hw _ t1).trans (hw _ t2).symm) h.tr.v.n₁₂
  · exfalso
    have n3 := h.tr.v.n₁₂
    have n4 := h'.tr.v.n₁₂
    have k : (h'.s₁ = h.s₁ ∧ h'.s₂ = h.s₂) ∨ (h'.s₁ = h.s₂ ∧ h'.s₂ = h.s₁) := by
      rcases hw _ t1 with a | a <;> rcases hw _ t2 with b | b <;> rcases hw _ u1 with c | c <;>
        rcases hw _ u2 with d | d <;> simp_all
    rcases k with ⟨a, b⟩ | ⟨a, b⟩
    · exact n1 (unique M a b)
    · exact n2 (unique M (a.trans (h.op_spec M).1.symm) (b.trans (h.op_spec M).2.1.symm))
  · obtain ⟨e, he, k1⟩ := exists_edge (hw _ t1) (hw _ t2) h.tr.v.n₁₂
    obtain ⟨e', he', k2⟩ := exists_edge (hw _ u1) (hw _ u2) h'.tr.v.n₁₂
    have m1 := eq_or_op M k1
    have m2 := eq_or_op M k2
    have q1 : e.q = h.q := (tri_q he).1.trans hg
    have q2 : e'.q = h'.q := ((tri_q he').1.trans hg).trans hq.symm
    have c1 := flip q1 m1 h1
    have c2 := flip q2 m2 h2
    have hne : e ≠ e' := fun e0 ↦ by
      subst e0
      rcases m1 with rfl | rfl <;> rcases m2 with rfl | rfl
      · exact n1 rfl
      · exact n2 rfl
      · exact n2 (op_op M _).symm
      · exact n1 rfl
    have adj : e' = e.nxt ∨ e = e'.nxt := by
      rcases he with rfl | rfl | rfl <;> rcases he' with rfl | rfl | rfl <;>
        first | exact absurd rfl hne | exact .inl rfl | exact .inr rfl
    refine ⟨e, e', q1, m1, m2, c1, c2, ?_⟩
    rcases adj with rfl | rfl
    · refine .inl ⟨rfl, ?_⟩
      exact Fan.corridors (H.fan hε e) (i := 1) (j := 0) (x := z) rfl c2.2.1 c2.2.2.2.1 c1.2.2.1
          c1.2.2.2.1
    · refine .inr ⟨rfl, ?_⟩
      exact Fan.corridors (H.fan hε e') (i := 1) (j := 0) (x := z) rfl c1.2.1 c1.2.2.2.1 c2.2.2.1
          c2.2.2.2.1

/-- **A corridor and a junction** meet only in the side of the junction. -/
theorem Lines.corridor_junction {h h₀ : Dart N x Y} {z : ℝ²} (hq : h₀.q = h.q)
    (h1 : z ∈ corridor M Q t na nb h) (h2 : z ∈ junction Q t h₀) :
    ∃ e, Tri h₀ e ∧ (h = e ∨ h = e.op M) ∧ z ∈ corridor M Q t na nb e ∧ lh Q t e z = 0 := by
  obtain ⟨t1, t2⟩ := H.tied_corridor hε.one h1
  rw [← hq] at t1 t2
  have hz := H.junction_near' hε h2
  obtain ⟨e, he, k1⟩ :=
    exists_edge (tied_center (M := M) hε hz t1) (tied_center (M := M) hε hz t2) h.tr.v.n₁₂
  have m1 := eq_or_op M k1
  have q1 : e.q = h.q := (tri_q he).1.trans hq
  have c1 : z ∈ corridor M Q t na nb e := by
    rcases m1 with rfl | rfl
    · exact h1
    · have := H.corridor_op (op_q M q1.symm) h1
      rwa [op_op] at this
  exact ⟨e, he, m1, c1, le_antisymm c1.2.2.2.1 ((junction_tri he z).1 h2).1⟩

/-- **A cell and a junction** meet only at the corner. -/
theorem Lines.cell_junction {h₀ : Dart N x Y} {s z : ℝ²}
    (hs : s ∈ sites N (Y.S h₀.q) (qt N x h₀.q)) (h1 : z ∈ cell Q na nb h₀.q s)
    (h2 : z ∈ junction Q t h₀) : ∃ e, Tri h₀ e ∧ e.s₁ = s ∧ z = Q e := by
  obtain ⟨e, he, k1⟩ :=
    exists_tri (tied_center (M := M) hε (H.junction_near' hε h2) (H.tied_cell hε.one hs h1))
  have q1 := (tri_q he).1
  refine ⟨e, he, k1, ?_⟩
  obtain ⟨a1, a2, a3⟩ := (junction_tri he z).1 h2
  refine Fan.triangle_sector (H.fan hε e) (i := 0) (j := 2) (x := z) rfl ((h1.2 e q1).1 k1)
      ((h1.2 e.nxt.nxt q1).2 k1) fun i ↦ ?_
  fin_cases i
  exacts [a1, a2, a3]

/-- **Two junctions** in a triangle are disjoint. -/
theorem Lines.junction_junction {h₀ h₁ : Dart N x Y} {z : ℝ²} (hq : h₁.q = h₀.q)
    (h1 : z ∈ junction Q t h₀) (h2 : z ∈ junction Q t h₁) : Tri h₀ h₁ := by
  have hK := M.one_le
  have hκ := M.κ_pos
  have hε0 := H.ε_nonneg
  have hl := h₁.len_pos
  have n1 := H.junction_near hε h2
  -- the sites of the second junction are almost closest
  have key : ∀ u, IsSite h₁ u → IsSite h₀ u := fun u hu ↦ by
    refine tied_center (M := M) hε (H.junction_near' hε h1) ?_
    rw [← hq]
    obtain ⟨e, he, rfl⟩ := exists_tri hu
    obtain ⟨q1, q2, q3⟩ := tri_q he
    rw [← q1]
    refine ⟨e.tr.v.c₁.1, fun v hv ↦ ?_⟩
    have a1 := (closest_iff e.tr.v.c₁.1).1 e.tr.v.c₁ v hv
    have a2 := gap_add e.s₁ v e.z (z - e.z)
    rw [add_sub_cancel] at a2
    have a3 : ⟪z - e.z, v - e.s₁⟫ ≤ ε * e.len * (K * e.len) := by
      refine (real_inner_le_norm _ _).trans ?_
      have a4 : ‖v - e.s₁‖ ≤ K * e.len := by
        rw [← dist_eq_norm]
        exact M.diam e.q _ (sites_subset (M.sited _) hv) _ (mem_T₁ e M)
      have a5 : ‖z - e.z‖ ≤ ε * e.len := by rwa [q2, q3]
      have := e.len_pos
      gcongr
    have a6 : 2 * K ≤ tC κ K := by
      have hk := kap_le M h₁
      rw [tC, le_div_iff₀ (by positivity)]
      calc 2 * K * κ ^ 2 ≤ 2 * K * (K ^ 2) ^ 2 := by gcongr
        _ = 2 * K ^ 5 * 1 := by ring
        _ ≤ 60 * K ^ 5 * K := by gcongr; norm_num
        _ = _ := by ring
    have a7 : 2 * K * (ε * e.len ^ 2) ≤ tC κ K * (ε * e.len ^ 2) := by gcongr
    change -(tC κ K * ε * e.len ^ 2) ≤ _
    linarith
  obtain ⟨e, he, k1⟩ := exists_edge (key _ (.inl rfl)) (key _ (.inr (.inl rfl))) h₁.tr.v.n₁₂
  rcases eq_or_op M k1 with rfl | rfl
  · exact he
  · refine absurd ?_ (op_third M e)
    rw [← site_of_tri he]
    exact key _ (.inr (.inr rfl))

end

end Dyadic.Dart

end Confinement
