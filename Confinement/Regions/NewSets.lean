/-
Copyright (c) 2026 Sergio Conti, Francesco Maggi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sergio Conti, Francesco Maggi
-/
import Confinement.Regions.BuildIso
import Confinement.Regions.TentPos
import Confinement.Regions.Transport

/-!
# The new sets

[CM], Section 3.2, proof of (3.3). The new open sets are the teeth on the genuine edges
(`Build.NT`), and the junctions (`Build.Iso.NJ`), in the coordinates of the domain. They are
contained in the domain without the sites (`Build.teeth_dom`, `Build.jun_dom`), they are pairwise
disjoint (`Build.new_disjoint`), and the new pair is admissible there (`Build.new_admissible`).
-/

open Set Metric Filter Topology MeasureTheory
open scoped RealInnerProductSpace NNReal

namespace Confinement

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)

open GFrame (J inner_two)

/-- The affine frame of a junction is a special case. -/
lemma phx_e0 (O z : ℝ²) (Λ : ℝ) : phx (e 0) O Λ z = Aff.cX O Λ z := by
  ext i
  revert i
  exact Fin.forall_fin_two.2
    ⟨by simp [phx, Aff.cX, fr, e, inner_two, J], by simp [phx, Aff.cX, fr, e, inner_two, J]⟩

lemma ph_jun (γ : Aff) (O : ℝ²) {Λ H U : ℝ} (hΛ : 0 < Λ)
    (hU : H ^ 2 = Λ * U) (f : ℝ² → ℝ) (w : ℝ² → ℝ²) :
    phG γ (e 0) O Λ (H / Λ) f = γ.jG O Λ H f ∧ phV γ (e 0) O Λ (H / Λ) f w = γ.jV O Λ H U f w := by
  have h1 : H / Λ * Λ = H := div_mul_cancel₀ _ hΛ.ne'
  have h2 : (H / Λ) ^ 2 * Λ = U := by
    rw [div_pow, hU]
    field_simp
  have h3 : ∀ x : ℝ², un (e 0) x = x := fun x ↦ by
    ext i
    revert i
    exact Fin.forall_fin_two.2 ⟨by simp [un, e, J], by simp [un, e, J]⟩
  constructor <;> funext q
  · change γ.G (H / Λ * Λ * f (phx (e 0) O Λ q)) _ = _
    rw [h1, phx_e0]
    rfl
  · change γ.V (H / Λ * Λ * f (phx (e 0) O Λ q))
      (((H / Λ) ^ 2 * Λ) • un (e 0) (w (phx (e 0) O Λ q))) _ = _
    rw [h1, h2, phx_e0, h3]
    rfl

namespace Dyadic.Dart

variable {a₀ κ K : ℝ} {R : Region} {N : ℕ} {x : Key × ℕ → ℝ} {Y : Coord R.β R.A a₀}

/-! ### The sites -/

section

variable (M : MeshOK κ K N x Y)

include M

/-- There is no site in the interior of an edge. -/
lemma edge_no_site (h : Dart N x Y) {t : ℝ} (t0 : 0 < t)
    (t1 : t < 1) : h.s₁ + t • h.vec ∉ sites N (Y.S h.q) (qt N x h.q) := fun hs ↦ by
  have h1 := h.tr.v.c₁.2 _ hs
  have h2 : ‖h.z - h.s₁‖ = ‖h.z - h.s₂‖ := (Side.facts M (.inl ⟨rfl, rfl⟩ : Side M h h 1)).2.2.2
  have v0 := (h.dir_spec M).1
  rw [dist_eq_norm, dist_eq_norm] at h1
  have e1 : h.z - (h.s₁ + t • h.vec) = (h.z - h.s₁) - t • h.vec := by abel
  have e2 : h.z - h.s₂ = (h.z - h.s₁) - h.vec := by rw [vec]; abel
  have h3 := pow_le_pow_left₀ (norm_nonneg _) h1 2
  have h4 := congrArg (· ^ 2) h2
  change _ ^ 2 = _ ^ 2 at h4
  rw [e2, norm_sub_sq_real (h.z - h.s₁) h.vec] at h4
  rw [e1, norm_sub_sq_real (h.z - h.s₁) (t • h.vec), real_inner_smul_right, norm_smul, mul_pow,
    Real.norm_of_nonneg t0.le] at h3
  nlinarith [mul_pos (mul_pos t0 (sub_pos.2 t1)) (pow_pos v0 2)]

/-- A site which belongs to another triangle is one of its sites. -/
theorem site_all {q q' : Fc R.β R.A a₀} {z : ℝ²} (hz : z ∈ tri (Y.S q))
    (hs : z ∈ sites N (Y.S q') (qt N x q')) : z ∈ sites N (Y.S q) (qt N x q) := by
  by_contra h
  have hne : q ≠ q' := fun e ↦ h (e ▸ hs)
  obtain ⟨e, -, e2, t, t0, t1, rfl⟩ := two_tri M hne hz (sites_subset (M.sited q') hs) h
  obtain ⟨o1, o2, -⟩ := e.op_spec M
  refine edge_no_site M (e.op M) (t := 1 - t) (by linarith) (by linarith) ?_
  rw [e2]
  convert hs using 1
  rw [vec_op, o1, vec]
  module

/-- The only sites in a thin neighborhood of an edge are its end points. -/
lemma thin_site {e h : Dart N x Y} {ν : ℝ} (hne : (e.op M).q ≠ e.q) (hS : Side M e h ν)
    {θ : ℝ} (hθ0 : 0 ≤ θ) (hθ : 2 * K ^ 2 * θ ≤ mG κ K) {z : ℝ²} (hz : z ∈ tri (Y.S h.q))
    (h1 : Thin θ e.s₁ e.s₂ z) (hs : z ∈ sites N (Y.S h.q) (qt N x h.q)) : z = e.s₁ ∨ z = e.s₂ := by
  obtain ⟨l, i, hi, a1, a2⟩ := side_thin M hne hS h1
  obtain ⟨b, hb, b1⟩ :=
    thin_near M hθ0 (sites_subset (M.sited h.q) (sp_mem (M.sited h.q) l (by omega))) hz a1
  have h2 : Tied N x Y h.q 0 z z := ⟨hs, fun v _ ↦ by simp [gap]⟩
  have :=
    tied_side M hi hb (mG_le M h).1 (by rw [← mul_assoc, mul_assoc 2, ← pow_two]; exact hθ) b1 h2
  rcases a2 with ⟨a, a'⟩ | ⟨a, a'⟩ <;> rw [a, a'] <;> tauto

omit M in
/-- There is no site in a junction. -/
theorem Lines.junction_no_site {M : MeshOK κ K N x Y} {ε : ℝ} {Q t na nb : Dart N x Y → ℝ²}
    {L : Dart N x Y → ℝ} (H : Lines M ε Q t na nb L) (hε : Small κ K ε) (h : Dart N x Y) {z : ℝ²}
    (hz : z ∈ junction Q t h) (q : Fc R.β R.A a₀) : z ∉ sites N (Y.S q) (qt N x q) :=
  fun hs ↦ by
  have h1 := site_all M (interior_subset (H.junction_interior hε h hz)) hs
  have hl := h.len_pos
  have hK := M.one_le
  have hκ := M.κ_pos
  have h0 : 0 ≤ tC κ K * ε := mul_nonneg (by unfold tC; positivity) H.ε_nonneg
  have h2 : Tied N x Y h.q (tC κ K * ε) z z := ⟨h1, fun v _ ↦ by
    have : 0 ≤ tC κ K * ε * edgeH (eA h.q.1) (eB h.q.1) ^ 2 := by positivity
    simp [gap]
    linarith [sq_nonneg (dist z v)]⟩
  obtain ⟨f, hf, rfl⟩ := exists_tri (tied_center (M := M) hε (H.junction_near' hε hz) h2)
  have h3 := H.junction_near hε hz
  obtain ⟨-, e2, e3⟩ := tri_q hf
  rw [← e2, ← e3] at h3
  have h4 : ‖f.z - f.s₁‖ = ‖f.z - f.s₂‖ := (Side.facts M (.inl ⟨rfl, rfl⟩ : Side M f f 1)).2.2.2
  have h5 := f.edge_ge M
  have h6 : ‖f.s₂ - f.s₁‖ ≤ 2 * (ε * f.len) := by
    have := norm_sub_le (f.z - f.s₁) (f.z - f.s₂)
    rw [show f.z - f.s₁ - (f.z - f.s₂) = f.s₂ - f.s₁ by abel, ← h4, norm_sub_rev f.z] at this
    linarith
  have hl' := f.len_pos
  have h7 : κ * f.len ≤ 2 * K * ε * f.len := h5.trans (by
    calc _ ≤ K * (2 * (ε * f.len)) := by gcongr
      _ = _ := by ring)
  have h8 := le_of_mul_le_mul_right h7 hl'
  have h9 : 0 ≤ K * ε := mul_nonneg (by linarith) H.ε_nonneg
  linarith [hε.ctr]

end

/-! ### The new sets -/

namespace Build

variable {M : MeshOK κ K N x Y} {F : ℝ² → ℝ} {V : ℝ² → ℝ²} {g : Fc R.β R.A a₀ → ℝ²}
  {A : Fc R.β R.A a₀ → ℝ² →L[ℝ] ℝ²} {r : ℝ} {P : Dart N x Y → ℝ²}
  {m s : Dart N x Y → ℝ} {K₀ ζ d₀ d₁ Yk Rk Rc θ δ' : ℝ} {N₀ : ℕ} {C₁ Cδ' Cs : ℕ → ℝ}
  {k : Cst} {G' : ℕ → ℕ → Pc.Th × ℝ² → ℝ} {W' : ℕ → ℕ → Pc.Th × ℝ² → ℝ²} {Tj : ℝ≥0}
  (X : Build M F V g A r P m s K₀ ζ d₀ d₁ Yk Rk Rc θ δ' N₀ C₁ Cδ' Cs k G' W' Tj)

/-- The teeth on the edge of `h`. -/
noncomputable def NT (h : Dart N x Y) : Region := (X.Rt (ed M X.b h)).ph (ed M X.b h).dir
    ((ed M X.b h).cut m) ‖(ed M X.b h).vec‖ (R.β (ed M X.b h).s₁)

/-- The junction of `h`. -/
noncomputable def Iso.NJ {X : Build M F V g A r P m s K₀ ζ d₀ d₁ Yk Rk Rc θ δ' N₀ C₁ Cδ'
    Cs k G' W' Tj} {δj Cj Cδj : ℝ} (I : X.Iso δj Cj Cδj) (h : Dart N x Y) : Region :=
  (I.R (X.rep h)).ph (e 0) (X.O h) (X.Λ (X.rep h)) (X.H (X.rep h) / X.Λ (X.rep h))

/-- The oriented edge is genuine too. -/
lemma ed_ne {h : Dart N x Y} (hne : (h.op M).q ≠ h.q) : ((ed M X.b h).op M).q ≠ (ed M X.b h).q := by
  rw [ed]
  cases X.b h
  · simp only [Bool.cond_false, op_op]
    exact hne.symm
  · exact hne

/-- **The teeth are in the core of the tent**, away from the two sites. -/
theorem teeth_core {h : Dart N x Y} (hne : (h.op M).q ≠ h.q) {z : ℝ²}
    (hz : z ∈ (X.NT h).Ω) : z ∈ X.CC h ∧ z ≠ (ed M X.b h).s₁ ∧ z ≠ (ed M X.b h).s₂ := by
  obtain ⟨G₀, V₀, H⟩ := X.ret h hne
  have hT := X.par h hne
  change eu m (ed M X.b h) z ∈ (X.Rt (ed M X.b h)).Ω at hz
  rw [H.region] at hz
  obtain ⟨q, hq, e1⟩ := hz
  obtain ⟨b1, b2⟩ := H.bdd q hq
  have s1 := hT.sl_pos
  have s2 := hT.sr_pos
  have hε := (X.T (ed M X.b h)).hε
  have hc : (2 * X.n h + 1) * (X.T (ed M X.b h)).w₀ ≤ 1 / 320 :=
    H.cut.trans (le_of_eq (by rw [hT.Λ]; norm_num))
  obtain ⟨t1, t2⟩ := hT.tips H
  have e2 : (X.Φ (ed M X.b h)).symm (eu m (ed M X.b h) z) = q := by
    rw [← e1, Homeomorph.symm_apply_apply]
  refine ⟨?_, fun e ↦ ?_, fun e ↦ ?_⟩
  · change |(X.Φ (ed M X.b h)).symm (eu m (ed M X.b h) z) 1| <
      9 / 4 * (X.T (ed M X.b h)).ξ ((X.Φ (ed M X.b h)).symm (eu m (ed M X.b h) z) 0)
    rw [e2]
    have := (H.ξ_mid hT.z s1.le s2.le b1.le).1
    linarith
  · rw [e, ← t1, Homeomorph.symm_apply_apply] at e2
    rw [← e2] at b1
    change |-(1 / (X.T (ed M X.b h)).sl)| < _ at b1
    rw [abs_neg, abs_of_pos (by positivity)] at b1
    have : 1 / 8 ≤ 1 / (X.T (ed M X.b h)).sl := one_div_le_one_div_of_le s1 hT.sl_le
    linarith
  · rw [e, ← t2, Homeomorph.symm_apply_apply] at e2
    rw [← e2] at b1
    change |1 / (X.T (ed M X.b h)).sr| < _ at b1
    rw [abs_of_pos (by positivity)] at b1
    have : 1 / 8 ≤ 1 / (X.T (ed M X.b h)).sr := one_div_le_one_div_of_le s2 hT.sr_le
    linarith

lemma ed_ends {h : Dart N x Y} {z : ℝ²} (h1 : z ≠ (ed M X.b h).s₁)
    (h2 : z ≠ (ed M X.b h).s₂) : z ≠ h.s₁ ∧ z ≠ h.s₂ := by
  rw [ed] at h1 h2
  cases hb : X.b h
  · rw [hb] at h1 h2
    simp only [Bool.cond_false] at h1 h2
    obtain ⟨o1, o2, -⟩ := h.op_spec M
    rw [o1] at h1
    rw [o2] at h2
    exact ⟨h2, h1⟩
  · rw [hb] at h1 h2
    exact ⟨h1, h2⟩

variable {St Jf : PairFam (Dart N x Y)} {D : Dart N x Y → ℝ² → ℝ² →L[ℝ] ℝ}
  {na nb : Dart N x Y → ℝ²} {t' Q' : Dart N x Y → ℝ²}
  (Pa : Parts M X.Q X.t (ra M F V g r m s X.b) (rb M F V g r m s X.b) θ St X.cF X.tF Jf D X.TT X.CC)
  (hθ : ThinOK κ K θ)

include Pa hθ

/-- **The teeth are in the region of the tent**, in the domain without the sites. -/
theorem teeth_dom {h : Dart N x Y} (hne : (h.op M).q ≠ h.q) {z : ℝ²} (hz : z ∈ (X.NT h).Ω) :
    z ∈ Parts.dom N x Y ∧
    z ∈ Parts.set M X.Q X.t (ra M F V g r m s X.b) (rb M F V g r m s X.b) X.TT X.CC (.ten h) := by
  obtain ⟨c1, c2, c3⟩ := X.teeth_core hne hz
  obtain ⟨n1, n2⟩ := X.ed_ends c2 c3
  have c4 := (Pa.tent_closed h hne).2.2 c1
  have c5 := Pa.tent_thin h hne z c4
  have c6 := thin_tri M hne hθ.nonneg hθ.half hθ.gap c5
  refine ⟨⟨?_, fun q hs ↦ ?_⟩, hne, c4, c6⟩
  · have : z ∈ ⋃ q, tri (Y.S q) := by
      rcases c6 with h | h <;> exact mem_iUnion.2 ⟨_, h⟩
    rw [Y.iUnion_S M.hA M.ha M.ha' M.hβ] at this
    exact this
  · rcases c6 with h6 | h6
    · rcases thin_site M hne (.inl ⟨rfl, rfl⟩) hθ.nonneg hθ.gap h6 c5 (site_all M h6 hs) with h | h
      exacts [n1 h, n2 h]
    · rcases thin_site M hne (.inr ⟨rfl, rfl⟩) hθ.nonneg hθ.gap h6 c5 (site_all M h6 hs) with h | h
      exacts [n1 h, n2 h]

omit Pa hθ in
/-- **The junctions** are in the domain without the sites. -/
theorem jun_dom {δj Cj Cδj : ℝ} (I : X.Iso δj Cj Cδj) (h : Dart N x Y) {z : ℝ²}
    (hz : z ∈ (I.NJ h).Ω) : z ∈ Parts.dom N x Y ∧ z ∈ junction X.Q X.t h := by
  have h1 : z ∈ junction X.Q X.t h := by
    change phx (e 0) (X.O h) (X.Λ (X.rep h)) z ∈ (I.R (X.rep h)).Ω at hz
    rw [(I.ok h).Ω, phx_e0] at hz
    rw [← X.pJ_c h z]
    exact (X.mem_junction h _).2 (subset_closure hz)
  refine ⟨⟨?_, fun q ↦ X.lines.junction_no_site X.small h h1 q⟩, h1⟩
  have : z ∈ ⋃ q, tri (Y.S q) :=
    mem_iUnion.2 ⟨_, interior_subset (X.lines.junction_interior X.small h h1)⟩
  rw [Y.iUnion_S M.hA M.ha M.ha' M.hβ] at this
  exact this

/-- **The teeth of two edges are disjoint.** -/
theorem teeth_teeth {h h' : Dart N x Y} (hne : (h.op M).q ≠ h.q) (hne' : (h'.op M).q ≠ h'.q)
    {z : ℝ²} (hz : z ∈ (X.NT h).Ω) (hz' : z ∈ (X.NT h').Ω) : h' = h ∨ h' = h.op M := by
  by_contra! hcon
  obtain ⟨n1, n2⟩ := hcon
  obtain ⟨c1, c2, c3⟩ := X.teeth_core hne hz
  obtain ⟨m1, m2⟩ := X.ed_ends c2 c3
  obtain ⟨⟨hd1, hd2⟩, -, a1, a2⟩ := X.teeth_dom Pa hθ hne hz
  obtain ⟨-, -, b1, b2⟩ := X.teeth_dom Pa hθ hne' hz'
  have a3 := Pa.tent_thin h hne z a1
  have b3 := Pa.tent_thin h' hne' z b1
  -- two sides of the edges with the same triangle
  have key : ∀ {f f' : Dart N x Y} {ν ν' : ℝ}, Side M h f ν → Side M h' f' ν' →
      f'.q = f.q → z ∈ tri (Y.S f.q) → False := fun hS hS' hq hf ↦ by
    rcases (tents_meet M hne hne' hS hS' hq n1 n2 hθ.nonneg hθ.half hθ.gap hθ.far hf a3 b3).1
      with e | e
    exacts [m1 e, m2 e]
  -- a third edge
  have step : ∀ {f f' : Dart N x Y} {ν ν' : ℝ}, Side M h f ν → Side M h' f' ν' → z ∈ tri (Y.S f.q) →
      z ∈ tri (Y.S f'.q) → False := fun {f f' ν ν'} hS hS' hf hf' ↦ by
    by_cases hq : f'.q = f.q
    · exact key hS hS' hq hf
    obtain ⟨e, e1, e2, t, t0, t1, ht⟩ := two_tri M (Ne.symm hq) hf hf' (hd2 _)
    have g1 : (e.op M).q ≠ e.q := by rw [e1, e2]; exact hq
    have c4 :=
      Pa.tent_thin e g1 z ((Pa.tent_closed e g1).2.2 (by rw [ht]; exact Pa.seg_core e g1 t t0 t1))
    -- the third edge is the first one, and it is the second one
    have k1 : e = h ∨ e = h.op M := by
      by_contra! hc
      rcases (tents_meet M hne g1 hS (.inl ⟨rfl, rfl⟩) e1 hc.1 hc.2 hθ.nonneg hθ.half hθ.gap hθ.far
        hf a3 c4).1 with e | e
      exacts [m1 e, m2 e]
    have k2 : e = h' ∨ e = h'.op M := by
      by_contra! hc
      obtain ⟨-, d2, d3⟩ := X.teeth_core hne' hz'
      obtain ⟨m3, m4⟩ := X.ed_ends d2 d3
      rcases (tents_meet M hne' g1 hS' (.inr ⟨rfl, rfl⟩) e2 hc.1 hc.2 hθ.nonneg hθ.half hθ.gap
        hθ.far hf' b3 c4).1 with e | e
      exacts [m3 e, m4 e]
    rcases k1 with k1 | k1 <;> rcases k2 with k2 | k2
    · exact n1 (k2.symm.trans k1)
    · exact n2 (by rw [← k1, k2, op_op])
    · exact n2 (k2.symm.trans k1)
    · exact n1 (by rw [← op_op M h', ← k2, k1, op_op])
  rcases a2 with a2 | a2 <;> rcases b2 with b2 | b2
  · exact step (.inl ⟨rfl, rfl⟩) (.inl ⟨rfl, rfl⟩) a2 b2
  · exact step (.inl ⟨rfl, rfl⟩) (.inr ⟨rfl, rfl⟩) a2 b2
  · exact step (.inr ⟨rfl, rfl⟩) (.inl ⟨rfl, rfl⟩) a2 b2
  · exact step (.inr ⟨rfl, rfl⟩) (.inr ⟨rfl, rfl⟩) a2 b2

/-- **The teeth and the junctions are disjoint.** -/
theorem teeth_jun {δj Cj Cδj : ℝ} (I : X.Iso δj Cj Cδj) {h h' : Dart N x Y} (hne : (h.op M).q ≠ h.q)
    {z : ℝ²} (hz : z ∈ (X.NT h).Ω) (hz' : z ∈ (I.NJ h').Ω) : False := by
  obtain ⟨⟨hd1, hd2⟩, -, a1, a2⟩ := X.teeth_dom Pa hθ hne hz
  obtain ⟨-, b1⟩ := X.jun_dom I h' hz'
  have b2 := X.lines.junction_interior X.small h' b1
  have a3 := Pa.tent_thin h hne z a1
  have key : ∀ {f : Dart N x Y} {ν : ℝ}, Side M h f ν → z ∈ tri (Y.S f.q) → False :=
    fun {f ν} hS hf ↦ by
    by_cases hq : h'.q = f.q
    · exact (X.lines.tent_regions X.small hne hS hθ.nonneg hθ.gap hf a3).2.2 h' hq b1
    · refine Y.no_common M.hA M.ha M.ha' M.hβ hq (z := z) (fun l ↦ ?_) hf
      refine lt_of_le_of_ne ((mem_tri_iff (M.sited h'.q).orient).1 (interior_subset b2) l)
        fun hl ↦ ?_
      obtain ⟨i, hi, hs⟩ := exists_interval (M.sited h'.q) (interior_subset b2) hl.symm
      exact center_side M hi hs (θ := 0) (by rw [mul_zero]; exact (mG_le M h').1.le)
          (X.lines.small_ball X.small) (by simp) (X.lines.junction_near X.small b1)
  rcases a2 with a2 | a2
  · exact key (.inl ⟨rfl, rfl⟩) a2
  · exact key (.inr ⟨rfl, rfl⟩) a2

omit Pa hθ in
/-- **Two junctions are disjoint.** -/
theorem jun_jun {δj Cj Cδj : ℝ} (I : X.Iso δj Cj Cδj) {h h' : Dart N x Y}
    {z : ℝ²} (hz : z ∈ (I.NJ h).Ω) (hz' : z ∈ (I.NJ h').Ω) : X.rep h = X.rep h' :=
  X.rep_eq h h' (X.lines.junctions_disjoint X.small (X.jun_dom I h hz).2 (X.jun_dom I h' hz').2)

/-! ### The new pair is admissible -/

/-- The new pair is admissible in the teeth. -/
theorem teeth_adm (hβ : ∀ h : Dart N x Y, 0 < R.β h.s₁) (hC : ∀ n, 0 ≤ Cδ' n)
    {F₁ : ℝ² → ℝ} {V₁ : ℝ² → ℝ²} (hF : ∀ z ∈ Parts.dom N x Y,
    ∀ i, z ∈ Parts.set M X.Q X.t (ra M F V g r m s X.b) (rb M F V g r m s X.b) X.TT X.CC i →
    F₁ z = Parts.fG St X.cF X.tF Jf i z ∧ V₁ z = Parts.fV St X.cF X.tF Jf i z)
    {h : Dart N x Y} (hne : (h.op M).q ≠ h.q) : Admissible δ' (4 * Cδ' (X.n h)) F₁ V₁ (X.NT h) := by
  obtain ⟨G₀, V₀, H⟩ := X.ret h hne
  obtain ⟨v0, v1, -⟩ := (ed M X.b h).dir_spec M
  have h1 := H.adm.ph (hC _) (gam M F V g A r m s (ed M X.b h)) (t := (ed M X.b h).dir)
      (C := (ed M X.b h).cut m) v1 v0 (hβ (ed M X.b h))
  refine h1.congr fun q hq ↦ ?_
  obtain ⟨a1, a2⟩ := X.teeth_dom Pa hθ hne hq
  exact hF q a1 _ a2

omit Pa hθ in
/-- The new pair is admissible in the junctions. -/
theorem jun_adm {δj Cj Cδj : ℝ} (I : X.Iso δj Cj Cδj) (hC : 0 ≤ Cδj) {F₁ : ℝ² → ℝ} {V₁ : ℝ² → ℝ²}
    (hF : ∀ z ∈ Parts.dom N x Y,
    ∀ i, z ∈ Parts.set M X.Q X.t (ra M F V g r m s X.b) (rb M F V g r m s X.b) X.TT X.CC i →
    F₁ z = Parts.fG St X.cF X.tF I.jF i z ∧ V₁ z = Parts.fV St X.cF X.tF I.jF i z)
    (h : Dart N x Y) : Admissible δj (4 * Cδj) F₁ V₁ (I.NJ h) := by
  have O := X.jun h
  obtain ⟨Λ', H', U', hu, e1, e2, e3⟩ := O.units
  have hU : X.H (X.rep h) ^ 2 = X.Λ (X.rep h) * X.U (X.rep h) := by
    rw [e1, e2, e3, mul_pow, hu.pos.2.2.2]
    ring
  have h1 := (I.ok h).adm.ph hC (X.γ h) (t := e 0) (C := X.O h) (by simp [e]) O.Λ_pos
      (div_pos O.H_pos O.Λ_pos)
  rw [(ph_jun (X.γ h) (X.O h) O.Λ_pos hU _ (I.V (X.rep h))).1,
    (ph_jun (X.γ h) (X.O h) O.Λ_pos hU _ (I.V (X.rep h))).2] at h1
  refine h1.congr fun q hq ↦ ?_
  obtain ⟨a1, a2⟩ := X.jun_dom I h hq
  exact hF q a1 (.jun h) a2

end Build

end Dyadic.Dart

end Confinement
