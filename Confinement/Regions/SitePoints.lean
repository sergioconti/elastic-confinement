/-
Copyright (c) 2026 Sergio Conti, Francesco Maggi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sergio Conti, Francesco Maggi
-/
import Confinement.Regions.BuildCentered

/-!
# The regions at the sites

[CM], Section 3.2, proof of (3.4). The pair in Section 7.2 is defined in the domain without the
sites. A site is contained only in its own cells and in the tents of its edges, and all these pairs
have the same value there (`Build.at_site`). So the pair can be extended to the sites, with the
value `(sVG, sVV)` in the definition (4.3).
-/

open Set Metric Filter Topology
open scoped RealInnerProductSpace NNReal

namespace Confinement

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)

open GFrame (J inner_two)

namespace Dyadic.Dart

variable {a₀ κ K B : ℝ} {F : ℝ² → ℝ} {V : ℝ² → ℝ²} {R : Region} {N : ℕ} {x : Key × ℕ → ℝ}
  {Y : Coord R.β R.A a₀} {G : ℝ² → ℝ} {Z : ℝ² → ℝ²} {g : Fc R.β R.A a₀ → ℝ²}
  {A : Fc R.β R.A a₀ → ℝ² →L[ℝ] ℝ²} {M : MeshOK κ K N x Y} {r : ℝ} {m s : Dart N x Y → ℝ}

/-- The values of the pair (4.3) at the site. -/
noncomputable def sVG (F G : ℝ² → ℝ) (r : ℝ) (z : ℝ²) : ℝ := r * G z + (1 - r) * F z
noncomputable def sVV (F G : ℝ² → ℝ) (V Z : ℝ² → ℝ²) (r : ℝ) (z : ℝ²) : ℝ² :=
  r ^ 2 • Z z + (2 * r * (1 - r) * (G z - F z)) • dvec F z + (1 - r ^ 2) • V z

lemma site_val (M : MeshOK κ K N x Y) (S : ScalarOK B a₀ F R Y G g)
    (hZ : ∀ q, ∀ z ∈ tri (Y.S q), Z z = V (Y.S q 0) + A q (z - Y.S q 0)) (h : Dart N x Y) :
    sG K F V g r s h h.s₁ = sVG F G r h.s₁ ∧ sV K F V g A r s h h.s₁ = sVV F G V Z r h.s₁ := by
  have h1 := mem_T₁ h M
  have e1 : h.val F g h.s₁ = G h.s₁ := (S.aff h.q _ h1).symm
  have e2 : h.valZ V A h.s₁ = Z h.s₁ := (hZ h.q _ h1).symm
  have e3 : J (0 : ℝ²) = 0 := by
    ext i; revert i; exact Fin.forall_fin_two.2 ⟨by simp [J], by simp [J]⟩
  constructor
  · rw [sG, e1, SiteJet.fG, sVG]
    change r * G h.s₁ + (1 - r) * (F h.s₁ + ⟪dvec F h.s₁, h.s₁ - h.s₁⟫) = _
    rw [sub_self, inner_zero_right, add_zero]
  · rw [sV, e1, e2, SiteJet.fZ, sVV]
    change r ^ 2 • Z h.s₁ + (2 * r * (1 - r) * (G h.s₁ - F h.s₁)) • dvec F h.s₁ + ((1 - r) ^ 2 *
      ⟪dvec F h.s₁, h.s₁ - h.s₁⟫) • dvec F h.s₁ + (1 - r ^ 2) • (V h.s₁ + _ • J (h.s₁ - h.s₁)) = _
    rw [sub_self, inner_zero_right, mul_zero, zero_smul, add_zero, e3, smul_zero, add_zero]

/-- A site is almost closest only to itself. -/
lemma tied_site (M : MeshOK κ K N x Y) {ε : ℝ} (hε : Small κ K ε)
    {q : Fc R.β R.A a₀} {z u : ℝ²} (hz : z ∈ sites N (Y.S q) (qt N x q))
    (h : Tied N x Y q (tC κ K * ε) z u) : z = u := by
  by_contra hne
  have hK := M.one_le
  have hκ := M.κ_pos
  have hl : 0 < edgeH (eA q.1) (eB q.1) := edgeH_e_pos q.1
  obtain ⟨l, hl'⟩ : ∃ l, l = edgeH (eA q.1) (eB q.1) := ⟨_, rfl⟩
  have h1 := h.2 z hz
  rw [gap, dist_self] at h1
  have h2 := sites_sep (M.sited q) (M.diam q) hz h.1 hne
  have h5 : dist z u ≤ K * edgeH (eA q.1) (eB q.1) :=
    M.diam q _ (sites_subset (M.sited q) hz) _ (sites_subset (M.sited q) h.1)
  rw [← hl'] at h1 h2 h5 hl
  have h3 : κ * l ≤ K * dist z u := by
    refine le_of_mul_le_mul_right ?_ hl
    calc _ = κ * l ^ 2 := by ring
      _ ≤ _ := h2
      _ = _ := by ring
  have hk : κ ≤ K ^ 2 := by
    refine le_of_mul_le_mul_right ?_ hl
    calc _ ≤ K * dist z u := h3
      _ ≤ K * (K * l) := by gcongr
      _ = _ := by ring
  have h4 : dist z u ^ 2 < mG κ K * l ^ 2 := by
    have := mul_lt_mul_of_pos_right hε.tied (pow_pos hl 2)
    linarith
  have h6 : (κ * l) ^ 2 ≤ K ^ 2 * dist z u ^ 2 := by
    rw [← mul_pow]
    gcongr
  have h7 : K ^ 2 * (mG κ K * l ^ 2) ≤ (κ * l) ^ 2 := by
    rw [mG]
    calc _ = κ / (8 * K ^ 2) * (κ * l) ^ 2 := by field_simp
      _ ≤ 1 * (κ * l) ^ 2 := by
        gcongr
        rw [div_le_one (by positivity)]
        nlinarith
      _ = _ := one_mul _
  have h8 := mul_lt_mul_of_pos_left h4 (by positivity : 0 < K ^ 2)
  linarith

/-! ### The tips of the tents -/

section

variable {K₀ : ℝ} {e : Dart N x Y} {n : ℕ} {k : Cst} {T : Th k}
  (hT : TentPar M F V g r m s K₀ e n T) {δ' C Cδ' : ℝ} {G₀ : ℝ² → ℝ} {V₀ : Fin 2 → ℝ² → ℝ}
  {Φ : ℝ² ≃ₜ ℝ²} {g' : ℝ² → ℝ} {v' : ℝ² → ℝ²} {R' : Region}
  (H : Th.Returned T (dd M g r e) n ((nums M F V g r m s e).p 0)
  ((nums M F V g r m s e).p 1) (nums M F V g r m s e).ω ((nums M F V g r m s e).b 0)
  ((nums M F V g r m s e).b 1) (nums M F V g r m s e).c δ' C Cδ' G₀ V₀ Φ g' v' R')

include hT H

/-- The width is zero at the sites. -/
theorem TentPar.tip {z : ℝ²} (h : z = e.s₁ ∨ z = e.s₂) :
    Φ.symm (eu m e z) 1 = 0 ∧ T.ξ (Φ.symm (eu m e z) 0) = 0 := by
  have s1 := hT.sl_pos
  have s2 := hT.sr_pos
  have hw := T.w₀_pos
  have hc : (2 * n + 1) * T.w₀ ≤ 1 / 320 := H.cut.trans (le_of_eq (by rw [hT.Λ]; norm_num))
  have hw1 : T.w₀ ≤ 1 / 320 := by
    have : 0 ≤ (n : ℝ) * T.w₀ := by positivity
    linarith
  have key : ∀ t, 0 < t → t ≤ 8 → T.w₀ / 4 ≤ 1 / t := fun t t0 t1 ↦ by
    have : 1 / 8 ≤ 1 / t := one_div_le_one_div_of_le t0 t1
    linarith
  obtain ⟨t1, t2⟩ := hT.tips H
  rcases h with rfl | rfl
  · rw [← t1, Homeomorph.symm_apply_apply]
    refine ⟨rfl, ?_⟩
    change T.ξ (-(1 / T.sl)) = 0
    rw [(T.ξ_left (by linarith [key _ s1 hT.sl_le])).1, hT.z, mul_neg, mul_one_div_cancel s1.ne']
    ring
  · rw [← t2, Homeomorph.symm_apply_apply]
    refine ⟨rfl, ?_⟩
    change T.ξ (1 / T.sr) = 0
    rw [(T.ξ_right (key _ s2 hT.sr_le)).1, hT.z, mul_one_div_cancel s2.ne']
    ring

/-- **The values at the sites** are those of the strip. -/
theorem TentPar.tip_strip {ν : ℝ} (hν : ν = 1 ∨ ν = -1) {z : ℝ²} (h : z = e.s₁ ∨ z = e.s₂)
    {Yk ζ C₁ : ℝ} {P₁ : Six.Par} {F₁ : ℝ² → ℝ} {V₁ : ℝ² → ℝ²} {Φ₁ :
    ℝ² ≃ₜ ℝ²} {g₁ : ℝ² → ℝ} {v₁ : ℝ² → ℝ²} (hY : 3 * T.ε ≤ Yk) (St : let E := nums M F V g r m s e
      Th.Strand T n Yk (dd M g r e) ν 1 (E.p 0) (E.p 1) E.ω (E.b 0) (E.b 1) E.c ζ C₁ Φ
      g' v' P₁ F₁ V₁ Φ₁ g₁ v₁) : eG M F V g A r m s e g' z = eG M F V g A r m s e g₁ z ∧
      eV M F V g A r m s e g' v' z = eV M F V g A r m s e g₁ v₁ z := by
  have hε := T.hε
  obtain ⟨a1, a2⟩ := hT.tip H h
  have a3 : eu m e z 1 = 0 := by rw [← a1, ← H.snd (Φ.symm (eu m e z)), Homeomorph.apply_symm_apply]
  have HS : HasSided M F V g r m s K₀ ζ n Yk C₁ e ν g₁ v₁ := by
    refine ⟨P₁, F₁, V₁, Φ₁, ?_⟩
    dsimp only
    rw [← hT.w, ← hT.l]
    exact St.sided
  have y5 : |eu m e z 1| < Yk := by rw [a3, abs_zero]; linarith
  suffices g' (eu m e z) = g₁ (eu m e z) ∧ v' (eu m e z) = v₁ (eu m e z) from e_congr this.1 this.2
  rcases hT.outer' H (e := e) (z := z) hν (by rw [a3, mul_zero]) (by rw [a1, abs_zero]; linarith)
      (by rw [a1, a2, abs_zero]) (by rw [a1, a2, abs_zero, mul_zero]) with
      ⟨b1, b2, b3⟩ | ⟨-, -, b⟩ | ⟨b1, b2, b3⟩
  · obtain ⟨d1, d2⟩ := strip_outL HS y5 b1
    exact ⟨by rw [b2, d1]; ring, by rw [b3, d2]⟩
  · exact b _ _ _ _ _ _ _ _ _ _ hY St
  · obtain ⟨d1, d2⟩ := strip_outR HS hT.u.ne' hT.T₀.ne' y5 b1
    exact ⟨by rw [b2, d1], by rw [b3, d2]⟩

end

/-! ### The regions which contain a site -/

namespace Build

variable {P : Dart N x Y → ℝ²} {K₀ ζ d₀ d₁ Yk Rk Rc θ δ' : ℝ} {N₀ : ℕ} {C₁ Cδ' Cs : ℕ → ℝ}
  {k : Cst} {G' : ℕ → ℕ → Pc.Th × ℝ² → ℝ} {W' : ℕ → ℕ → Pc.Th × ℝ² → ℝ²} {Tj : ℝ≥0}
  (X : Build M F V g A r P m s K₀ ζ d₀ d₁ Yk Rk Rc θ δ' N₀ C₁ Cδ' Cs k G' W' Tj)

/-- The tent and the strip have the same values at the sites. -/
lemma tent_tip (h : Dart N x Y) (hq : (h.op M).q ≠ h.q) {z : ℝ²} (hz : z = h.s₁ ∨ z = h.s₂) :
    X.tF.G h z = X.cF.G h z ∧ X.tF.V h z = X.cF.V h z ∧ z ∉ X.CC h := by
  obtain ⟨G₀, V₀, H⟩ := X.ret h hq
  obtain ⟨C₂, P₁, F₁, V₁, Φ₁, St⟩ := X.strand h hq
  have h1 : z = (ed M X.b h).s₁ ∨ z = (ed M X.b h).s₂ := by
    rcases X.ends h with ⟨e1, e2⟩ | ⟨e1, e2⟩ <;> rw [e1, e2]
    exacts [hz, hz.symm]
  have hν : sg X.b h = 1 ∨ sg X.b h = -1 := by
    rcases ed_side (M := M) (b := X.b) h with ⟨h, -⟩ | ⟨h, -⟩ <;> simp [h]
  obtain ⟨a1, a2⟩ := (X.par h hq).tip_strip (A := A) H hν h1 (X.width h hq).1 St
  refine ⟨a1, a2, fun h2 ↦ ?_⟩
  obtain ⟨b1, b2⟩ := (X.par h hq).tip H h1
  have h2 : |(X.Φ (ed M X.b h)).symm (eu m (ed M X.b h) z) 1| <
      9 / 4 * (X.T (ed M X.b h)).ξ ((X.Φ (ed M X.b h)).symm (eu m (ed M X.b h) z) 0) := h2
  rw [b1, b2, abs_zero, mul_zero] at h2
  exact h2.false

variable {X} {St W : PairFam (Dart N x Y)} {D : Dart N x Y → ℝ² → ℝ² →L[ℝ] ℝ}

/-- **The value of all regions at a site.** -/
theorem at_site (S : ScalarOK B a₀ F R Y G g)
    (hZ : ∀ q, ∀ z ∈ tri (Y.S q), Z z = V (Y.S q 0) + A q (z - Y.S q 0)) (hθ : ThinOK κ K θ)
    (hSt : St = ⟨sG K F V g r s, sV K F V g A r s⟩) (Pa : Parts M X.Q X.t (ra M F V g r m s X.b)
    (rb M F V g r m s X.b) θ St X.cF X.tF W D X.TT X.CC) {i : Pc4 (Dart N x Y)} {z : ℝ²}
    (hz : z ∈ Parts.set M X.Q X.t (ra M F V g r m s X.b) (rb M F V g r m s X.b) X.TT X.CC i)
    {q : Fc R.β R.A a₀} (hs : z ∈ sites N (Y.S q) (qt N x q)) :
    Parts.fG St X.cF X.tF W i z = sVG F G r z ∧ Parts.fV St X.cF X.tF W i z = sVV F G V Z r z := by
  have H := X.lines
  have hε := X.small
  have val : ∀ h : Dart N x Y, h.s₁ = z → St.G h z = sVG F G r z ∧ St.V h z = sVV F G V Z r z :=
    fun h hh ↦ by
    subst hh
    rw [hSt]
    exact site_val M S hZ h
  -- the tents, in one of the two triangles
  have ten : ∀ h : Dart N x Y, (h.op M).q ≠ h.q → z ∈ X.TT h → z ∈ tri (Y.S h.q) →
      X.tF.G h z = sVG F G r z ∧ X.tF.V h z = sVV F G V Z r z := fun h hne h1 h2 ↦ by
    have h3 := site_all M h2 hs
    have h4 := thin_site M hne (.inl ⟨rfl, rfl⟩) hθ.nonneg hθ.gap h2 (Pa.tent_thin h hne z h1) h3
    obtain ⟨t1, t2, -⟩ := X.tent_tip h hne h4
    rw [t1, t2]
    -- the site is in its cell
    have h5 : z ∈ cell X.Q (ra M F V g r m s X.b) (rb M F V g r m s X.b) h.q z := by
      rcases H.cover hε h2 with ⟨f, -, h6⟩ | ⟨f, hf, h6⟩ | ⟨u, hu, h6⟩
      · exact absurd hs (H.junction_no_site hε f h6 q)
      · obtain ⟨c1, c2⟩ := H.tied_corridor hε.one h6
        have h3' := hf ▸ h3
        exact absurd ((tied_site M hε h3' c1).symm.trans (tied_site M hε h3' c2)) f.tr.v.n₁₂
      · have := tied_site M hε h3 (H.tied_cell hε.one hu h6)
        rwa [← this] at h6
    rcases h4 with h4 | h4
    · obtain ⟨c1, c2, -⟩ := Pa.strip_a h z h2 ((h5.2 h rfl).1 h4.symm)
      obtain ⟨d1, d2⟩ := val h h4.symm
      exact ⟨c1.trans d1, c2.trans d2⟩
    · obtain ⟨c1, c2, -⟩ := Pa.strip_b h z h2 ((h5.2 h rfl).2 h4.symm)
      obtain ⟨d1, d2⟩ := val h.nxt h4.symm
      exact ⟨c1.trans d1, c2.trans d2⟩
  rcases i with h | h | h | h
  · have h2 := hz.1.1
    have := tied_site M hε (site_all M h2 hs) (H.tied_cell hε.one h.tr.v.c₁.1 hz.1)
    exact val h this.symm
  · have h3 := site_all M hz.1.1 hs
    obtain ⟨c1, c2⟩ := H.tied_corridor hε.one hz.1
    exact absurd ((tied_site M hε h3 c1).symm.trans (tied_site M hε h3 c2)) h.tr.v.n₁₂
  · obtain ⟨hne, h1, h2 | h2⟩ := hz
    · exact ten h hne h1 h2
    · obtain ⟨-, e2, e3, e4⟩ := Pa.tent_op h hne
      obtain ⟨e1, -, -, -⟩ := Pa.tent_op h hne
      have := ten (h.op M) (by rw [op_op]; exact hne.symm) (by rw [e1]; exact h1) h2
      rwa [e3, e4] at this
  · exact absurd hs (H.junction_no_site hε h hz q)

end Build

end Dyadic.Dart

end Confinement
