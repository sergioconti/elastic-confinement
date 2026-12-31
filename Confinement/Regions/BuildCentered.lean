/-
Copyright (c) 2026 Sergio Conti, Francesco Maggi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sergio Conti, Francesco Maggi
-/
import Confinement.Regions.RegionCentered

/-!
# The new pair in the regions of the construction

[CM], Section 3.2, proof of (3.4). In each region the new pair differs from the given one by a pair
with the Lipschitz constants in (3.4), at every point of the closed region (`Build.Iso.region_lp`).
The constant depends on `Cδ` and on the constants of the strips, of the teeth and of the junctions,
and not on `ρ`.
-/

open Set Metric Filter Topology
open scoped RealInnerProductSpace NNReal

namespace Confinement

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)

open GFrame (J inner_two)

namespace Dyadic.Dart.Build

lemma lip_of {E : Type*} [NormedAddCommGroup E] {C c : ℝ} {f : ℝ² → E}
    (h : LipschitzWith C.toNNReal f) (h1 : C ≤ c) (h0 : 0 ≤ c)
    (a b : ℝ²) : ‖f a - f b‖ ≤ c * ‖a - b‖ := by
  have := h.dist_le_mul a b
  rw [dist_eq_norm, dist_eq_norm] at this
  refine this.trans ?_
  gcongr
  rw [Real.coe_toNNReal']
  exact max_le h1 h0

variable {a₀ κ K : ℝ} {R : Region} {N : ℕ} {x : Key × ℕ → ℝ} {Y : Coord R.β R.A a₀}
variable {M : MeshOK κ K N x Y} {F : ℝ² → ℝ} {V : ℝ² → ℝ²} {g : Fc R.β R.A a₀ → ℝ²}
  {A : Fc R.β R.A a₀ → ℝ² →L[ℝ] ℝ²} {r : ℝ} {P : Dart N x Y → ℝ²}
  {m s : Dart N x Y → ℝ} {K₀ ζ d₀ d₁ Yk Rk Rc θ δ' : ℝ} {N₀ : ℕ} {C₁ Cδ' Cs : ℕ → ℝ}
  {k : Cst} {G' : ℕ → ℕ → Pc.Th × ℝ² → ℝ} {W' : ℕ → ℕ → Pc.Th × ℝ² → ℝ²} {Tj : ℝ≥0}
  {X : Build M F V g A r P m s K₀ ζ d₀ d₁ Yk Rk Rc θ δ' N₀ C₁ Cδ' Cs k G' W' Tj} {δj Cj Cδj : ℝ}
  (I : X.Iso δj Cj Cδj)

/-- The constant in the junctions, where `D` is a bound for their size. -/
def cJ (Tj Cj D : ℝ) : ℝ := 1 + Tj + Cj * D + Cj * (Tj + D * (Tj + D))

/-- The units of a junction. -/
lemma jun_units (h : Dart N x Y) (hl1 : 6 * K₀ * (1 - r ^ 2) ≤ 1) : X.H (X.rep h) ≤
    R.β (X.rep h).s₁ * X.Λ (X.rep h) ∧ X.U (X.rep h) ≤ R.β (X.rep h).s₁ ^ 2 * X.Λ (X.rep h) := by
  have O := X.jun h
  obtain ⟨Λ', H', U', hu, e1, e2, e3⟩ := O.units
  have hK0 : 0 < K₀ := by linarith [hu.one_le]
  have hl := Unit.l_pos hK0 hu.τ_pos
  have l1 : Unit.l K₀ (1 - r ^ 2) ≤ 1 := Unit.l_le hK0 hu.τ_pos zero_le_one (by rwa [one_pow])
  have hβ := hu.D_pos
  obtain ⟨p1, p2, p3, p4⟩ := hu.pos
  have hc : 0 < ch K d₀ (X.rep h) := by
    have := O.Λ_pos
    rw [e1] at this
    exact (mul_pos_iff_of_pos_left p1).1 this
  have k1 : H' ≤ R.β (X.rep h).s₁ * Λ' := by
    have e : H' = Unit.l K₀ (1 - r ^ 2) * (R.β (X.rep h).s₁ * Λ') := by rw [hu.eH, hu.eΛ]; ring
    rw [e]
    exact mul_le_of_le_one_left (by positivity) l1
  have k2 : U' ≤ R.β (X.rep h).s₁ ^ 2 * Λ' := by
    refine le_of_mul_le_mul_left ?_ p1
    rw [← p4]
    calc _ ≤ (R.β (X.rep h).s₁ * Λ') ^ 2 := by gcongr
      _ = _ := by ring
  rw [e1, e2, e3]
  constructor
  · rw [← mul_assoc]; gcongr
  · rw [← mul_assoc]; gcongr

/-- The pairs of the junctions are Lipschitz. -/
lemma Iso.jun_lip (hCj : 0 ≤ Cj) {D : ℝ} (hD : D = 16 * (Rc + 1) / gA κ K) (h : Dart N x Y) :
    (∀ a b, |I.G (X.rep h) a - I.G (X.rep h) b| ≤ cJ Tj Cj D * ‖a - b‖) ∧
    ∀ a b, ‖I.V (X.rep h) a - I.V (X.rep h) b‖ ≤ cJ Tj Cj D * ‖a - b‖ := by
  have O := X.jun h
  have I' := I.ok h
  have D0 : 0 ≤ D := by rw [hD]; exact infDist_nonneg.trans (X.dJ_dist h 0)
  have T0 : (0 : ℝ) ≤ Tj := Tj.2
  have n1 : 0 ≤ Cj * D := by positivity
  have n2 : 0 ≤ Cj * (Tj + D * (Tj + D)) := by positivity
  constructor
  · intro a b
    have h1 := O.filled.lipG.dist_le_mul a b
    rw [Real.dist_eq, dist_eq_norm] at h1
    have h2 := seg_le (f := fun x ↦ I.G (X.rep h) x - X.Gf (X.rep h) x) (Ω := univ) (K := Cj * D)
        (fun q _ ↦ (I'.grad q).1) (fun q _ ↦ (I'.grad q).2.trans (by
      gcongr
      rw [hD]
      exact X.dJ_dist h q)) (subset_univ (segment ℝ a b))
    have h3 := abs_add_le (I.G (X.rep h) a - X.Gf (X.rep h) a -
        (I.G (X.rep h) b - X.Gf (X.rep h) b)) (X.Gf (X.rep h) a - X.Gf (X.rep h) b)
    rw [show I.G (X.rep h) a - X.Gf (X.rep h) a - (I.G (X.rep h) b - X.Gf (X.rep h) b) +
      (X.Gf (X.rep h) a - X.Gf (X.rep h) b) = I.G (X.rep h) a - I.G (X.rep h) b by ring] at h3
    have h4 := norm_nonneg (a - b)
    rw [cJ]
    nlinarith
  · intro a b
    have h1 := O.filled.lipV.dist_le_mul a b
    have h2 := (I'.lip_V D fun q ↦ by rw [hD]; exact X.dJ_dist h q).dist_le_mul a b
    rw [dist_eq_norm, dist_eq_norm] at h1 h2
    rw [Real.coe_toNNReal _ n2] at h2
    have h3 := norm_add_le (I.V (X.rep h) a - X.Vf (X.rep h) a -
        (I.V (X.rep h) b - X.Vf (X.rep h) b)) (X.Vf (X.rep h) a - X.Vf (X.rep h) b)
    rw [show I.V (X.rep h) a - X.Vf (X.rep h) a - (I.V (X.rep h) b - X.Vf (X.rep h) b) +
      (X.Vf (X.rep h) a - X.Vf (X.rep h) b) = I.V (X.rep h) a - I.V (X.rep h) b by abel] at h3
    have h4 := norm_nonneg (a - b)
    rw [cJ]
    nlinarith

/-- The first site of the oriented edge. -/
lemma ed_mem (h : Dart N x Y) : (ed M X.b h).s₁ ∈ tri (Y.S h.q) := by
  rw [ed]
  cases X.b h
  · rw [Bool.cond_false, (h.op_spec M).1]
    exact sites_subset (M.sited _) h.tr.v.c₂.1
  · rw [Bool.cond_true]
    exact mem_T₁ h M

/-- **The estimates in the regions.** -/
theorem Iso.region_lp {δ Cδ B : ℝ} {G : ℝ² → ℝ} {Z : ℝ² → ℝ²}
  (hG : Good δ Cδ a₀ F V R) (S : ScalarOK B a₀ F R Y G g) (hr0 : 0 ≤ r) (hr1 : r ≤ 1)
  (hZ : ∀ q, ∀ z ∈ tri (Y.S q), Z z = V (Y.S q 0) + A q (z - Y.S q 0))
  (hA : ∀ q d, ⟪A q d, d⟫ = ⟪g q, d⟫ ^ 2) (Ve : VectorOK B a₀ F V R Y G Z)
  (hsmall : cE K B * (δ + a₀) ≤ 1) (hs : ∀ h : Dart N x Y, |s h| ≤ 1)
  (hl1 : 6 * K₀ * (1 - r ^ 2) ≤ 1) (hCj : 0 ≤ Cj) {D c : ℝ} (hD : D = 16 * (Rc + 1) / gA κ K)
  (hc : 1 ≤ c) (c1 : ∀ n ≤ N₀, C₁ n ≤ c) (c2 : ∀ n ≤ N₀, Cs n ≤ c) (c3 : cJ Tj Cj D ≤ c)
  (ha : 4 * cT K * a₀ ≤ 1) {Mf : ℝ} (hM : ∀ x ∈ R.Ω, ‖dvec F x‖ ≤ Mf)
  (i : Pc4 (Dart N x Y)) {z : ℝ²}
  (hz : z ∈ Parts.set M X.Q X.t (ra M F V g r m s X.b) (rb M F V g r m s X.b) X.TT X.CC i) :
    let St : PairFam (Dart N x Y) := ⟨sG K F V g r s, sV K F V g A r s⟩
    DiffLp F V R (8 * (4 * cV κ K B + 2 * c + 20 + 5 * |Cδ|) ^ 2) Mf (Parts.fG St X.cF X.tF I.jF i)
    (Parts.fV St X.cF X.tF I.jF i) z := by
  intro St
  have c0 : 0 ≤ c := by linarith
  obtain ⟨-, v1⟩ := cV_ge M S
  have hp : 0 ≤ 4 * cV κ K B + 2 * c := by linarith
  rcases i with h | h | h | h
  · have hD := (data hG M S hsmall h).1
    refine diff_lp hG M ha hM h hz.1.1 (mem_T₁ h M) hp fun z' ↦ ?_
    refine (site_cen hG M S hr0 hr1 hZ hA Ve hsmall hs h z z').mono (by positivity) ?_
    gcongr
    linarith
  · obtain ⟨P', F', V', Φ', H⟩ := X.strip h
    have hn := c2 _ (X.teeth h).1
    exact diff_lp hG M ha hM (ed M X.b h) hz.1.1 (ed_mem h) hp fun z' ↦ edge_cen hG M S hr0 hr1 hZ
      hA Ve hsmall hs (ed M X.b h) hc (lip_of H.side.lip_g hn c0) (lip_of H.side.lip_v hn c0) z z'
  · obtain ⟨hne, -, hz⟩ := hz
    obtain ⟨G₀, V₀, H⟩ := X.ret h hne
    have hn := c1 _ (X.teeth h).1
    have e1 : (ed M X.b h).s₁ ∈ tri (Y.S (h.op M).q) := by
      obtain ⟨o1, o2, -⟩ := h.op_spec M
      rw [ed]
      cases X.b h
      · rw [Bool.cond_false]
        exact mem_T₁ _ M
      · rw [Bool.cond_true, ← o2]
        exact sites_subset (M.sited _) (h.op M).tr.v.c₂.1
    rcases hz with hz | hz
    · exact diff_lp hG M ha hM (ed M X.b h) hz (ed_mem h) hp fun z' ↦ edge_cen hG M S hr0 hr1 hZ hA
        Ve hsmall hs (ed M X.b h) hc (lip_of H.lip_g hn c0) (lip_of H.lip_v hn c0) z z'
    · exact diff_lp hG M ha hM (ed M X.b h) hz e1 hp fun z' ↦ edge_cen hG M S hr0 hr1 hZ hA Ve
        hsmall hs (ed M X.b h) hc (lip_of H.lip_g hn c0) (lip_of H.lip_v hn c0) z z'
  · have O := X.jun h
    obtain ⟨u1, u2⟩ := X.jun_units h hl1
    obtain ⟨l1, l2⟩ := I.jun_lip hCj hD h
    have hq : (X.rep h).q = h.q := (tri_q (X.rep_tri h)).1.symm
    have hz' : z ∈ tri (Y.S (X.rep h).q) := by
      rw [hq]; exact interior_subset (X.lines.junction_interior X.small h hz)
    exact diff_lp hG M ha hM (X.rep h) hz' (mem_T₁ _ M) hp fun z' ↦
      jun_cen hG M S hr0 hr1 hZ hA Ve hsmall hs (X.rep h) P O.Λ_pos O.H_pos.le O.U_pos.le u1 u2 hc
      (fun a b ↦ (l1 a b).trans (by gcongr)) (fun a b ↦ (l2 a b).trans (by gcongr)) (X.O h) z z'

end Dyadic.Dart.Build

end Confinement
