/-
Copyright (c) 2026 Sergio Conti, Francesco Maggi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sergio Conti, Francesco Maggi
-/
import Confinement.Regions.HessRegions
import Confinement.Regions.StepTwo

/-!
# (3.3) and (3.4) for the mesh

[CM], Proposition 3.1. The new pair of `mesh_new` is extended to `ℝ²`, by the values of (4.3) at the
sites and by the given pair outside of `Ω` (`Build.extend`). It is still admissible in the new sets,
and it satisfies (3.4), with constants which do not depend on `ρ` (`mesh_two`).
-/

open Set Metric Filter Topology MeasureTheory
open scoped RealInnerProductSpace NNReal ENNReal

namespace Confinement

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)

open GFrame (J inner_two)

namespace Dyadic.Dart

variable {a₀ κ K B : ℝ} {F : ℝ² → ℝ} {V : ℝ² → ℝ²} {R : Region} {N : ℕ} {x : Key × ℕ → ℝ}
  {Y : Coord R.β R.A a₀} {G : ℝ² → ℝ} {Z : ℝ² → ℝ²} {g : Fc R.β R.A a₀ → ℝ²}
  {A : Fc R.β R.A a₀ → ℝ² →L[ℝ] ℝ²} {M : MeshOK κ K N x Y} {r : ℝ} {m s : Dart N x Y → ℝ}

namespace Build

variable {P : Dart N x Y → ℝ²} {K₀ ζ d₀ d₁ Yk Rk Rc θ δ' : ℝ} {N₀ : ℕ} {C₁ Cδ' Cs : ℕ → ℝ}
  {k : Cst} {G' : ℕ → ℕ → Pc.Th × ℝ² → ℝ} {W' : ℕ → ℕ → Pc.Th × ℝ² → ℝ²} {Tj : ℝ≥0}
  {X : Build M F V g A r P m s K₀ ζ d₀ d₁ Yk Rk Rc θ δ' N₀ C₁ Cδ' Cs k G' W' Tj}
  {St W : PairFam (Dart N x Y)} {D : Dart N x Y → ℝ² → ℝ² →L[ℝ] ℝ}

/-- **The extension of the pair** to the sites and to the points outside of `Ω`. In `Ω` the new pair
is the one of each closed region which contains the point. -/
theorem extend (hG : ∀ q, 0 < R.β q ↔ q ∈ R.Ω) (S : ScalarOK B a₀ F R Y G g)
    (hZ : ∀ q, ∀ z ∈ tri (Y.S q), Z z = V (Y.S q 0) + A q (z - Y.S q 0)) (hθ : ThinOK κ K θ)
    (hSt : St = ⟨sG K F V g r s, sV K F V g A r s⟩) (Pa : Parts M X.Q X.t (ra M F V g r m s X.b)
    (rb M F V g r m s X.b) θ St X.cF X.tF W D X.TT X.CC) {F₁ : ℝ² → ℝ} {V₁ : ℝ² → ℝ²}
    (hF : ∀ z ∈ Parts.dom N x Y, ∀ i, z ∈ Parts.set M X.Q X.t (ra M F V g r m s X.b) (rb M F V g r m
    s X.b) X.TT X.CC i → F₁ z = Parts.fG St X.cF X.tF W i z ∧ V₁ z = Parts.fV St X.cF X.tF W i z) :
    ∃ (F₂ : ℝ² → ℝ) (V₂ : ℝ² → ℝ²), (∀ z ∈ Parts.dom N x Y, F₂ z = F₁ z ∧ V₂ z = V₁ z) ∧
    (∀ z ∉ R.Ω, F₂ z = F z ∧ V₂ z = V z) ∧ (∀ q : Fc R.β R.A a₀,
    ∀ z ∈ sites N (Y.S q) (qt N x q), F₂ z = sVG F G r z ∧ V₂ z = sVV F G V Z r z) ∧ ∀ z ∈ R.Ω,
    ∀ i, z ∈ Parts.set M X.Q X.t (ra M F V g r m s X.b) (rb M F V g r m s X.b) X.TT X.CC i →
    F₂ z = Parts.fG St X.cF X.tF W i z ∧ V₂ z = Parts.fV St X.cF X.tF W i z := by
  classical
  have hs : ∀ q : Fc R.β R.A a₀, ∀ z ∈ sites N (Y.S q) (qt N x q), 0 < R.β z :=
    fun q z hz ↦ by
    have : z ∈ ⋃ q, tri (Y.S q) := mem_iUnion.2 ⟨q, sites_subset (M.sited q) hz⟩
    rw [Y.iUnion_S M.hA M.ha M.ha' M.hβ] at this
    exact this
  have e1 : ∀ z ∈ Parts.dom N x Y, ¬∃ q, z ∈ sites N (Y.S q) (qt N x q) :=
    fun z hz ⟨q, hq⟩ ↦ hz.2 q hq
  let f₂ : ℝ² → ℝ := fun z ↦ if z ∈ Parts.dom N x Y then F₁ z
      else if ∃ q, z ∈ sites N (Y.S q) (qt N x q) then sVG F G r z else F z
  let v₂ : ℝ² → ℝ² := fun z ↦ if z ∈ Parts.dom N x Y then V₁ z
      else if ∃ q, z ∈ sites N (Y.S q) (qt N x q) then sVV F G V Z r z else V z
  have c1 : ∀ z ∈ Parts.dom N x Y, f₂ z = F₁ z ∧ v₂ z = V₁ z :=
    fun z hz ↦ ⟨ite_eq_left hz, ite_eq_left hz⟩
  have c2 : ∀ q : Fc R.β R.A a₀, ∀ z ∈ sites N (Y.S q) (qt N x q),
      f₂ z = sVG F G r z ∧ v₂ z = sVV F G V Z r z := fun q z hz ↦ by
    have h0 : z ∉ Parts.dom N x Y := fun h ↦ h.2 q hz
    exact ⟨(ite_eq_right h0).trans (ite_eq_left ⟨q, hz⟩),
      (ite_eq_right h0).trans (ite_eq_left ⟨q, hz⟩)⟩
  refine ⟨f₂, v₂, c1, fun z hz ↦ ?_, c2, fun z hz i hi ↦ ?_⟩
  · have h0 : z ∉ Parts.dom N x Y := fun h ↦ hz ((hG z).1 h.1)
    have h1 : ¬∃ q, z ∈ sites N (Y.S q) (qt N x q) := fun ⟨q, hq⟩ ↦ hz ((hG z).1 (hs q z hq))
    exact ⟨(ite_eq_right h0).trans (ite_eq_right h1), (ite_eq_right h0).trans (ite_eq_right h1)⟩
  · by_cases h : ∃ q, z ∈ sites N (Y.S q) (qt N x q)
    · obtain ⟨q, hq⟩ := h
      obtain ⟨a1, a2⟩ := at_site S hZ hθ hSt Pa hi hq
      obtain ⟨b1, b2⟩ := c2 q z hq
      exact ⟨b1.trans a1.symm, b2.trans a2.symm⟩
    · have hd : z ∈ Parts.dom N x Y := ⟨(hG z).2 hz, fun q hq ↦ h ⟨q, hq⟩⟩
      obtain ⟨a1, a2⟩ := hF z hd i hi
      obtain ⟨b1, b2⟩ := c1 z hd
      exact ⟨b1.trans a1, b2.trans a2⟩

/-- **The local estimate**, from the estimates in the closed regions. -/
theorem lp_of_regions (hG : ∀ q, 0 < R.β q ↔ q ∈ R.Ω) {θ : ℝ} (Pa :
    Parts M X.Q X.t (ra M F V g r m s X.b) (rb M F V g r m s X.b) θ St X.cF X.tF W D X.TT X.CC)
    {F₂ : ℝ² → ℝ} {V₂ : ℝ² → ℝ²}
    (hF : ∀ z ∈ R.Ω, ∀ i, z ∈ Parts.set M X.Q X.t (ra M F V g r m s X.b) (rb M F V g r m s X.b) X.TT
    X.CC i → F₂ z = Parts.fG St X.cF X.tF W i z ∧ V₂ z = Parts.fV St X.cF X.tF W i z) {C Mf : ℝ}
    (hlp : ∀ i, ∀ z ∈ Parts.set M X.Q X.t (ra M F V g r m s X.b) (rb M F V g r m s X.b) X.TT X.CC i,
    DiffLp F V R C Mf (Parts.fG St X.cF X.tF W i) (Parts.fV St X.cF X.tF W i) z)
    {z : ℝ²} (hz : z ∈ R.Ω) : DiffLp F V R C Mf F₂ V₂ z := by
  have H := X.lines
  have hε := X.small
  have hO : IsOpen {z | 0 < R.β z} := by
    have hc : Continuous R.β := by
      refine (LipschitzWith.of_dist_le_mul (K := R.A.toNNReal) fun z w ↦ ?_).continuous
      rw [Real.coe_toNNReal _ M.hA.le, Real.dist_eq, dist_eq_norm]
      exact M.hβ z w
    exact isOpen_lt continuous_const hc
  obtain ⟨I, h1, h2⟩ := near_of_finite (S :=
      Parts.set M X.Q X.t (ra M F V g r m s X.b) (rb M F V g r m s X.b) X.TT X.CC) hO (fun z hz ↦ by
    obtain ⟨U, hU, -, h1⟩ := Parts.finite_near M X.Q X.t _ _ X.TT X.CC
        (fun h ↦ (H.junction_interior hε h).trans interior_subset) hz
    exact ⟨U, hU, h1⟩) (Parts.closed Pa) (fun z hz ↦ Parts.cover H hε Pa hz) z ((hG z).2 hz)
  have h3 : ∀ᶠ y in 𝓝 z, ∀ i ∈ I, ‖Parts.fG St X.cF X.tF W i y - F y -
      (Parts.fG St X.cF X.tF W i z - F z)‖ ≤ C * R.β z * ‖y - z‖ ∧ ‖Parts.fV St X.cF X.tF W i y -
      V y - (Parts.fV St X.cF X.tF W i z - V z)‖ ≤ C * R.β z * (Mf + R.β z) * ‖y - z‖ :=
    (Finset.eventually_all I).2 fun i hi ↦ (hlp i z (h1 i hi)).1.and (hlp i z (h1 i hi)).2
  have h4 : ∀ᶠ y in 𝓝 z, ‖F₂ y - F y - (F₂ z - F z)‖ ≤
      C * R.β z * ‖y - z‖ ∧ ‖V₂ y - V y - (V₂ z - V z)‖ ≤ C * R.β z * (Mf + R.β z) * ‖y - z‖ := by
    filter_upwards [h2, h3, hO.mem_nhds ((hG z).2 hz)] with y ⟨i, hi, hy⟩ y2 y3
    obtain ⟨a1, a2⟩ := hF z hz i (h1 i hi)
    obtain ⟨b1, b2⟩ := hF y ((hG y).1 y3) i hy
    rw [a1, a2, b1, b2]
    exact y2 i hi
  exact ⟨h4.mono fun y hy ↦ hy.1, h4.mono fun y hy ↦ hy.2⟩

end Build

/-- **[CM], Proposition 3.1, (3.3) and (3.4), for the mesh.** The new pair `(F₂, V₂)` is equal to
`(F, V)` outside of `Ω`. In `Ω` it is the pair of each closed region. In the new sets it is
admissible, with the estimates of `mesh_new`. The difference from `(F, V)` is Lipschitz on `ℝ²`,
with the constants `C₂ B₀` and `C₂ B₀ (M + B₀)`, where `B₀` is a bound for `β` and `M` a bound for
the gradient of `F`. The constant `C₂` depends on `Cδ`, but not on `δ'`, on `K₀` and on `r`, hence
not on `ρ`. -/
theorem mesh_two {κ K B C : ℝ} (hκ : 0 < κ) (hK : 1 ≤ K) (hB : 1 ≤ B) (hC : 0 < C) :
    ∃ (k : Cst) (d₀ d₁ Yk Rk θ : ℝ) (C₁ Cs : ℕ → ℝ) (G' : ℕ → ℕ → Pc.Th × ℝ² → ℝ)
    (W' : ℕ → ℕ → Pc.Th × ℝ² → ℝ²) (Tj : ℝ≥0) (Cj T Cb Cv : ℝ) (C₂ : ℝ → ℝ),
    0 < d₀ ∧ 1 ≤ T ∧ 0 < Cb ∧ 0 < Cv ∧ (∀ t, 0 < C₂ t) ∧ ThinOK κ K θ ∧
    ∀ δ' : ℝ, 0 < δ' → ∃ (Cδ' : ℕ → ℝ) (Cδj Cδ₁ Cp : ℝ) (CH : ℝ → ℝ → ℝ),
    0 < Cδ₁ ∧ 0 < Cp ∧ (∀ K₀ r, 0 ≤ CH K₀ r) ∧ ∀ (δ Cδ a₀ K₀ r : ℝ) (F : ℝ² → ℝ) (V : ℝ² → ℝ²)
    (R : Region) (N : ℕ) (x : Key × ℕ → ℝ) (Y : Coord R.β R.A a₀) (G : ℝ² → ℝ) (Z : ℝ² → ℝ²)
    (g : Fc R.β R.A a₀ → ℝ²) (A : Fc R.β R.A a₀ → ℝ² →L[ℝ] ℝ²) (M : MeshOK κ K N x Y)
    (P : Dart N x Y → ℝ²) (m s : Dart N x Y → ℝ), Good δ Cδ a₀ F V R → ScalarOK B a₀ F R Y G g →
    VectorOK B a₀ F V R Y G Z → (∀ q, ∀ z ∈ tri (Y.S q), Z z = V (Y.S q 0) + A q (z - Y.S q 0)) →
    (∀ q d, ⟪A q d, d⟫ = ⟪g q, d⟫ ^ 2) → (∀ q q', Crease q q' → R.β (eA q.1) ≤ ‖g q - g q'‖) →
    1 / 2 ≤ r → r < 1 → Junctions M F V G g r (C * (δ + a₀)) P m s → T * (δ + a₀) ≤ 1 → T ≤ K₀ →
    T * (6 * K₀ * (1 - r ^ 2)) ≤ 1 → ∃ (X : Build M F V g A r P m s K₀ (2 * (c₅ κ K B C * (δ + a₀)))
    d₀ d₁ Yk Rk (2 * K / d₀) θ δ' ⌈K / d₀⌉₊ C₁ Cδ' Cs k G' W' Tj) (I : X.Iso δ' Cj Cδj) (D₀ :
    Dart N x Y → ℝ² → ℝ² →L[ℝ] ℝ) (F₂ : ℝ² → ℝ) (V₂ : ℝ² → ℝ²), let St : PairFam (Dart N x Y) :=
  ⟨sG K F V g r s, sV K F V g A r s⟩
        (∀ h h', h.vec = h'.vec → X.b h = X.b h') ∧ (∀ v w σ, Sym M F V g A P m s X.b v w σ →
        X.Inv v σ ∧ ∀ h, I.G (σ h) = I.G h ∧ I.V (σ h) = I.V h ∧ I.R (σ h) = I.R h) ∧ Units M F V g
        r m s Yk ∧ (∀ h, Build.JD Tj (X.Gf (X.rep h)) (X.dJ (X.rep h)) (D₀ (X.rep h))) ∧ Parts M X.Q
        X.t (ra M F V g r m s X.b) (rb M F V g r m s X.b) θ St X.cF X.tF I.jF (X.jD (I.dG D₀)) X.TT
        X.CC ∧ (∀ z ∈ Parts.dom N x Y, ∀ i, z ∈ Parts.set M X.Q X.t (ra M F V g r m s X.b) (rb M F V
        g r m s X.b) X.TT X.CC i → HasFDerivAt F₂ (Parts.fD St X.cF X.tF (X.jD (I.dG D₀)) i z) z) ∧
        (∀ z ∈ R.Ω, ∀ i, z ∈ Parts.set M X.Q X.t (ra M F V g r m s X.b) (rb M F V g r m s X.b) X.TT
        X.CC i → F₂ z = Parts.fG St X.cF X.tF I.jF i z ∧ V₂ z = Parts.fV St X.cF X.tF I.jF i z) ∧
        (∀ z ∉ R.Ω, F₂ z = F z ∧ V₂ z = V z) ∧ (∀ Mf : ℝ, 0 ≤ Mf → (∀ x ∈ R.Ω, ‖dvec F x‖ ≤ Mf) →
        (∀ z ∈ R.Ω, |F₂ z - F z| ≤ C₂ Cδ * (R.β z ^ 2 / R.A) ∧ DiffLp F V R (C₂ Cδ) Mf F₂ V₂ z) ∧
        ∀ B₀ : ℝ, (∀ q, R.β q ≤ B₀) → LipschitzWith (C₂ Cδ * B₀).toNNReal (fun z ↦ F₂ z - F z) ∧
        LipschitzWith (C₂ Cδ * B₀ * (Mf + B₀)).toNNReal fun z ↦ V₂ z - V z) ∧
        (∀ L : ℝ, (∀ z, (K + 3) * a₀ * (R.β z / R.A) ≤ L) → HessOK F₂ (CH K₀ r) L N x Y) ∧
        ∀ D : Set ℝ², (∀ i, Admissible δ' Cδ₁ F₂ V₂ (I.NS D i) ∧ (I.NS D i).Ω ⊆ Parts.dom N x Y ∧
        Bornology.IsBounded (I.NS D i).Ω) ∧ (∀ i i', i ≠ i' → Disjoint (I.NS D i).Ω (I.NS D i').Ω) ∧
        (∀ B₀ : ℝ, (∀ q, R.β q ≤ B₀) → ∀ i q, (I.NS D i).β q ≤ Cb * Unit.l K₀ (1 - r ^ 2) * B₀) ∧
        ∑' i, volume (I.NS D i).Ω ≤ ENNReal.ofReal (Cv * Unit.l K₀ (1 - r ^ 2) ^ 7) *
        (2048 * (nT N * (maxLen * volume D))) ∧ ∑' i, ENNReal.ofReal ((I.NS D i).A ^ 2) *
        volume (I.NS D i).Ω ≤ ENNReal.ofReal (Cp * Unit.l K₀ (1 - r ^ 2)) *
        (2 * (ENNReal.ofReal (1024 * (R.A ^ 2 / a₀ ^ 2)) * (nT N * (maxLen * volume D)))) := by
  obtain ⟨k, d₀, d₁, Yk, Rk, θ, C₁, Cs, G', W', Tj, Cj, T, Cb, Cv, h0, hCj, hT, hCb, hCv, hθ, H⟩ :=
    mesh_new hκ hK hB hC
  obtain ⟨N₀, hN₀⟩ : ∃ N₀, N₀ = ⌈K / d₀⌉₊ := ⟨_, rfl⟩
  obtain ⟨D₁, hD₁⟩ : ∃ D₁, D₁ = 16 * (2 * K / d₀ + 1) / gA κ K := ⟨_, rfl⟩
  -- the constant in the regions
  obtain ⟨c₁, hc₁⟩ : ∃ c₁,
      c₁ = 1 + ∑ n ∈ Finset.range (N₀ + 1), (|C₁ n| + |Cs n|) + |Build.cJ Tj Cj D₁| := ⟨_, rfl⟩
  have hsum : ∀ n ≤ N₀, |C₁ n| + |Cs n| ≤ ∑ n ∈ Finset.range (N₀ + 1), (|C₁ n| + |Cs n|) :=
    fun n hn ↦ Finset.single_le_sum (f := fun n ↦ |C₁ n| + |Cs n|) (fun n _ ↦ by positivity)
      (Finset.mem_range.2 (Nat.lt_succ_of_le hn))
  have hsum0 : 0 ≤ ∑ n ∈ Finset.range (N₀ + 1), (|C₁ n| + |Cs n|) :=
    Finset.sum_nonneg fun n _ ↦ by positivity
  have k1 : 1 ≤ c₁ := by rw [hc₁]; linarith [abs_nonneg (Build.cJ Tj Cj D₁)]
  have k2 : ∀ n ≤ N₀, C₁ n ≤ c₁ := fun n hn ↦ by
      rw [hc₁]
      linarith [hsum n hn, le_abs_self (C₁ n), abs_nonneg (Cs n), abs_nonneg (Build.cJ Tj Cj D₁)]
  have k3 : ∀ n ≤ N₀, Cs n ≤ c₁ := fun n hn ↦ by
      rw [hc₁]
      linarith [hsum n hn, le_abs_self (Cs n), abs_nonneg (C₁ n), abs_nonneg (Build.cJ Tj Cj D₁)]
  have k4 : Build.cJ Tj Cj D₁ ≤ c₁ := by rw [hc₁]; linarith [le_abs_self (Build.cJ Tj Cj D₁)]
  obtain ⟨q, hq⟩ :
      ∃ q : ℝ → ℝ, q = fun t ↦ 8 * (4 * cV κ K B + 2 * c₁ + 20 + 5 * |t|) ^ 2 := ⟨_, rfl⟩
  have q0 : ∀ t, 0 ≤ q t := fun t ↦ by rw [hq]; positivity
  have cT0 : 0 < cT K := zero_lt_one.trans_le (cT_ge hK)
  have cE0 : 0 < cE K B := (by positivity : 0 < 20000 * cT K).trans_le (cE_ge hK hB).1
  refine ⟨k, d₀, d₁, Yk, Rk, θ, C₁, Cs, G', W', Tj, Cj, T + 4 * cT K + cE K B + C, Cb,
    Cv, fun t ↦ 2 * q t + 4 * B, h0, by linarith, hCb, hCv, fun t ↦ by linarith [q0 t],
    hθ, fun δ' hδ' ↦ ?_⟩
  obtain ⟨Cδ', Cδj, Cδ₁, Cp, hCδ₁, hCp, H⟩ := H δ' hδ'
  -- the constant for the second derivatives
  obtain ⟨c₂, hc₂⟩ : ∃ c₂, c₂ = ∑ n ∈ Finset.range (N₀ + 1), |Cδ' n| := ⟨_, rfl⟩
  have k5 : ∀ n ≤ N₀, Cδ' n ≤ c₂ := fun n hn ↦ by
    rw [hc₂]
    exact (le_abs_self _).trans (Finset.single_le_sum (f := fun n ↦ |Cδ' n|)
        (fun n _ ↦ abs_nonneg _) (Finset.mem_range.2 (Nat.lt_succ_of_le hn)))
  have k6 : 0 ≤ c₂ := by rw [hc₂]; exact Finset.sum_nonneg fun n _ ↦ abs_nonneg _
  refine ⟨Cδ', Cδj, Cδ₁, Cp, fun K₀ r ↦ |Build.cH K₀ r Yk c₁ c₂ K d₀ Tj Cδj N₀|, hCδ₁,
    hCp, fun _ _ ↦ abs_nonneg _, ?_⟩
  intro δ Cδ a₀ K₀ r F V R N x Y G Z g A M P m s hG S Ve hZ hA hJ hr hr1 Ju h1 h2 h3
  have ha := hG.a_pos
  have hd : 0 < δ + a₀ := by linarith [hG.δ_nonneg]
  have part : ∀ t, 0 ≤ t → t ≤ T + 4 * cT K + cE K B + C → t * (δ + a₀) ≤ 1 :=
    fun t t0 t1 ↦ (mul_le_mul_of_nonneg_right t1 hd.le).trans h1
  have hK₀ : 1 ≤ K₀ := by linarith
  have hτ : 0 < 1 - r ^ 2 := by nlinarith
  have hu : 0 ≤ 6 * K₀ * (1 - r ^ 2) := by positivity
  have h3' : T * (6 * K₀ * (1 - r ^ 2)) ≤ 1 :=
    (mul_le_mul_of_nonneg_right (by linarith) hu).trans h3
  have hl1 : 6 * K₀ * (1 - r ^ 2) ≤ 1 := (le_mul_of_one_le_left hu hT).trans h3'
  obtain ⟨X, I, D₀, F₁, V₁, hbv, hIn, Un, hJD, Pa, hF, hD⟩ := H δ Cδ a₀ K₀ r F V R N x Y G Z g A M P
      m s hG S hZ hA hJ hr hr1 Ju (part T (by linarith) (by linarith)) (by linarith) h3'
  have hβ : ∀ q, 0 < R.β q ↔ q ∈ R.Ω := fun q ↦ ⟨fun h ↦ by
    by_contra hq
    exact h.ne' (hG.adm.β_zero q hq), hG.adm.β_pos q⟩
  obtain ⟨F₂, V₂, e1, e2, e3, e4⟩ := Build.extend hβ S hZ hθ rfl
      Pa fun z hz i hi ↦ ⟨((hF z hz).2.1 i hi).1, ((hF z hz).2.1 i hi).2.1⟩
  have ev : ∀ z ∈ Parts.dom N x Y, F₂ =ᶠ[𝓝 z] F₁ := fun z hz ↦ by
    filter_upwards [(Parts.isOpen_dom M).mem_nhds hz] with y hy
    exact (e1 y hy).1
  refine ⟨X, I, D₀, F₂, V₂, hbv, hIn, Un, hJD,
    Pa, fun z hz i hi ↦ ((hF z hz).2.1 i hi).2.2.congr_of_eventuallyEq (ev z hz), e4,
    e2, fun Mf hMf hM ↦ ?_, fun L hL ↦ ?_, fun D ↦ ?_⟩
  · have a4 : 4 * cT K * a₀ ≤ 1 := by
      have := part (4 * cT K) (by positivity) (by linarith)
      have : 4 * cT K * a₀ ≤ 4 * cT K * (δ + a₀) := by
        gcongr
        linarith [hG.δ_nonneg]
      linarith
    have a5 : 4 * K * a₀ ≤ 1 := by
      have : K ≤ cT K := by rw [cT]; linarith [one_le_starK]
      nlinarith
    have hs : ∀ h : Dart N x Y, |s h| ≤ 1 :=
      fun h ↦ (Ju.small h).2.2.trans (part C hC.le (by linarith))
    subst hN₀
    have lp : ∀ z ∈ R.Ω, DiffLp F V R (q Cδ) Mf F₂ V₂ z := fun z hz ↦ by
      rw [hq]
      exact Build.lp_of_regions hβ Pa e4 (fun i z hi ↦ I.region_lp hG S (by linarith) hr1.le hZ hA
        Ve (part _ cE0.le (by linarith)) hs hl1 hCj.le hD₁ k1 k2 k3 k4 a4 hM i hi) hz
    refine ⟨fun z hz ↦ ⟨(diff_le hG M S Ve a5 hM (by linarith) hr1.le (q0 Cδ) e3 lp hz).1, ?_⟩,
      fun B₀ hB₀ ↦ ?_⟩
    · have b0 := (hG.adm.β_pos z hz).le
      have q1 : q Cδ ≤ 2 * q Cδ + 4 * B := by linarith [q0 Cδ]
      exact ⟨(lp z hz).1.mono (by gcongr), (lp z hz).2.mono (by gcongr)⟩
    · have L := diff_lip hG M S Ve a5 hM (by linarith) hr1.le (q0 Cδ) e3 lp e2 hMf hB₀
      have p0 : 0 ≤ 2 * q Cδ + 4 * B := by linarith [q0 Cδ]
      have nn : 0 ≤ B₀ := by
        refine le_trans ?_ (hB₀ 0)
        by_cases hy : (0 : ℝ²) ∈ R.Ω
        · exact (hG.adm.β_pos _ hy).le
        · rw [hG.adm.β_zero _ hy]
      constructor
      · refine LipschitzWith.of_dist_le_mul fun z w ↦ ?_
        rw [Real.coe_toNNReal _ (by positivity), Real.dist_eq, dist_eq_norm]
        exact (L z w).1
      · refine LipschitzWith.of_dist_le_mul fun z w ↦ ?_
        rw [Real.coe_toNNReal _ (by positivity), dist_eq_norm, dist_eq_norm]
        exact (L z w).2
  · have a5 : 4 * K * a₀ ≤ 1 := by
      have h4 : K ≤ cT K := by rw [cT]; linarith [one_le_starK]
      have h5 := part (4 * cT K) (by positivity) (by linarith)
      have h6 : 4 * K * a₀ ≤ 4 * cT K * (δ + a₀) := by
        gcongr
        linarith [hG.δ_nonneg]
      linarith
    subst hN₀
    exact I.hess_ok hG hA Un hK₀ hτ hl1 a5 h0 (by linarith) k6 k2 k3 k5 hJD rfl Pa (fun z hz i hi ↦
      ((hF z hz).2.1 i hi).2.2.congr_of_eventuallyEq (ev z hz)) (abs_nonneg _) (le_abs_self _) hL
  · obtain ⟨b1, b2, b3⟩ := hD D
    exact ⟨fun i ↦ ⟨(b1 i).1.congr fun z hz ↦ e1 z ((b1 i).2.1 hz), (b1 i).2⟩, b2, b3⟩

end Dyadic.Dart

end Confinement
