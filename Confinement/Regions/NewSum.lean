/-
Copyright (c) 2026 Sergio Conti, Francesco Maggi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sergio Conti, Francesco Maggi
-/
import Confinement.Regions.NewSizes
import Confinement.Mesh.DartSums

/-!
# The estimate (3.3)

[CM], Section 3.2, proof of (3.3). The new sets are enumerated (`exists_enum`), and the sums of
`A² |Ω|` and of `|Ω|` are estimated by the area (`Build.Iso.sum_P`, `Build.Iso.sum_volume`). The
factors are `C l` and `C l⁷`, where `l⁶ = 6 K₀ (1 - r²)`. The sums are over the sets which belong to
a set `D` of squares of the mesh, for the application to a period cell.
-/

open Set Metric Filter Topology MeasureTheory
open scoped RealInnerProductSpace NNReal

namespace Confinement

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)

/-- **An enumeration** of countably many regions, with the empty one for the other indices. -/
theorem exists_enum {ι : Type*} [Countable ι] (S : ι → Region) : ∃ R' : ℕ → Region,
    (∀ n, R' n = Region.empty ∨ ∃ i, R' n = S i) ∧ (∀ i, ∃ n, R' n = S i) ∧ (∀ n n', n ≠ n' →
    (R' n = Region.empty ∨ R' n' = Region.empty) ∨ ∃ i i', i ≠ i' ∧ R' n = S i ∧ R' n' = S i') ∧
    ∀ f : Region → ENNReal, f Region.empty = 0 → ∑' n, f (R' n) = ∑' i, f (S i) := by
  classical
  obtain ⟨φ, hφ⟩ := exists_injective_nat ι
  let R' : ℕ → Region := fun n ↦ if h : ∃ i, φ i = n then S h.choose else Region.empty
  have h1 : ∀ i, R' (φ i) = S i := fun i ↦ by
    have h : ∃ j, φ j = φ i := ⟨i, rfl⟩
    change dite _ _ _ = _
    rw [dite_eq_left h, hφ h.choose_spec]
  have h2 : ∀ n, (¬ ∃ i, φ i = n) → R' n = Region.empty := fun n h ↦ dite_eq_right h
  refine ⟨R', fun n ↦ ?_, fun i ↦ ⟨φ i, h1 i⟩, fun n n' hn ↦ ?_, fun f hf ↦ ?_⟩
  · by_cases h : ∃ i, φ i = n
    · obtain ⟨i, rfl⟩ := h
      exact .inr ⟨i, h1 i⟩
    · exact .inl (h2 n h)
  · by_cases h : ∃ i, φ i = n
    · by_cases h' : ∃ i, φ i = n'
      · obtain ⟨i, rfl⟩ := h
        obtain ⟨i', rfl⟩ := h'
        exact .inr ⟨i, i', fun e ↦ hn (by rw [e]), h1 i, h1 i'⟩
      · exact .inl (.inr (h2 n' h'))
    · exact .inl (.inl (h2 n h))
  · have h3 := hφ.tsum_eq (f := fun n ↦ f (R' n)) fun n hn ↦ by
      by_contra h
      exact hn (by change f (R' n) = 0; rw [h2 n h, hf])
    rw [← h3]
    exact tsum_congr fun i ↦ by rw [h1]

namespace Dyadic.Dart

variable {a₀ κ K : ℝ} {R : Region} {N : ℕ} {x : Key × ℕ → ℝ} {Y : Coord R.β R.A a₀}

lemma countable_dart (M : MeshOK κ K N x Y) : Countable (Dart N x Y) := by
  have h1 : ∀ h : Dart N x Y, ∃ j, st (Y.S h.q) (qt N x h.q) j = h.s₁ := fun h ↦ h.tr.v.c₁.1
  have h2 : ∀ h : Dart N x Y, ∃ j, st (Y.S h.q) (qt N x h.q) j = h.s₂ := fun h ↦ h.tr.v.c₂.1
  choose j₁ hj₁ using h1
  choose j₂ hj₂ using h2
  refine Function.Injective.countable (β :=
    (Fc R.β R.A a₀) × SI N × SI N) (f := fun h ↦ (h.q, j₁ h, j₂ h)) fun h h' e ↦ ?_
  simp only [Prod.mk.injEq] at e
  obtain ⟨e1, e2, e3⟩ := e
  refine unique M ?_ ?_
  · rw [← hj₁, ← hj₁, e2, e1]
  · rw [← hj₂, ← hj₂, e3, e1]

namespace Build

variable {M : MeshOK κ K N x Y} {F : ℝ² → ℝ} {V : ℝ² → ℝ²} {g : Fc R.β R.A a₀ → ℝ²}
  {A : Fc R.β R.A a₀ → ℝ² →L[ℝ] ℝ²} {r : ℝ} {P : Dart N x Y → ℝ²}
  {m s : Dart N x Y → ℝ} {K₀ ζ d₀ d₁ Yk Rk Rc θ δ' : ℝ} {N₀ : ℕ} {C₁ Cδ' Cs : ℕ → ℝ}
  {k : Cst} {G' : ℕ → ℕ → Pc.Th × ℝ² → ℝ} {W' : ℕ → ℕ → Pc.Th × ℝ² → ℝ²} {Tj : ℝ≥0}
  {X : Build M F V g A r P m s K₀ ζ d₀ d₁ Yk Rk Rc θ δ' N₀ C₁ Cδ' Cs k G' W' Tj} {δj Cj Cδj : ℝ}
  (I : X.Iso δj Cj Cδj)

variable (X) in
/-- **The indices of the new sets**: the genuine edges with their orientation, and the junctions
with their representatives. -/
abbrev NI (D : Set ℝ²) : Type := {h : Dart N x Y // (X.b h = true ∧ (h.op M).q ≠ h.q) ∧
    hsq h.q.1.1.1.1 ⊆ D} ⊕ {h : Dart N x Y // X.rep h = h ∧ hsq h.q.1.1.1.1 ⊆ D}

/-- **The new sets.** -/
noncomputable def Iso.NS (D : Set ℝ²) : X.NI D → Region :=
  Sum.elim (fun h ↦ X.NT h.1) fun h ↦ I.NJ h.1

/-- The sum over the new sets. -/
lemma Iso.tsum_le (D : Set ℝ²) (f : Region → ENNReal) (c : ENNReal) (h1 : ∀ h : Dart N x Y,
    X.b h = true → (h.op M).q ≠ h.q → f (X.NT h) ≤ c * ENNReal.ofReal (R.β h.s₁ ^ 2))
    (h2 : ∀ h : Dart N x Y, X.rep h = h → f (I.NJ h) ≤ c * ENNReal.ofReal (R.β h.s₁ ^ 2)) :
    ∑' i, f (I.NS D i) ≤
    c * (2 * (ENNReal.ofReal (1024 * (R.A ^ 2 / a₀ ^ 2)) * (nT N * (maxLen * volume D)))) := by
  classical
  have key : ∀ (p : Dart N x Y → Prop) (φ : Dart N x Y → ENNReal),
      (∀ h, p h → φ h ≤ c * ENNReal.ofReal (R.β h.s₁ ^ 2)) →
      ∑' h : {h : Dart N x Y // p h ∧ hsq h.q.1.1.1.1 ⊆ D}, φ h.1 ≤ c *
      (ENNReal.ofReal (1024 * (R.A ^ 2 / a₀ ^ 2)) * (nT N * (maxLen * volume D))) := fun p φ hφ ↦ by
    refine le_trans ?_
      (tsum_dart_le M D (fun h ↦ c * ENNReal.ofReal (R.β h.s₁ ^ 2)) c fun h ↦ le_rfl)
    refine (tsum_le_tsum (g := fun h : {h : Dart N x Y // p h ∧ hsq h.q.1.1.1.1 ⊆ D} ↦
        c * ENNReal.ofReal (R.β h.1.s₁ ^ 2)) fun h ↦ hφ h.1 h.2.1).trans ?_
    exact tsum_comp_le_tsum_of_injective (f := fun h : {h : Dart N x Y //
        p h ∧ hsq h.q.1.1.1.1 ⊆ D} ↦ (⟨h.1, h.2.2⟩ : {h : Dart N x Y // hsq h.q.1.1.1.1 ⊆ D}))
        (fun h h' e ↦ Subtype.ext (Subtype.mk.inj e)) (fun h ↦ c * ENNReal.ofReal (R.β h.1.s₁ ^ 2))
  have e : ∑' i, f (I.NS D i) =
      ∑' h : {h : Dart N x Y // (X.b h = true ∧ (h.op M).q ≠ h.q) ∧ hsq h.q.1.1.1.1 ⊆ D},
      f (X.NT h.1) + ∑' h : {h : Dart N x Y // X.rep h = h ∧ hsq h.q.1.1.1.1 ⊆ D}, f (I.NJ h.1) :=
    Summable.tsum_sum (f := fun i ↦ f (I.NS D i)) CompleteLattice.summable CompleteLattice.summable
  rw [e]
  calc _ ≤ _ := add_le_add (key _ _ fun h hp ↦ h1 h hp.1 hp.2) (key _ _ fun h hp ↦ h2 h hp)
    _ = _ := by ring

/-- **The estimates in (3.3)** for the sizes of the new sets. -/
theorem Iso.sums {δ Cδ B : ℝ} {G : ℝ² → ℝ} (hG : Good δ Cδ a₀ F V R) (S : ScalarOK B a₀ F R Y G g)
    (Un : Units M F V g r m s Yk) (hK₀ : 1 ≤ K₀) (hr : 0 < 1 - r ^ 2)
    (hl1 : 6 * K₀ * (1 - r ^ 2) ≤ 1) (hCj : 0 ≤ Cj) {c c' D₁ : ℝ} (hc : ∀ n ≤ N₀, C₁ n ≤ c)
    (hc0 : 0 ≤ c) (hc' : ∀ n ≤ N₀, Cδ' n ≤ c') (hD₁ : D₁ = 16 * (Rc + 1) / gA κ K) (D : Set ℝ²) :
    (∀ B₀ : ℝ, (∀ q, R.β q ≤ B₀) → ∀ i q,
    (I.NS D i).β q ≤ (2 * c + Cj * D₁) * Unit.l K₀ (1 - r ^ 2) * B₀) ∧ ∑' i, volume (I.NS D i).Ω ≤
    ENNReal.ofReal ((2 ^ 7 * K ^ 2 * c + 4 * d₀ ^ 2 * D₁ ^ 2) * Unit.l K₀ (1 - r ^ 2) ^ 7) * (2048 *
    (nT N * (maxLen * volume D))) ∧ ∑' i, ENNReal.ofReal ((I.NS D i).A ^ 2) * volume (I.NS D i).Ω ≤
    ENNReal.ofReal ((2 * c * c' ^ 2 + 4 * (Cδj * Tj) ^ 2 * D₁ ^ 2) * Unit.l K₀ (1 - r ^ 2)) *
    (2 * (ENNReal.ofReal (1024 * (R.A ^ 2 / a₀ ^ 2)) * (nT N * (maxLen * volume D)))) := by
  have hK := M.one_le
  have hA := M.hA
  have ha := M.ha
  have hl := Unit.l_pos (by linarith : 0 < K₀) hr
  have eT :=
    fun {h : Dart N x Y} (hne : (h.op M).q ≠ h.q) ↦ X.teeth_size hG S Un hK₀ hr hc hc0 hc' hne
  have eJ := I.jun_size hCj hl1 hD₁
  have eb : ∀ {h : Dart N x Y}, X.b h = true → ed M X.b h = h := fun hb ↦ by rw [ed, hb]; rfl
  refine ⟨fun B₀ hB i q ↦ ?_, ?_, ?_⟩
  · have b0 : ∀ h : Dart N x Y, 0 ≤ R.β h.s₁ ∧ R.β h.s₁ ≤ B₀ := fun h ↦ ⟨(Un.β_pos h).le, hB _⟩
    rcases i with ⟨h, ⟨hb, hne⟩, -⟩ | ⟨h, hrep, -⟩
    · refine ((eT hne).1 q).trans ?_
      have h0 := b0 (ed M X.b h)
      have D0 : 0 ≤ D₁ := by rw [hD₁]; exact infDist_nonneg.trans (X.dJ_dist h 0)
      calc _ ≤ 2 * c * Unit.l K₀ (1 - r ^ 2) * B₀ := by gcongr; exact h0.2
        _ ≤ _ := by
          have := h0.1.trans h0.2
          gcongr
          linarith [mul_nonneg hCj D0]
    · refine ((eJ h).1 q).trans ?_
      have h0 := b0 (X.rep h)
      have D0 : 0 ≤ D₁ := by rw [hD₁]; exact infDist_nonneg.trans (X.dJ_dist h 0)
      calc _ ≤ Cj * D₁ * Unit.l K₀ (1 - r ^ 2) * B₀ := by gcongr; exact h0.2
        _ ≤ _ := by
          have := h0.1.trans h0.2
          gcongr
          linarith
  · have elu : ∀ h : Dart N x Y, h.lu ^ 2 = a₀ ^ 2 / R.A ^ 2 * R.β h.s₁ ^ 2 :=
      fun h ↦ by rw [lu]; ring
    have key : ∀ (c₁ : ℝ) (h : Dart N x Y), 0 ≤ c₁ → c₁ ≤ 2 ^ 7 * K ^ 2 * c + 4 * d₀ ^ 2 * D₁ ^ 2 →
        ENNReal.ofReal (c₁ * Unit.l K₀ (1 - r ^ 2) ^ 7 * h.lu ^ 2) ≤
        ENNReal.ofReal ((2 ^ 7 * K ^ 2 * c + 4 * d₀ ^ 2 * D₁ ^ 2) * Unit.l K₀ (1 - r ^ 2) ^ 7 *
        (a₀ ^ 2 / R.A ^ 2)) * ENNReal.ofReal (R.β h.s₁ ^ 2) := fun c₁ h c0 hc₁ ↦ by
      rw [← ENNReal.ofReal_mul (by positivity), elu, ← mul_assoc]
      refine ENNReal.ofReal_le_ofReal ?_
      gcongr
    refine (I.tsum_le D (fun R' ↦ volume R'.Ω)
      (ENNReal.ofReal ((2 ^ 7 * K ^ 2 * c + 4 * d₀ ^ 2 * D₁ ^ 2) * Unit.l K₀ (1 - r ^ 2) ^ 7 *
      (a₀ ^ 2 / R.A ^ 2))) (fun h hb hne ↦ ?_) fun h hrep ↦ ?_).trans ?_
    · have := (eT hne).2.1
      rw [eb hb] at this
      exact this.trans (key _ h (by positivity) (le_add_of_nonneg_right (by positivity)))
    · have := (eJ h).2.1
      rw [hrep] at this
      exact this.trans (key _ h (by positivity) (le_add_of_nonneg_left (by positivity)))
    · refine le_of_eq ?_
      have e1 : ENNReal.ofReal (a₀ ^ 2 / R.A ^ 2) *
          ENNReal.ofReal (1024 * (R.A ^ 2 / a₀ ^ 2)) = 1024 := by
        rw [← ENNReal.ofReal_mul (by positivity),
          show a₀ ^ 2 / R.A ^ 2 * (1024 * (R.A ^ 2 / a₀ ^ 2)) = 1024 by field_simp]
        norm_num
      rw [ENNReal.ofReal_mul (by positivity)]
      calc
        _ = ENNReal.ofReal ((2 ^ 7 * K ^ 2 * c + 4 * d₀ ^ 2 * D₁ ^ 2) * Unit.l K₀ (1 - r ^ 2) ^ 7) *
            (2 * (ENNReal.ofReal (a₀ ^ 2 / R.A ^ 2) * ENNReal.ofReal (1024 * (R.A ^ 2 / a₀ ^ 2))) *
            (nT N * (maxLen * volume D))) := by ring
        _ = _ := by rw [e1]; norm_num
  · have key : ∀ (c₁ : ℝ) (h : Dart N x Y), 0 ≤ c₁ → c₁ ≤ 2 * c * c' ^ 2 +
        4 * (Cδj * Tj) ^ 2 * D₁ ^ 2 → ENNReal.ofReal (c₁ * Unit.l K₀ (1 - r ^ 2) * R.β h.s₁ ^ 2) ≤
        ENNReal.ofReal ((2 * c * c' ^ 2 + 4 * (Cδj * Tj) ^ 2 * D₁ ^ 2) * Unit.l K₀ (1 - r ^ 2)) *
        ENNReal.ofReal (R.β h.s₁ ^ 2) := fun c₁ h c0 hc₁ ↦ by
      rw [← ENNReal.ofReal_mul (by positivity)]
      refine ENNReal.ofReal_le_ofReal ?_
      gcongr
    refine I.tsum_le D (fun R' ↦ ENNReal.ofReal (R'.A ^ 2) * volume R'.Ω) _
      (fun h hb hne ↦ ?_) fun h hrep ↦ ?_
    · have := (eT hne).2.2
      rw [eb hb] at this
      exact this.trans (key _ h (by positivity) (le_add_of_nonneg_right (by positivity)))
    · have := (eJ h).2.2
      rw [hrep] at this
      exact this.trans (key _ h (by positivity) (le_add_of_nonneg_left (by positivity)))

/-- **The new sets** are bounded subsets of the domain without the sites, and they are pairwise
disjoint. -/
theorem Iso.sets {St Jf : PairFam (Dart N x Y)} {D₀ : Dart N x Y → ℝ² → ℝ² →L[ℝ] ℝ} (Pa :
    Parts M X.Q X.t (ra M F V g r m s X.b) (rb M F V g r m s X.b) θ St X.cF X.tF Jf D₀ X.TT X.CC)
    (hθ : ThinOK κ K θ) (D : Set ℝ²) : (∀ i, (I.NS D i).Ω ⊆ Parts.dom N x Y ∧
    Bornology.IsBounded (I.NS D i).Ω) ∧ ∀ i i', i ≠ i' → Disjoint (I.NS D i).Ω (I.NS D i').Ω := by
  have ct : ∀ q, Bornology.IsBounded (tri (Y.S q)) :=
    fun q ↦ ((finite_range _).isCompact_convexHull ℝ).isBounded
  refine ⟨fun i ↦ ?_, fun i i' hii ↦ Set.disjoint_left.2 fun z hz hz' ↦ hii ?_⟩
  · rcases i with ⟨h, ⟨hb, hne⟩, -⟩ | ⟨h, hrep, -⟩
    · exact ⟨fun z hz ↦ (X.teeth_dom Pa hθ hne hz).1,
        ((ct h.q).union (ct (h.op M).q)).subset fun z hz ↦ (X.teeth_dom Pa hθ hne hz).2.2.2⟩
    · exact ⟨fun z hz ↦ (X.jun_dom I h hz).1, (ct h.q).subset
        fun z hz ↦ interior_subset (X.lines.junction_interior X.small h (X.jun_dom I h hz).2)⟩
  · rcases i with ⟨h, ⟨hb, hne⟩, hD⟩ | ⟨h, hrep, hD⟩ <;>
      rcases i' with ⟨h', ⟨hb', hne'⟩, hD'⟩ | ⟨h', hrep', hD'⟩
    · rcases X.teeth_teeth Pa hθ hne hne' hz hz' with e | e
      · subst e; rfl
      · rw [e, X.b_op, hb] at hb'
        exact absurd hb' (by simp)
    · exact (X.teeth_jun Pa hθ I hne hz hz').elim
    · exact (X.teeth_jun Pa hθ I hne' hz' hz).elim
    · have e := X.jun_jun I hz hz'
      rw [hrep, hrep'] at e
      subst e; rfl

end Build

/-- A larger constant for the derivative of the defect. -/
lemma _root_.Confinement.Admissible.mono_C {δ Cδ Cδ' : ℝ} {F : ℝ² → ℝ} {V : ℝ² → ℝ²} {R : Region}
    (H : Admissible δ Cδ F V R) (h : Cδ ≤ Cδ') : Admissible δ Cδ' F V R := { H with
    fderiv_defect_le := fun q hq i j ↦ (H.fderiv_defect_le q hq i j).trans (by
      have h1 := (H.β_pos q hq).le
      have h2 := H.A_pos.le
      gcongr) }

/-- **[CM], Proposition 3.1, (3.3), for the mesh.** The pair `(F₁, V₁)` is well defined in the
domain without the sites, and it is admissible in the new sets, which are bounded and pairwise
disjoint. With the slope `l` of the teeth, `l⁶ = 6 K₀ (1 - r²)`, the new functions `β` are at most
`Cb l` times the bound for the old one, the area of the new sets is at most `Cv l⁷` times the area
of the old one, and the sum of `A² |Ω|` is at most `Cp l` times the old one. The constants `Cv` and
`Cb` do not depend on `δ'`. -/
theorem mesh_new {κ K B C : ℝ} (hκ : 0 < κ) (hK : 1 ≤ K) (hB : 1 ≤ B) (hC : 0 < C) :
    ∃ (k : Cst) (d₀ d₁ Yk Rk θ : ℝ) (C₁ Cs : ℕ → ℝ) (G' : ℕ → ℕ → Pc.Th × ℝ² → ℝ)
    (W' : ℕ → ℕ → Pc.Th × ℝ² → ℝ²) (Tj : ℝ≥0) (Cj T Cb Cv : ℝ),
    0 < d₀ ∧ 0 < Cj ∧ 1 ≤ T ∧ 0 < Cb ∧ 0 < Cv ∧ ThinOK κ K θ ∧ ∀ δ' : ℝ,
    0 < δ' → ∃ (Cδ' : ℕ → ℝ) (Cδj Cδ₁ Cp : ℝ), 0 < Cδ₁ ∧ 0 < Cp ∧ ∀ (δ Cδ a₀ K₀ r : ℝ) (F : ℝ² → ℝ)
    (V : ℝ² → ℝ²) (R : Region) (N : ℕ) (x : Key × ℕ → ℝ) (Y : Coord R.β R.A a₀) (G : ℝ² → ℝ)
    (Z : ℝ² → ℝ²) (g : Fc R.β R.A a₀ → ℝ²) (A : Fc R.β R.A a₀ → ℝ² →L[ℝ] ℝ²)
    (M : MeshOK κ K N x Y) (P : Dart N x Y → ℝ²) (m s : Dart N x Y → ℝ), Good δ Cδ a₀ F V R →
    ScalarOK B a₀ F R Y G g → (∀ q, ∀ z ∈ tri (Y.S q), Z z = V (Y.S q 0) + A q (z - Y.S q 0)) →
    (∀ q d, ⟪A q d, d⟫ = ⟪g q, d⟫ ^ 2) → (∀ q q', Crease q q' → R.β (eA q.1) ≤ ‖g q - g q'‖) →
    1 / 2 ≤ r → r < 1 → Junctions M F V G g r (C * (δ + a₀)) P m s → T * (δ + a₀) ≤ 1 → T ≤ K₀ →
    T * (6 * K₀ * (1 - r ^ 2)) ≤ 1 → ∃ (X : Build M F V g A r P m s K₀ (2 * (c₅ κ K B C * (δ + a₀)))
    d₀ d₁ Yk Rk (2 * K / d₀) θ δ' ⌈K / d₀⌉₊ C₁ Cδ' Cs k G' W' Tj) (I : X.Iso δ' Cj Cδj) (D₀ :
    Dart N x Y → ℝ² → ℝ² →L[ℝ] ℝ) (F₁ : ℝ² → ℝ) (V₁ : ℝ² → ℝ²), let St : PairFam (Dart N x Y) :=
  ⟨sG K F V g r s, sV K F V g A r s⟩
        (∀ h h', h.vec = h'.vec → X.b h = X.b h') ∧ (∀ v w σ, Sym M F V g A P m s X.b v w σ →
        X.Inv v σ ∧ ∀ h, I.G (σ h) = I.G h ∧ I.V (σ h) = I.V h ∧ I.R (σ h) = I.R h) ∧
        Units M F V g r m s Yk ∧ (∀ h, Build.JD Tj (X.Gf (X.rep h)) (X.dJ (X.rep h))
        (D₀ (X.rep h))) ∧ Parts M X.Q X.t (ra M F V g r m s X.b) (rb M F V g r m s X.b)
        θ St X.cF X.tF I.jF (X.jD (I.dG D₀)) X.TT X.CC ∧ (∀ z ∈ Parts.dom N x Y,
        (∃ i, z ∈ Parts.set M X.Q X.t (ra M F V g r m s X.b) (rb M F V g r m s X.b) X.TT X.CC i) ∧
        (∀ i, z ∈ Parts.set M X.Q X.t (ra M F V g r m s X.b) (rb M F V g r m s X.b) X.TT X.CC i →
        F₁ z = Parts.fG St X.cF X.tF I.jF i z ∧ V₁ z = Parts.fV St X.cF X.tF I.jF i z ∧
        HasFDerivAt F₁ (Parts.fD St X.cF X.tF (X.jD (I.dG D₀)) i z) z) ∧ ContinuousAt V₁ z) ∧
        ∀ D : Set ℝ², (∀ i, Admissible δ' Cδ₁ F₁ V₁ (I.NS D i) ∧ (I.NS D i).Ω ⊆ Parts.dom N x Y ∧
        Bornology.IsBounded (I.NS D i).Ω) ∧ (∀ i i', i ≠ i' → Disjoint (I.NS D i).Ω (I.NS D i').Ω) ∧
        (∀ B₀ : ℝ, (∀ q, R.β q ≤ B₀) → ∀ i q, (I.NS D i).β q ≤ Cb * Unit.l K₀ (1 - r ^ 2) * B₀) ∧
        ∑' i, volume (I.NS D i).Ω ≤ ENNReal.ofReal (Cv * Unit.l K₀ (1 - r ^ 2) ^ 7) *
        (2048 * (nT N * (maxLen * volume D))) ∧ ∑' i, ENNReal.ofReal ((I.NS D i).A ^ 2) *
        volume (I.NS D i).Ω ≤ ENNReal.ofReal (Cp * Unit.l K₀ (1 - r ^ 2)) *
        (2 * (ENNReal.ofReal (1024 * (R.A ^ 2 / a₀ ^ 2)) * (nT N * (maxLen * volume D)))) := by
  obtain ⟨θ, t0, hθ⟩ := exists_thin hκ hK
  obtain ⟨k, d₀, d₁, Yk, h0, -, -, -, C₁, Cs, Rk, ρ, r', G', W', Tj, hC₁, -, -, hTj, H⟩ :=
    exists_build hκ hK hB hC
  obtain ⟨T, hT, H⟩ := H θ t0
  obtain ⟨Cj, hCj, HI⟩ := Build.exists_iso Tj hTj
  obtain ⟨N₀, hN₀⟩ : ∃ N₀, N₀ = ⌈K / d₀⌉₊ := ⟨_, rfl⟩
  obtain ⟨D₁, hD₁⟩ : ∃ D₁, D₁ = 16 * (2 * K / d₀ + 1) / gA κ K := ⟨_, rfl⟩
  obtain ⟨c₁, hc₁⟩ : ∃ c₁, c₁ = ∑ n ∈ Finset.range (N₀ + 1), C₁ n := ⟨_, rfl⟩
  have c1 : ∀ n ≤ N₀, C₁ n ≤ c₁ := fun n hn ↦ by
      rw [hc₁]
      exact Finset.single_le_sum (f := C₁) (fun n _ ↦ (hC₁ n).le)
          (Finset.mem_range.2 (Nat.lt_succ_of_le hn))
  have c0 : 0 < c₁ := (hC₁ 0).trans_le (c1 0 (Nat.zero_le _))
  have gA0 : 0 < gA κ K := by unfold gA; positivity
  have D0 : 0 < D₁ := by rw [hD₁]; positivity
  refine ⟨k, d₀, d₁, Yk, Rk, θ, C₁, Cs, G', W', Tj, Cj, T, 2 * c₁ + Cj * D₁,
    2 ^ 7 * K ^ 2 * c₁ + 4 * d₀ ^ 2 * D₁ ^ 2, h0, zero_lt_one.trans_le hCj,
    hT, by positivity, by positivity, hθ, fun δ' hδ' ↦ ?_⟩
  obtain ⟨Cδ', p0, H⟩ := H δ' hδ'
  obtain ⟨Cδj, hCδj, HI⟩ := HI δ' hδ'
  obtain ⟨c₂, hc₂⟩ : ∃ c₂, c₂ = ∑ n ∈ Finset.range (N₀ + 1), Cδ' n := ⟨_, rfl⟩
  have c2 : ∀ n ≤ N₀, Cδ' n ≤ c₂ := fun n hn ↦ by
      rw [hc₂]
      exact Finset.single_le_sum (f := Cδ') (fun n _ ↦ (p0 n).le)
          (Finset.mem_range.2 (Nat.lt_succ_of_le hn))
  have c3 : 0 < c₂ := (p0 0).trans_le (c2 0 (Nat.zero_le _))
  have hTj0 : (0 : ℝ) < Tj := by
    have : (1 : ℝ) ≤ Tj := by exact_mod_cast hTj
    linarith
  refine ⟨Cδ', Cδj, 4 * (c₂ + Cδj),
    2 * c₁ * c₂ ^ 2 + 4 * (Cδj * Tj) ^ 2 * D₁ ^ 2, by positivity, by positivity, ?_⟩
  intro δ Cδ a₀ K₀ r F V R N x Y G Z g A M P m s hG S hZ hA hJ hr hr1 Ju h1 h2 h3
  obtain ⟨Un, H⟩ := H δ Cδ a₀ K₀ r F V R N x Y G Z g A M P m s hG S hZ hA hJ hr hr1 Ju h1 h2 h3
  obtain ⟨b, hb, hbv⟩ := exists_orientation M
  obtain ⟨X, hXb, hXi⟩ := H b hb
  obtain ⟨I, hI⟩ := HI X
  obtain ⟨D₀, hJD, Pa, F₁, V₁, hF⟩ := I.glue S hZ hA Un Ju hTj hθ
  have hK₀ : 1 ≤ K₀ := hT.trans h2
  have hτ : 0 < 1 - r ^ 2 := by nlinarith
  have hl1 : 6 * K₀ * (1 - r ^ 2) ≤ 1 := by
    have : 0 ≤ 6 * K₀ * (1 - r ^ 2) := by positivity
    exact (le_mul_of_one_le_left this hT).trans h3
  refine ⟨X, I, D₀, F₁, V₁, fun h h' e ↦ by rw [hXb]; exact hbv h h' e, fun v w σ Sy ↦ ?_, Un, hJD,
    Pa, hF, fun D ↦ ?_⟩
  · have hi : X.Inv v σ := hXi v w σ (hXb ▸ Sy)
    refine ⟨hi, fun h ↦ hI _ _ ?_ (hi.Gf h) (hi.Vf h)⟩
    have k1 : ∀ i, X.n (tr3 (σ h) i) = X.n (tr3 h i) := fun i ↦ by rw [Sy.tr3, hi.n]
    have k2 : ∀ i, X.b (tr3 (σ h) i) = X.b (tr3 h i) := fun i ↦ by rw [Sy.tr3, Sy.b]
    simp only [Build.dJ, k1, k2, hi.z]
  subst hN₀
  obtain ⟨s1, s2, s3⟩ := I.sums hG S Un hK₀ hτ hl1 (by linarith) c1 c0.le c2 hD₁ D
  obtain ⟨t1, t2⟩ := I.sets Pa hθ D
  refine ⟨fun i ↦ ⟨?_, t1 i⟩, t2, s1, s2, s3⟩
  have hF' := fun (z : ℝ²) (hz : z ∈ Parts.dom N x Y) i hi ↦
      And.intro ((hF z hz).2.1 i hi).1 ((hF z hz).2.1 i hi).2.1
  rcases i with ⟨h, ⟨hb, hne⟩, -⟩ | ⟨h, hrep, -⟩
  · refine (X.teeth_adm Pa hθ Un.β_pos (fun n ↦ (p0 n).le) hF' hne).mono_C ?_
    have := c2 _ (X.teeth h).1
    linarith
  · exact (X.jun_adm I (by linarith) hF' h).mono_C (by linarith)

end Dyadic.Dart

end Confinement
