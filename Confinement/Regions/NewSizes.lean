/-
Copyright (c) 2026 Sergio Conti, Francesco Maggi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sergio Conti, Francesco Maggi
-/
import Confinement.Regions.NewSets

/-!
# The size of the new sets

[CM], Section 3.2, proof of (3.3). Let `l` be the slope of the teeth, `l⁶ = 6 K₀ (1 - r²)`. On the
new sets the size `β` of the slope is at most `C l D`, the area is at most `C l⁷` times the area of
the triangles, and `A²` times the area is at most `C l D²` (`Build.teeth_size`,
`Build.Iso.jun_size`).
-/

open Set Metric Filter Topology MeasureTheory
open scoped RealInnerProductSpace NNReal

namespace Confinement

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)

/-- The slope of the teeth is comparable to the one with `1 - r²`. -/
lemma Unit.l_le_two {K u τ : ℝ} (hK : 0 < K) (hu : 0 < u) (hτ : 0 < τ)
    (h : u ≤ 5 / 4 * τ) : Unit.l K u ≤ 2 * Unit.l K τ := by
  have h1 := Unit.l_pos hK hτ
  refine le_of_pow_le_pow_left₀ (n := 6) (by norm_num) (by positivity) ?_
  rw [Unit.l_six hK hu, mul_pow, Unit.l_six hK hτ]
  have : K * u ≤ K * (5 / 4 * τ) := by gcongr
  nlinarith [mul_pos hK hτ]

/-- A bounded set has bounded area. -/
lemma volume_le_diam {S : Set ℝ²} {D : ℝ} (hD : 0 ≤ D)
    (h : ∀ z ∈ S, ∀ w ∈ S, ‖z - w‖ ≤ D) : volume S ≤ ENNReal.ofReal (4 * D ^ 2) := by
  rcases S.eq_empty_or_nonempty with rfl | ⟨w, hw⟩
  · simp
  have h1 : S ⊆ (fun z ↦ z + -w) ⁻¹' {q : ℝ² | |q 0| ≤ D ∧ |q 1| ≤ D} := fun z hz ↦ by
    have h2 := h z hz w hw
    rw [sub_eq_add_neg] at h2
    exact ⟨(PiLp.norm_apply_le (z + -w) 0).trans h2, (PiLp.norm_apply_le (z + -w) 1).trans h2⟩
  refine (measure_mono h1).trans ?_
  rw [measure_preimage_add_right]
  have h3 := volume_box_le (b := D) hD
  rwa [show 4 * D * D = 4 * D ^ 2 by ring] at h3

/-- The sizes after a change of frame. -/
lemma ph_size {Rg : Region} {t C : ℝ²} (ht : ‖t‖ = 1) {ℓ D v a : ℝ} (hℓ : 0 < ℓ)
    (hA : 0 ≤ Rg.A) (ha : Rg.A ≤ a) (hv0 : 0 ≤ v) (hv : volume Rg.Ω ≤ ENNReal.ofReal v) :
    volume (Rg.ph t C ℓ D).Ω ≤ ENNReal.ofReal (ℓ ^ 2 * v) ∧ ENNReal.ofReal ((Rg.ph t C ℓ D).A ^ 2) *
    volume (Rg.ph t C ℓ D).Ω ≤ ENNReal.ofReal (D ^ 2 * (a ^ 2 * v)) := by
  have h1 : volume (Rg.ph t C ℓ D).Ω ≤ ENNReal.ofReal (ℓ ^ 2 * v) := by
    change volume (phx t C ℓ ⁻¹' Rg.Ω) ≤ _
    rw [volume_ph ht hℓ, ENNReal.ofReal_mul (by positivity)]
    gcongr
  refine ⟨h1, ?_⟩
  calc _ ≤ ENNReal.ofReal ((D / ℓ * Rg.A) ^ 2) * ENNReal.ofReal (ℓ ^ 2 * v) := mul_le_mul_right h1 _
    _ = ENNReal.ofReal (D ^ 2 * (Rg.A ^ 2 * v)) := by
        rw [← ENNReal.ofReal_mul (by positivity)]
        congr 1
        field_simp
    _ ≤ _ := ENNReal.ofReal_le_ofReal (by gcongr)

namespace Dyadic.Dart.Build

variable {a₀ κ K : ℝ} {R : Region} {N : ℕ} {x : Key × ℕ → ℝ} {Y : Coord R.β R.A a₀}
variable {M : MeshOK κ K N x Y} {F : ℝ² → ℝ} {V : ℝ² → ℝ²} {g : Fc R.β R.A a₀ → ℝ²}
  {A : Fc R.β R.A a₀ → ℝ² →L[ℝ] ℝ²} {r : ℝ} {P : Dart N x Y → ℝ²}
  {m s : Dart N x Y → ℝ} {K₀ ζ d₀ d₁ Yk Rk Rc θ δ' : ℝ} {N₀ : ℕ} {C₁ Cδ' Cs : ℕ → ℝ}
  {k : Cst} {G' : ℕ → ℕ → Pc.Th × ℝ² → ℝ} {W' : ℕ → ℕ → Pc.Th × ℝ² → ℝ²} {Tj : ℝ≥0}
  (X : Build M F V g A r P m s K₀ ζ d₀ d₁ Yk Rk Rc θ δ' N₀ C₁ Cδ' Cs k G' W' Tj)

/-- **The size of the teeth.** -/
theorem teeth_size {δ Cδ B : ℝ} {G : ℝ² → ℝ} (hG : Good δ Cδ a₀ F V R)
    (S : ScalarOK B a₀ F R Y G g) (Un : Units M F V g r m s Yk) (hK₀ : 1 ≤ K₀)
    (hr : 0 < 1 - r ^ 2) {c c' : ℝ} (hc : ∀ n ≤ N₀, C₁ n ≤ c) (hc0 : 0 ≤ c)
    (hc' : ∀ n ≤ N₀, Cδ' n ≤ c') {h : Dart N x Y} (hne : (h.op M).q ≠ h.q) :
    (∀ q, (X.NT h).β q ≤ 2 * c * Unit.l K₀ (1 - r ^ 2) * R.β (ed M X.b h).s₁) ∧ volume (X.NT h).Ω ≤
    ENNReal.ofReal (2 ^ 7 * K ^ 2 * c * Unit.l K₀ (1 - r ^ 2) ^ 7 * (ed M X.b h).lu ^ 2) ∧
    ENNReal.ofReal ((X.NT h).A ^ 2) * volume (X.NT h).Ω ≤
    ENNReal.ofReal (2 * c * c' ^ 2 * Unit.l K₀ (1 - r ^ 2) * R.β (ed M X.b h).s₁ ^ 2) := by
  obtain ⟨G₀, V₀, H⟩ := X.ret h hne
  have hT := X.par h hne
  have hn := (X.teeth h).1
  obtain ⟨E, hE⟩ : ∃ E, E = ed M X.b h := ⟨_, rfl⟩
  have eNT : X.NT h = (X.Rt E).ph E.dir (E.cut m) ‖E.vec‖ (R.β E.s₁) := by rw [hE]; rfl
  rw [← hE] at H hT ⊢
  obtain ⟨u, hu⟩ : ∃ u, u = (nums M F V g r m s E).b 0 := ⟨_, rfl⟩
  have hK0 : 0 < K₀ := by linarith
  have u0 : 0 < u := by rw [hu]; exact Un.u_pos E
  have hl := Unit.l_pos hK0 u0
  have hl2 := Unit.l_pos hK0 hr
  have l2 : Unit.l K₀ u ≤ 2 * Unit.l K₀ (1 - r ^ 2) :=
    Unit.l_le_two hK0 u0 hr (by rw [hu]; exact Un.u_le E)
  obtain ⟨w1, w2, w3, -⟩ := Unit.spec hK0 u0 (X.n h)
  have eε : (X.T E).ε = Unit.ε K₀ (X.n h) u := by rw [hu]; exact hT.ε
  have ew : (X.T E).w₀ = Unit.ε K₀ (X.n h) u * Unit.l K₀ u := by rw [hT.w, ← hu, w3]
  have el : (X.T E).l = Unit.l K₀ u := by rw [hu]; exact hT.l
  have hβ := Un.β_pos E
  obtain ⟨v0, v1, -⟩ := E.dir_spec M
  have hε1 : Unit.ε K₀ (X.n h) u ≤ Unit.l K₀ u ^ 3 := by
    rw [Unit.ε]
    refine div_le_self (by positivity) ?_
    have : (0 : ℝ) ≤ X.n h := (X.n h).cast_nonneg
    nlinarith
  have hvec : ‖E.vec‖ ≤ K * E.lu :=
    (E.edge_le M).trans (mul_le_mul_of_nonneg_left (lu_spec hG M S E).2.1 (by linarith [M.one_le]))
  have hV : volume (X.Rt E).Ω ≤
      ENNReal.ofReal (c * (Unit.ε K₀ (X.n h) u * Unit.l K₀ u * Unit.ε K₀ (X.n h) u)) := by
    refine H.volume_le.trans (ENNReal.ofReal_le_ofReal ?_)
    rw [ew, eε]
    exact mul_le_mul_of_nonneg_right (hc _ hn) (by positivity)
  have hA : (X.Rt E).A ≤ c' / Unit.ε K₀ (X.n h) u := by
    refine H.A_le.trans ?_
    rw [eε]
    exact div_le_div_of_nonneg_right (hc' _ hn) w1.le
  obtain ⟨s1, s2⟩ :=
    ph_size (C := E.cut m) (D := R.β E.s₁) v1 v0 H.adm.A_pos.le hA (by positivity) hV
  rw [eNT]
  refine ⟨fun q ↦ ?_, s1.trans (ENNReal.ofReal_le_ofReal ?_),
    s2.trans (ENNReal.ofReal_le_ofReal ?_)⟩
  · change R.β E.s₁ * (X.Rt E).β _ ≤ _
    calc _ ≤ R.β E.s₁ * (c * (2 * Unit.l K₀ (1 - r ^ 2))) := by
          gcongr
          refine (H.β_le _).trans ?_
          rw [el]
          exact mul_le_mul (hc _ hn) l2 hl.le hc0
      _ = _ := by ring
  · calc _ ≤ (K * E.lu) ^ 2 * (c * (Unit.l K₀ u ^ 3 * Unit.l K₀ u * Unit.l K₀ u ^ 3)) := by gcongr
      _ = K ^ 2 * c * E.lu ^ 2 * Unit.l K₀ u ^ 7 := by ring
      _ ≤ K ^ 2 * c * E.lu ^ 2 * (2 * Unit.l K₀ (1 - r ^ 2)) ^ 7 := by gcongr
      _ = _ := by ring
  · calc _ = c * c' ^ 2 * R.β E.s₁ ^ 2 * Unit.l K₀ u := by field_simp
      _ ≤ c * c' ^ 2 * R.β E.s₁ ^ 2 * (2 * Unit.l K₀ (1 - r ^ 2)) := by gcongr
      _ = _ := by ring

/-- **The size of the junctions.** -/
theorem Iso.jun_size {X : Build M F V g A r P m s K₀ ζ d₀ d₁ Yk Rk Rc θ δ' N₀ C₁ Cδ' Cs k G' W' Tj}
    {δj Cj Cδj : ℝ} (I : X.Iso δj Cj Cδj) (hCj : 0 ≤ Cj) (hl1 : 6 * K₀ * (1 - r ^ 2) ≤ 1) {D : ℝ}
    (hD : D = 16 * (Rc + 1) / gA κ K) (h : Dart N x Y) :
    (∀ q, (I.NJ h).β q ≤ Cj * D * Unit.l K₀ (1 - r ^ 2) * R.β (X.rep h).s₁) ∧ volume (I.NJ h).Ω ≤
    ENNReal.ofReal (4 * d₀ ^ 2 * D ^ 2 * Unit.l K₀ (1 - r ^ 2) ^ 7 * (X.rep h).lu ^ 2) ∧
    ENNReal.ofReal ((I.NJ h).A ^ 2) * volume (I.NJ h).Ω ≤
    ENNReal.ofReal (4 * (Cδj * Tj) ^ 2 * D ^ 2 * Unit.l K₀ (1 - r ^ 2) * R.β (X.rep h).s₁ ^ 2) := by
  have O := X.jun h
  have I' := I.ok h
  obtain ⟨Λ', H', U', hu, e1, e2, -⟩ := O.units
  have hK0 : 0 < K₀ := by linarith [hu.one_le]
  have hl := Unit.l_pos hK0 hu.τ_pos
  have l1 : Unit.l K₀ (1 - r ^ 2) ≤ 1 := Unit.l_le hK0 hu.τ_pos zero_le_one (by rwa [one_pow])
  have hβ := hu.D_pos
  have D0 : 0 ≤ D := by rw [hD]; exact infDist_nonneg.trans (X.dJ_dist h 0)
  have hK := M.one_le
  have hlen := (X.rep h).len_pos
  -- the units
  have hc : ch K d₀ (X.rep h) ≠ 0 := fun e ↦ by
    have := O.Λ_pos
    rw [e1, e, mul_zero] at this
    exact this.false
  have eD : X.H (X.rep h) / X.Λ (X.rep h) = Unit.l K₀ (1 - r ^ 2) * R.β (X.rep h).s₁ := by
    have hW := (Unit.spec hK0 hu.τ_pos 0).2.2.2.2.2.2.1
    rw [e1, e2, mul_div_mul_right _ _ hc, hu.eH, hu.eΛ]
    field_simp
  have eΛ : X.Λ (X.rep h) = Unit.W K₀ (1 - r ^ 2) * (d₀ * (X.rep h).lu) := by
    rw [e1, hu.eΛ, ch]
    field_simp
  have hW1 : Unit.W K₀ (1 - r ^ 2) ≤ Unit.l K₀ (1 - r ^ 2) ^ 4 := by
    rw [Unit.W]
    exact div_le_self (by positivity) hu.one_le
  have hW0 : 0 ≤ Unit.W K₀ (1 - r ^ 2) := by rw [Unit.W]; positivity
  have hV : volume (I.R (X.rep h)).Ω ≤ ENNReal.ofReal (4 * D ^ 2) := by
    rw [I'.Ω]
    exact volume_le_diam D0 fun z hz w
      hw ↦ by rw [hD]; exact X.dJ_diam h (subset_closure hz) (subset_closure hw)
  obtain ⟨s1, s2⟩ :=
    ph_size (Rg := I.R (X.rep h)) (t := e 0) (C := X.O h) (D := X.H (X.rep h) / X.Λ (X.rep h))
      (by simp [e]) O.Λ_pos I'.adm.A_pos.le I'.A.le (by positivity) hV
  refine ⟨fun q ↦ ?_, s1.trans (ENNReal.ofReal_le_ofReal ?_),
    s2.trans (ENNReal.ofReal_le_ofReal ?_)⟩
  · change X.H (X.rep h) / X.Λ (X.rep h) * (I.R (X.rep h)).β _ ≤ _
    rw [eD]
    calc _ ≤ Unit.l K₀ (1 - r ^ 2) * R.β (X.rep h).s₁ * (Cj * D) := by
          gcongr
          refine (I'.β_le _).trans ?_
          rw [hD]
          gcongr
          exact X.dJ_dist h _
      _ = _ := by ring
  · rw [eΛ]
    calc _ = Unit.W K₀ (1 - r ^ 2) ^ 2 * (d₀ ^ 2 * (X.rep h).lu ^ 2 * (4 * D ^ 2)) := by ring
      _ ≤ (Unit.l K₀ (1 - r ^ 2) ^ 4) ^ 2 * (d₀ ^ 2 * (X.rep h).lu ^ 2 * (4 * D ^ 2)) := by gcongr
      _ = Unit.l K₀ (1 - r ^ 2) ^ 7 * (d₀ ^ 2 * (X.rep h).lu ^ 2 * (4 * D ^ 2)) *
          Unit.l K₀ (1 - r ^ 2) := by ring
      _ ≤ Unit.l K₀ (1 - r ^ 2) ^ 7 * (d₀ ^ 2 * (X.rep h).lu ^ 2 * (4 * D ^ 2)) * 1 := by gcongr
      _ = _ := by ring
  · rw [eD]
    calc
      _ = 4 * (Cδj * Tj) ^ 2 * D ^ 2 * R.β (X.rep h).s₁ ^ 2 * Unit.l K₀ (1 - r ^ 2) *
          Unit.l K₀ (1 - r ^ 2) := by ring
      _ ≤ 4 * (Cδj * Tj) ^ 2 * D ^ 2 * R.β (X.rep h).s₁ ^ 2 * Unit.l K₀ (1 - r ^ 2) * 1 := by gcongr
      _ = _ := by ring

end Dyadic.Dart.Build

end Confinement
