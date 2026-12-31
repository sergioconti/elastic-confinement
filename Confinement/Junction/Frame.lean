/-
Copyright (c) 2026 Sergio Conti, Francesco Maggi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sergio Conti, Francesco Maggi
-/
import Confinement.Junction.Sites
import Confinement.Junction.Units
import Confinement.Strips.NearEdge

/-!
# The junction frame

[CM], Section 6.4. The strips near a junction are written in the units of the junction. The scalar
and the vector of the strip of an edge are functions `Jn.G`, `Jn.V` of the point and of a parameter
`ϑ`. It contains the parameters of Lemma 6.4, second part, the ratios of the units, and the
coefficients of the affine pair of one of the two sites. For `ϑ = 0` one has the reference strip.
The theorem `frame_eq` is algebra, `frame_small` contains the estimates of the units and of Lemma
6.4, first part.
-/

open scoped RealInnerProductSpace

namespace Confinement

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)

open GFrame (J inner_two)

/-! ### The strip in the original coordinates -/

/-- The pair with values `g`, `v` in the units of the edge: `C` is the cut, `t` the direction, `ℓ`
the length, `D` the unit of the slopes, and `γ` is the change of gauge of the edge. -/
noncomputable def phG (γ : Aff) (t C : ℝ²) (ℓ D : ℝ) (g : ℝ² → ℝ) (q : ℝ²) : ℝ :=
  γ.G (D * ℓ * g (ℓ⁻¹ • fr t (q - C))) (q - C)
noncomputable def phV (γ : Aff) (t C : ℝ²) (ℓ D : ℝ) (g : ℝ² → ℝ) (v : ℝ² → ℝ²) (q : ℝ²) : ℝ² :=
  γ.V (D * ℓ * g (ℓ⁻¹ • fr t (q - C))) ((D ^ 2 * ℓ) • un t (v (ℓ⁻¹ • fr t (q - C)))) (q - C)

/-- The slope of the crease is a change of gauge. -/
lemma tilt_edge {t : ℝ²} {ν d D ℓ s g : ℝ} (hν : ν ^ 2 = 1)
    (hℓ : 0 < ℓ) {x y W v : ℝ²} (hx : x = ℓ⁻¹ • fr t y)
    (hg : g = ν * d * x 1 + s) (h0 : v 0 = W 0) (h1 : v 1 = 2 * ν * d * g - d ^ 2 * x 1 + W 1) :
    D * ℓ * g = (Aff.tilt (ν * d * D) (J t)).G (D * ℓ * s) y ∧
    (D ^ 2 * ℓ) • un t v = (Aff.tilt (ν * d * D) (J t)).V (D * ℓ * s) ((D ^ 2 * ℓ) • un t W) y := by
  have e : ℓ * x 1 = ⟪J t, y⟫ := by
    rw [hx]
    simp only [fr, PiLp.smul_apply, smul_eq_mul, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    rw [mul_inv_cancel_left₀ hℓ.ne']
  constructor
  · simp only [Aff.G, Aff.g, Aff.tilt, real_inner_smul_left, ← e, hg]
    ring
  · have e1 : v 1 = W 1 + 2 * ν * d * s + d ^ 2 * x 1 := by
      rw [h1, hg]
      linear_combination 2 * d ^ 2 * x 1 * hν
    simp only [Aff.V, Aff.v, Aff.tilt, real_inner_smul_left, ← e, un, h0, e1]
    have k : (ν * d * D * (ℓ * x 1)) * (ν * d * D) = D ^ 2 * ℓ * (d ^ 2 * x 1) := by
      linear_combination D ^ 2 * d ^ 2 * ℓ * x 1 * hν
    rw [smul_smul (ν * d * D * (ℓ * x 1)), k]
    module

/-! ### The strip in the units of the junction -/

namespace Jn

/-- The parameters: those of the strip, the relative errors of the units and the distance of the
center from the axis of the strip, and the coefficients of the affine pair. -/
abbrev P : Type := Pc.Th × (ℝ × ℝ × ℝ) × (ℝ² × ℝ) × (ℝ × ℝ²)

/-- The affine pair of the site; `A` is its value in the reference. -/
def aff (A : ℝ²) (ϑ : P) : Aff := ⟨ϑ.2.2.1.1, ϑ.2.2.1.2, ϑ.2.2.2.1, A + ϑ.2.2.2.2⟩

/-- The point in the units of the strip, where `a` is the width of the half tooth in the reference.
-/
noncomputable def loc (a : ℝ) (t : ℝ²) (ϑ : P) (X : ℝ²) : ℝ² :=
  (a * (1 + ϑ.2.1.1))⁻¹ • fr t X + ϑ.2.1.2.2 • e 0

/-- The scalar. -/
noncomputable def G₀ (a σ : ℝ) (t : ℝ²) (G : Pc.Th × ℝ² → ℝ) (ϑ : P) (X : ℝ²) : ℝ :=
  σ * (a * (1 + ϑ.2.1.2.1)) * G (ϑ.1, loc a t ϑ X)
noncomputable def G (a σ : ℝ) (t A : ℝ²) (G : Pc.Th × ℝ² → ℝ) (ϑ : P) (X : ℝ²) : ℝ :=
  (aff A ϑ).G (G₀ a σ t G ϑ X) X

/-- The vector. -/
noncomputable def V (a σ : ℝ) (t A : ℝ²) (G : Pc.Th × ℝ² → ℝ)
    (W : Pc.Th × ℝ² → ℝ²) (ϑ : P) (X : ℝ²) : ℝ² := (aff A ϑ).V (G₀ a σ t G ϑ X)
    ((a * (1 + ϑ.2.1.2.1) ^ 2 / (1 + ϑ.2.1.1)) • un t (W (ϑ.1, loc a t ϑ X))) X

/-- **The reference strip.** -/
lemma zero (a σ : ℝ) (t A : ℝ²) (G' : Pc.Th × ℝ² → ℝ) (W : Pc.Th × ℝ² → ℝ²) (X : ℝ²) :
    G a σ t A G' 0 X = σ * a * G' (0, a⁻¹ • fr t X) ∧
    V a σ t A G' W 0 X = A + a • un t (W (0, a⁻¹ • fr t X)) := by
  constructor
  · simp [G, G₀, aff, Aff.G, Aff.g, loc]
  · simp [V, G₀, aff, Aff.V, Aff.v, loc, add_comm]

end Jn

/-- The coordinates of a point in the units of the strip, computed in the edge and in the junction.
-/
theorem frame_loc {w y m s : ℝ} {t C O : ℝ²} {ℓ Λ : ℝ} (hℓ : 0 < ℓ) (hw : 0 < w)
    (hO : fr t (O - C) = ℓ • !₂[-(m * y) + w * s, y]) {a : ℝ} {ϑ : Jn.P}
    (h2 : a * (1 + ϑ.2.1.1) = ℓ * w / Λ) (h5 : ϑ.2.1.2.2 = s) (X : ℝ²) :
    Edge.loc w y m (ℓ⁻¹ • fr t (O + Λ • X - C)) = Jn.loc a t ϑ X := by
  obtain ⟨x, hx⟩ : ∃ x, x = ℓ⁻¹ • fr t (O + Λ • X - C) := ⟨_, rfl⟩
  have eq : O + Λ • X - C = (O - C) + Λ • X := by abel
  have ex : ℓ • x = ℓ • !₂[-(m * y) + w * s, y] + Λ • fr t X := by
    rw [hx, smul_inv_smul₀ hℓ.ne', eq, fr_add, hO, fr_smul]
  have ex0 : ℓ * x 0 = ℓ * (-(m * y) + w * s) + Λ * fr t X 0 := by
    simpa using congrArg (fun z : ℝ² ↦ z 0) ex
  have ex1 : ℓ * x 1 = ℓ * y + Λ * fr t X 1 := by simpa using congrArg (fun z : ℝ² ↦ z 1) ex
  rw [← hx, Jn.loc, h2, h5]
  ext i
  revert i
  refine Fin.forall_fin_two.2 ⟨?_, ?_⟩ <;> simp [Edge.loc, e]
  · field_simp
    linear_combination ex0
  · field_simp
    linear_combination ex1

/-- **The strip in the junction frame.** The point `O` is the center of the junction, and `Λ`, `H`,
`U` are the units of the junction for lengths, for the scalar and for the vector. The pair of one
site is `γ₁` composed with `β`, and also `γ` composed with the slope of the crease. -/
theorem frame_eq {ν d σ w l y m s : ℝ} {θ : Pc.Th} {N : Set ℝ²} {G : Pc.Th × ℝ² → ℝ}
    {W : Pc.Th × ℝ² → ℝ²} {g : ℝ² → ℝ} {v : ℝ² → ℝ²} {γ γ₁ β : Aff} {t C O : ℝ²} {ℓ D Λ H U : ℝ}
    (hν : ν ^ 2 = 1) (hℓ : 0 < ℓ) (hw : 0 < w) (hΛ : 0 < Λ) (hH : 0 < H) (hU : 0 < U)
    (hu : H ^ 2 = Λ * U) (hO : fr t (O - C) = ℓ • !₂[-(m * y) + w * s, y])
    (hγ : (γ.comp (.tilt (ν * d * D) (J t))).at (O - C) = γ₁.comp β) {a : ℝ}
    {A : ℝ²} {ϑ : Jn.P} (h1 : ϑ.1 = θ) (h2 : a * (1 + ϑ.2.1.1) = ℓ * w / Λ)
    (h3 : a * (1 + ϑ.2.1.2.1) = D * ℓ * w * l / H) (h4 : Jn.aff A ϑ = β.unit Λ H U)
    (h5 : ϑ.2.1.2.2 = s) (ha : 0 < a) {X : ℝ²}
    (h : Edge.At ν d σ w l y m θ N G W (ℓ⁻¹ • fr t (O + Λ • X - C)) (g (ℓ⁻¹ • fr t (O + Λ • X - C)))
    (v (ℓ⁻¹ • fr t (O + Λ • X - C)))) : Jn.loc a t ϑ X ∈ N ∧ phG γ t C ℓ D g (O + Λ • X) =
    γ₁.G (H * Jn.G a σ t A G ϑ X) (Λ • X) ∧ phV γ t C ℓ D g v (O + Λ • X) =
    γ₁.V (H * Jn.G a σ t A G ϑ X) (U • Jn.V a σ t A G W ϑ X) (Λ • X) := by
  obtain ⟨x, hx⟩ : ∃ x, x = ℓ⁻¹ • fr t (O + Λ • X - C) := ⟨_, rfl⟩
  have eq : O + Λ • X - C = (O - C) + Λ • X := by abel
  have el : Edge.loc w y m x = Jn.loc a t ϑ X := by rw [hx]; exact frame_loc hℓ hw hO h2 h5 X
  rw [← hx] at h
  obtain ⟨p1, p2, p3, p4⟩ := h
  rw [el] at p1 p2 p3 p4
  obtain ⟨L, hL⟩ : ∃ L, L = Jn.loc a t ϑ X := ⟨_, rfl⟩
  refine ⟨p1, ?_⟩
  rw [← hL] at p2 p3 p4
  obtain ⟨t1, t2⟩ := tilt_edge (t := t) (D := D) (s := σ * (w * l) * G (θ, L))
      (W := (w * l ^ 2) • W (θ, L)) hν hℓ hx p2 (by simpa using p3) (by simpa using p4)
  -- the values in the units of the junction
  have k1 : D * ℓ * (σ * (w * l) * G (θ, L)) = H * Jn.G₀ a σ t G ϑ X := by
    rw [Jn.G₀, h1, ← hL, h3]
    field_simp
  have k2 : (D ^ 2 * ℓ) • un t ((w * l ^ 2) • W (θ, L)) =
      U • (a * (1 + ϑ.2.1.2.1) ^ 2 / (1 + ϑ.2.1.1)) • un t (W (θ, L)) := by
    have q0 : 0 < a * (1 + ϑ.2.1.1) := by rw [h2]; positivity
    have q1 : 0 < 1 + ϑ.2.1.1 := (mul_pos_iff_of_pos_left ha).1 q0
    have e : a * (1 + ϑ.2.1.2.1) ^ 2 / (1 + ϑ.2.1.1) =
        (a * (1 + ϑ.2.1.2.1)) ^ 2 / (a * (1 + ϑ.2.1.1)) := by field_simp
    rw [e, h2, h3, un_smul, smul_smul, smul_smul]
    congr 1
    field_simp
    rw [hu]
    ring
  have key : ∀ g₀ v₀, γ.G ((Aff.tilt (ν * d * D) (J t)).G g₀ (O + Λ • X - C)) (O + Λ • X - C) =
      γ₁.G (β.G g₀ (Λ • X)) (Λ • X) ∧ γ.V ((Aff.tilt (ν * d * D) (J t)).G g₀ (O + Λ • X - C))
      ((Aff.tilt (ν * d * D) (J t)).V g₀ v₀ (O + Λ • X - C)) (O + Λ • X - C) =
      γ₁.V (β.G g₀ (Λ • X)) (β.V g₀ v₀ (Λ • X)) (Λ • X) := fun g₀ v₀ ↦ by
    obtain ⟨c1, c2⟩ := Aff.comp_eq γ (.tilt (ν * d * D) (J t)) g₀ v₀ (O + Λ • X - C)
    obtain ⟨c3, c4⟩ := Aff.at_eq (γ.comp (.tilt (ν * d * D) (J t))) (O - C) g₀ v₀ (Λ • X)
    obtain ⟨c5, c6⟩ := Aff.comp_eq γ₁ β g₀ v₀ (Λ • X)
    rw [← c1, ← c2, ← c5, ← c6, eq, ← c3, ← c4, hγ]
    exact ⟨rfl, rfl⟩
  obtain ⟨u1, u2⟩ := β.unit_eq hΛ hH hU hu (Jn.G₀ a σ t G ϑ X)
      ((a * (1 + ϑ.2.1.2.1) ^ 2 / (1 + ϑ.2.1.1)) • un t (W (θ, L))) X
  rw [k1] at t1 t2
  rw [k2] at t2
  obtain ⟨s1, s2⟩ :=
    key (H * Jn.G₀ a σ t G ϑ X) (U • (a * (1 + ϑ.2.1.2.1) ^ 2 / (1 + ϑ.2.1.1)) • un t (W (θ, L)))
  rw [phG, phV, ← hx, t1, t2, s1, s2, u1, u2, ← h4, Jn.G, Jn.V, h1, ← hL]
  exact ⟨rfl, rfl⟩

/-! ### The estimates -/

/-- The units of the junction: `D` is the unit of the slopes and `ℓ` the length for the triangle. -/
structure JUnits (K τ D ℓ Λ H U : ℝ) : Prop where
  one_le : 1 ≤ K
  τ_pos : 0 < τ
  τ_le : 6 * K * τ ≤ 1
  D_pos : 0 < D
  ℓ_pos : 0 < ℓ
  eΛ : Λ = Unit.W K τ * ℓ
  eH : H = Unit.W K τ * Unit.l K τ * D * ℓ
  eU : U = 6 * τ * D ^ 2 * ℓ

lemma JUnits.pos {K τ D ℓ Λ H U : ℝ} (h : JUnits K τ D ℓ Λ H U) :
    0 < Λ ∧ 0 < H ∧ 0 < U ∧ H ^ 2 = Λ * U := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ := h
  have hK : 0 < K := by linarith
  have hl := Unit.l_pos hK h2
  obtain ⟨-, -, -, -, -, -, w1, w2⟩ := Unit.spec hK h2 0
  refine ⟨by rw [h6]; positivity, by rw [h7]; positivity, by rw [h8]; positivity, ?_⟩
  rw [h6, h7, h8]
  linear_combination Unit.W K τ * D ^ 2 * ℓ ^ 2 * w2

/-- **[CM], Lemma 6.4, first part**: the affine pair of a site in the units of the junction, for the
estimates in `SiteJet.rel_small`. -/
theorem JUnits.site {K τ D ℓ Λ H U : ℝ} (h : JUnits K τ D ℓ Λ H U)
    {β : Aff} {z : ℝ²} {η : ℝ} (hη : 0 ≤ η) (b1 : ‖β.p‖ ≤ τ * (η * D))
    (b2 : |β.c| ≤ τ * (η * D * ℓ)) (b3 : |β.ω| ≤ τ * (η * D ^ 2))
    (b4 : ‖β.b - (τ * D ^ 2) • z‖ ≤ τ * (η * D ^ 2 * ℓ)) : ‖(β.unit Λ H U).p‖ ≤ η ∧
    |(β.unit Λ H U).c| ≤ η ∧ |(β.unit Λ H U).ω| ≤ η ∧ ‖(β.unit Λ H U).b - (6 * ℓ)⁻¹ • z‖ ≤ η := by
  obtain ⟨pΛ, pH, pU, -⟩ := h.pos
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ := h
  have hK : 0 < K := by linarith
  obtain ⟨-, -, -, -, -, -, w1, w2⟩ := Unit.spec hK h2 0
  obtain ⟨l, hl⟩ : ∃ l, l = Unit.l K τ := ⟨_, rfl⟩
  obtain ⟨W, hW⟩ : ∃ W, W = Unit.W K τ := ⟨_, rfl⟩
  have l0 : 0 < l := hl ▸ Unit.l_pos hK h2
  have l1 : l ≤ 1 := hl ▸ Unit.l_le hK h2 zero_le_one (by simpa using h3)
  have l6 : l ^ 6 = 6 * K * τ := hl ▸ Unit.l_six hK h2
  rw [← hl, ← hW] at w2
  rw [← hW] at w1 h6 h7
  rw [← hl] at h7
  -- `τ ≤ l ^ 6`
  have hτ : τ ≤ l ^ 6 := by
    rw [l6]
    nlinarith
  have hτ1 : τ ≤ l := hτ.trans (pow_le_of_le_one l0.le l1 (by norm_num))
  have hτ2 : τ ≤ l ^ 2 := hτ.trans (pow_le_pow_of_le_one l0.le l1 (by norm_num))
  have hτ3 : τ ≤ W * l := by
    have : W * l * l ≤ W * l * 1 := by gcongr
    nlinarith
  refine ⟨?_, ?_, ?_, ?_⟩
  · change ‖(Λ / H) • β.p‖ ≤ η
    have e : Λ / H = (l * D)⁻¹ := by
      rw [h6, h7]
      field_simp
    rw [e, norm_smul, Real.norm_of_nonneg (by positivity), inv_mul_le_iff₀ (by positivity)]
    calc _ ≤ τ * (η * D) := b1
      _ ≤ l * (η * D) := by gcongr
      _ = _ := by ring
  · change |β.c / H| ≤ η
    rw [abs_div, abs_of_pos pH, div_le_iff₀ pH, h7]
    calc _ ≤ τ * (η * D * ℓ) := b2
      _ ≤ W * l * (η * D * ℓ) := by gcongr
      _ = _ := by ring
  · change |β.ω * Λ / U| ≤ η
    have e : U = l ^ 2 * D ^ 2 * Λ := by
      rw [h8, h6]
      linear_combination -D ^ 2 * ℓ * w2
    rw [e, mul_div_mul_right _ _ pΛ.ne', abs_div, abs_of_pos (by positivity : 0 < l ^ 2 * D ^ 2),
      div_le_iff₀ (by positivity)]
    calc _ ≤ τ * (η * D ^ 2) := b3
      _ ≤ l ^ 2 * (η * D ^ 2) := by gcongr
      _ = _ := by ring
  · change ‖U⁻¹ • β.b - _‖ ≤ η
    have e : U⁻¹ • β.b - (6 * ℓ)⁻¹ • z = U⁻¹ • (β.b - (τ * D ^ 2) • z) := by
      rw [smul_sub, smul_smul]
      congr 2
      rw [h8]
      field_simp
    rw [e, norm_smul, norm_inv, Real.norm_of_nonneg pU.le, inv_mul_le_iff₀ pU, h8]
    have : 0 ≤ τ * (η * D ^ 2 * ℓ) := by positivity
    calc _ ≤ τ * (η * D ^ 2 * ℓ) := b4
      _ ≤ 6 * (τ * (η * D ^ 2 * ℓ)) := by linarith
      _ = _ := by ring

/-- **The parameters of the strip in the junction frame are small.** The strip has `2 n + 1` teeth,
its translation is `u`, and `D'`, `ℓ'` are the unit of the slopes and the length of the edge. -/
theorem JUnits.param {K τ D ℓ Λ H U : ℝ} (h : JUnits K τ D ℓ Λ H U)
    {u D' ℓ' ζ η : ℝ} (n : ℕ) (hu : 0 < u) (hℓ' : 0 < ℓ') (hζ : 0 ≤ ζ) (hζ1 : ζ ≤ 1)
    {s : ℝ} (hs : |s| ≤ η) (h1 : |u - τ| ≤ ζ * τ) (h2 : |D' / D - 1| ≤ ζ) {β : Aff} {A : ℝ²}
    (h3 : ‖(β.unit Λ H U).p‖ ≤ η ∧ |(β.unit Λ H U).c| ≤ η ∧
    |(β.unit Λ H U).ω| ≤ η ∧ ‖(β.unit Λ H U).b - A‖ ≤ η) (θ : Pc.Th) (hθ : ‖θ‖ ≤ η) :
    ∃ ϑ : Jn.P, ϑ.1 = θ ∧ ℓ' / ((2 * n + 1) * ℓ) * (1 + ϑ.2.1.1) = ℓ' * Unit.w K n u / Λ ∧
    ℓ' / ((2 * n + 1) * ℓ) * (1 + ϑ.2.1.2.1) = D' * ℓ' * Unit.w K n u * Unit.l K u / H ∧
    Jn.aff A ϑ = β.unit Λ H U ∧ ϑ.2.1.2.2 = s ∧ ‖ϑ‖ ≤ max η (3 * ζ) := by
  obtain ⟨pΛ, pH, pU, -⟩ := h.pos
  obtain ⟨k1, k2, -, k4, k5, k6, k7, -⟩ := h
  have hK : 0 < K := by linarith
  obtain ⟨x, x0, x1, x2, -, -, x4, x5, -⟩ := Unit.compare hK hu k2 h1
  obtain ⟨-, -, -, -, -, v1, -, -⟩ := Unit.spec hK hu n
  obtain ⟨-, -, -, -, -, -, w1, -⟩ := Unit.spec hK k2 0
  have l0 := Unit.l_pos hK k2
  have hw : Unit.w K n u = x ^ 4 * Unit.W K τ / (2 * n + 1) := by
    rw [← x2, ← v1]
    field_simp
  obtain ⟨a1, a2, a3, a4⟩ := h3
  refine ⟨(θ, (x ^ 4 - 1, x ^ 5 * (D' / D) - 1, s), ((β.unit Λ H U).p, (β.unit Λ H U).c),
    ((β.unit Λ H U).ω, (β.unit Λ H U).b - A)), rfl, ?_, ?_, ?_, rfl, ?_⟩
  · change _ * (1 + (x ^ 4 - 1)) = _
    rw [hw, k6]
    field_simp
    ring
  · change _ * (1 + (x ^ 5 * (D' / D) - 1)) = _
    rw [hw, k7, x1]
    field_simp
    ring
  · ext i
    · rfl
    · rfl
    · rfl
    · simp [Jn.aff]
  · have b1 : |x ^ 5 * (D' / D) - 1| ≤ 3 * ζ := by
      have e : x ^ 5 * (D' / D) - 1 = (x ^ 5 - 1) * (D' / D - 1) + (x ^ 5 - 1) + (D' / D - 1) := by
        ring
      rw [e]
      have : |(x ^ 5 - 1) * (D' / D - 1)| ≤ ζ * 1 := by
        rw [abs_mul]
        exact mul_le_mul x5 (h2.trans hζ1) (abs_nonneg _) hζ
      have := abs_add_le ((x ^ 5 - 1) * (D' / D - 1) + (x ^ 5 - 1)) (D' / D - 1)
      have := abs_add_le ((x ^ 5 - 1) * (D' / D - 1)) (x ^ 5 - 1)
      linarith
    simp only [Prod.norm_def, max_le_iff, Real.norm_eq_abs]
    have m1 : η ≤ max η (3 * ζ) := le_max_left _ _
    have m2 : 3 * ζ ≤ max η (3 * ζ) := le_max_right _ _
    rw [Prod.norm_def] at hθ
    simp only [max_le_iff] at hθ
    refine ⟨?_, ⟨by linarith, by linarith, by linarith⟩,
      ⟨by linarith, by linarith⟩, by linarith, by linarith⟩
    simpa only [Prod.norm_def, max_le_iff, Real.norm_eq_abs]
      using (Prod.norm_def θ ▸ max_le hθ.1 hθ.2 : ‖θ‖ ≤ η).trans m1

end Confinement
