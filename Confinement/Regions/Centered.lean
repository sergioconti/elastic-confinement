/-
Copyright (c) 2026 Sergio Conti, Francesco Maggi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sergio Conti, Francesco Maggi
-/
import Confinement.Regions.Transport
import Confinement.Junction.Main
import Confinement.Filling.Germ

/-!
# The centered gauge

[CM], Section 3.2, proof of (3.4). A pair is bounded in the gauge with slope `p` and infinitesimal
rotation `w`, with a constant `K`, if after this change of gauge the scalar is Lipschitz with
constant `K` and the vector is Lipschitz with constant `K²` (`Cen`). This does not depend on the
additive constants, so we state it for the increments. It is preserved by gauges with slope and
rotation close to `p`, `w` (`RelG`, `Cen.gauge`), and it gives an estimate without gauge for the
difference of two pairs (`Cen.sub`). The given pair `(F, V)` is bounded in the gauge of a point `x`,
in a ball around `x` with radius comparable to `β / A` (`Admissible.cen`).
-/

open Set Metric Filter Topology
open scoped RealInnerProductSpace

namespace Confinement

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)

open GFrame (J inner_two)

/-- The increments of the pair `(f, v)` between `z` and `z'` are bounded in the gauge `p`, `w`. -/
def Cen (p : ℝ²) (w K : ℝ) (f : ℝ² → ℝ) (v : ℝ² → ℝ²) (z z' : ℝ²) : Prop :=
  |f z' - f z - ⟪p, z' - z⟫| ≤ K * ‖z' - z‖ ∧
    ‖v z' - v z - (2 * (f z' - f z)) • p + ⟪p, z' - z⟫ • p - w • J (z' - z)‖ ≤ K ^ 2 * ‖z' - z‖

/-- An affine exact pair is close to the gauge `p`, `w`. -/
def RelG (p : ℝ²) (w K : ℝ) (q : ℝ²)
    (ω : ℝ) : Prop := ‖q - p‖ ≤ K ∧ |ω - w + (p 0 * q 1 - p 1 * q 0)| ≤ K ^ 2

lemma Cen.mono {p : ℝ²} {w K K' : ℝ} {f : ℝ² → ℝ} {v : ℝ² → ℝ²} {z z' : ℝ²}
    (h : Cen p w K f v z z') (hK : 0 ≤ K) (h1 : K ≤ K') : Cen p w K' f v z z' :=
  ⟨h.1.trans (by gcongr), h.2.trans (by gcongr)⟩

lemma RelG.mono {p q : ℝ²} {w K K' ω : ℝ} (h : RelG p w K q ω) (h1 : K ≤ K') : RelG p w K' q ω := by
  have hK : 0 ≤ K := (norm_nonneg _).trans h.1
  exact ⟨h.1.trans h1, h.2.trans (by gcongr)⟩

/-- **The difference of two pairs**, without a gauge. -/
theorem Cen.sub {p : ℝ²} {w K M : ℝ} {f g : ℝ² → ℝ} {v u : ℝ² → ℝ²} {z z' : ℝ²}
    (h : Cen p w K f v z z') (h' : Cen p w K g u z z') (hM : ‖p‖ ≤ M) :
    |f z' - g z' - (f z - g z)| ≤ 2 * K * ‖z' - z‖ ∧ ‖v z' - u z' - (v z - u z)‖ ≤
    (2 * K ^ 2 + 4 * K * M) * ‖z' - z‖ := by
  obtain ⟨a1, a2⟩ := h
  obtain ⟨b1, b2⟩ := h'
  have c1 : |f z' - g z' - (f z - g z)| ≤ 2 * K * ‖z' - z‖ := by
    have := abs_sub (f z' - f z - ⟪p, z' - z⟫) (g z' - g z - ⟪p, z' - z⟫)
    rw [show f z' - g z' - (f z - g z) =
      f z' - f z - ⟪p, z' - z⟫ - (g z' - g z - ⟪p, z' - z⟫) by ring]
    linarith
  refine ⟨c1, ?_⟩
  obtain ⟨a, ha⟩ :
      ∃ a, a = v z' - v z - (2 * (f z' - f z)) • p + ⟪p, z' - z⟫ • p - w • J (z' - z) := ⟨_, rfl⟩
  obtain ⟨b, hb⟩ :
      ∃ b, b = u z' - u z - (2 * (g z' - g z)) • p + ⟪p, z' - z⟫ • p - w • J (z' - z) := ⟨_, rfl⟩
  rw [← ha] at a2
  rw [← hb] at b2
  have e : v z' - u z' - (v z - u z) = a - b + (2 * (f z' - g z' - (f z - g z))) • p := by
    rw [ha, hb]
    module
  have n := norm_nonneg (z' - z)
  rw [e]
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul, Real.norm_eq_abs, abs_mul, abs_two]
  have h1 := norm_sub_le a b
  have h2 : |f z' - g z' - (f z - g z)| * ‖p‖ ≤ 2 * K * ‖z' - z‖ * M :=
    mul_le_mul c1 hM (norm_nonneg _) ((abs_nonneg _).trans c1)
  linarith

/-- **An affine exact pair**, in the centered gauge. -/
lemma aff_cen {p q : ℝ²} {w K ω : ℝ} (h : RelG p w K q ω) (d : ℝ²) :
    ‖⟪q, d⟫ • q + ω • J d - (2 * ⟪q, d⟫) • p + ⟪p, d⟫ • p - w • J d‖ ≤ 2 * K ^ 2 * ‖d‖ := by
  have e : ⟪q, d⟫ • q + ω • J d - (2 * ⟪q, d⟫) • p + ⟪p, d⟫ • p - w • J d =
      ⟪q - p, d⟫ • (q - p) + (ω - w + (p 0 * q 1 - p 1 * q 0)) • J d := by
    ext i
    simp only [inner_two, PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
    revert i
    refine Fin.forall_fin_two.2 ⟨?_, ?_⟩ <;> simp [J] <;> ring
  rw [e]
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul, norm_smul, Confinement.norm_J, Real.norm_eq_abs, Real.norm_eq_abs]
  have h1 := abs_real_inner_le_norm (q - p) d
  have h2 : |⟪q - p, d⟫| * ‖q - p‖ ≤ ‖q - p‖ * ‖d‖ * ‖q - p‖ := by gcongr
  have h3 : ‖q - p‖ * ‖q - p‖ ≤ K * K :=
    mul_le_mul h.1 h.1 (norm_nonneg _) ((norm_nonneg _).trans h.1)
  have h4 : ‖q - p‖ * ‖q - p‖ * ‖d‖ ≤ K * K * ‖d‖ := by gcongr
  have h5 : |ω - w + (p 0 * q 1 - p 1 * q 0)| * ‖d‖ ≤ K ^ 2 * ‖d‖ :=
    mul_le_mul_of_nonneg_right h.2 (norm_nonneg _)
  nlinarith

/-- Conversely, the infinitesimal rotation is determined by one increment. -/
lemma rel_of_incr {p q : ℝ²} {w K C ω : ℝ} (h : ‖q - p‖ ≤ K) {d : ℝ²} (hd : 0 < ‖d‖)
    (h1 : ‖⟪q, d⟫ • q + ω • J d - (2 * ⟪q, d⟫) • p + ⟪p, d⟫ • p - w • J d‖ ≤ C * ‖d‖) :
    |ω - w + (p 0 * q 1 - p 1 * q 0)| ≤ C + K ^ 2 := by
  have e : (ω - w + (p 0 * q 1 - p 1 * q 0)) • J d =
      (⟪q, d⟫ • q + ω • J d - (2 * ⟪q, d⟫) • p + ⟪p, d⟫ • p - w • J d) - ⟪q - p, d⟫ • (q - p) := by
    ext i
    simp only [inner_two, PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
    revert i
    refine Fin.forall_fin_two.2 ⟨?_, ?_⟩ <;> simp [J] <;> ring
  have h2 := congrArg norm e
  rw [norm_smul, Confinement.norm_J, Real.norm_eq_abs] at h2
  have h3 := norm_sub_le (⟪q, d⟫ • q + ω • J d - (2 * ⟪q, d⟫) • p + ⟪p, d⟫ • p - w • J d)
      (⟪q - p, d⟫ • (q - p))
  rw [← h2, norm_smul, Real.norm_eq_abs] at h3
  have h4 := abs_real_inner_le_norm (q - p) d
  have h5 : |⟪q - p, d⟫| * ‖q - p‖ ≤ ‖q - p‖ * ‖d‖ * ‖q - p‖ := by gcongr
  have h6 : ‖q - p‖ * ‖q - p‖ ≤ K * K := mul_le_mul h h (norm_nonneg _) ((norm_nonneg _).trans h)
  have h7 : ‖q - p‖ * ‖q - p‖ * ‖d‖ ≤ K * K * ‖d‖ := by gcongr
  refine le_of_mul_le_mul_right ?_ hd
  nlinarith

/-- **The change of gauge** by an affine exact pair. -/
theorem Cen.gauge {p : ℝ²} {w K L : ℝ} {γ : Aff} (h : RelG p w K γ.p γ.ω) (hL : 0 ≤ L)
    (O : ℝ²) {f : ℝ² → ℝ} {v : ℝ² → ℝ²} {z z' : ℝ²} (h1 : |f z' - f z| ≤ L * ‖z' - z‖)
    (h2 : ‖v z' - v z‖ ≤ L ^ 2 * ‖z' - z‖) :
    Cen p w (2 * (K + L)) (fun z ↦ γ.G (f z) (z - O)) (fun z ↦ γ.V (f z) (v z) (z - O)) z z' := by
  obtain ⟨d, hd⟩ : ∃ d, d = z' - z := ⟨_, rfl⟩
  have hK : 0 ≤ K := (norm_nonneg _).trans h.1
  have n := norm_nonneg d
  have i1 : ⟪γ.p, z' - O⟫ = ⟪γ.p, z - O⟫ + ⟪γ.p, d⟫ := by rw [← inner_add_right, hd]; congr 1; abel
  have e1 : γ.G (f z') (z' - O) - γ.G (f z) (z - O) = f z' - f z + ⟪γ.p, d⟫ := by
    simp only [Aff.G, Aff.g, i1]
    ring
  have i2 : J (z' - O) = J (z - O) + J d := by
    rw [hd]
    ext i
    revert i
    refine Fin.forall_fin_two.2 ⟨?_, ?_⟩ <;> simp [J]
  have e2 : γ.V (f z') (v z') (z' - O) - γ.V (f z) (v z) (z - O) =
      v z' - v z + (2 * (f z' - f z)) • γ.p + ⟪γ.p, d⟫ • γ.p + γ.ω • J d := by
    simp only [Aff.V, Aff.v, i1, i2]
    module
  unfold Cen
  rw [← hd] at h1 h2 ⊢
  beta_reduce
  rw [e1, e2]
  constructor
  · rw [show f z' - f z + ⟪γ.p, d⟫ - ⟪p, d⟫ =
      f z' - f z + ⟪γ.p - p, d⟫ by rw [inner_sub_left]; ring]
    have h3 := abs_real_inner_le_norm (γ.p - p) d
    have h4 : ‖γ.p - p‖ * ‖d‖ ≤ K * ‖d‖ := mul_le_mul_of_nonneg_right h.1 n
    have h5 := abs_add_le (f z' - f z) ⟪γ.p - p, d⟫
    nlinarith
  · have e3 : v z' - v z + (2 * (f z' - f z)) • γ.p + ⟪γ.p, d⟫ • γ.p + γ.ω • J d - (2 * (f z' -
        f z + ⟪γ.p, d⟫)) • p + ⟪p, d⟫ • p - w • J d = v z' - v z + (2 * (f z' - f z)) • (γ.p - p) +
        (⟪γ.p, d⟫ • γ.p + γ.ω • J d - (2 * ⟪γ.p, d⟫) • p + ⟪p, d⟫ • p - w • J d) := by module
    rw [e3]
    have h3 := aff_cen h d
    have h4 : ‖(2 * (f z' - f z)) • (γ.p - p)‖ ≤ 2 * (L * ‖d‖) * K := by
      rw [norm_smul, Real.norm_eq_abs, abs_mul, abs_two]
      exact mul_le_mul (by linarith) h.1 (norm_nonneg _) (by positivity)
    have h5 := norm_add₃_le (a := v z' - v z) (b := (2 * (f z' - f z)) • (γ.p - p)) (c :=
        ⟪γ.p, d⟫ • γ.p + γ.ω • J d - (2 * ⟪γ.p, d⟫) • p + ⟪p, d⟫ • p - w • J d)
    have h6 : 0 ≤ (2 * K ^ 2 + 6 * (K * L) + 3 * L ^ 2) * ‖d‖ := by positivity
    nlinarith

/-! ### The pairs of the sites -/

lemma cross_le (a b : ℝ²) : |a 0 * b 1 - a 1 * b 0| ≤ ‖a‖ * ‖b‖ := by
  have h1 := abs_real_inner_le_norm (J a) b
  rw [Confinement.norm_J, inner_two] at h1
  have e : J a 0 * b 0 + J a 1 * b 1 = a 0 * b 1 - a 1 * b 0 := by simp [J]; ring
  rwa [e] at h1

/-- **The pair of a site**, [CM], (4.3), in the centered gauge. -/
lemma RelG.site {p g : ℝ²} {w K ω r : ℝ} {a : SiteJet} (hr0 : 0 ≤ r) (hr1 : r ≤ 1)
    (h1 : RelG p w K g ω) (h2 : RelG p w K a.p a.w) (O Z : ℝ²) (G : ℝ) :
    RelG p w (2 * K) (a.aff r O G Z g ω).p (a.aff r O G Z g ω).ω := by
  have hK : 0 ≤ K := (norm_nonneg _).trans h1.1
  have r2 : r ^ 2 ≤ 1 := pow_le_one₀ hr0 hr1
  constructor
  · change ‖r • g + (1 - r) • a.p - p‖ ≤ _
    rw [show r • g + (1 - r) • a.p - p = r • (g - p) + (1 - r) • (a.p - p) by module]
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul, norm_smul, Real.norm_of_nonneg hr0, Real.norm_of_nonneg (by linarith)]
    have k1 := mul_le_mul_of_nonneg_left h1.1 hr0
    have k2 := mul_le_mul_of_nonneg_left h2.1 (by linarith : 0 ≤ 1 - r)
    nlinarith
  · change |r ^ 2 * ω + (1 - r ^ 2) * a.w + r * (1 - r) * (g 0 * a.p 1 - g 1 * a.p 0) - w +
      (p 0 * (r • g + (1 - r) • a.p) 1 - p 1 * (r • g + (1 - r) • a.p) 0)| ≤ _
    have e : r ^ 2 * ω + (1 - r ^ 2) * a.w + r * (1 - r) * (g 0 * a.p 1 - g 1 * a.p 0) - w +
        (p 0 * (r • g + (1 - r) • a.p) 1 - p 1 * (r • g + (1 - r) • a.p) 0) = r ^ 2 *
        (ω - w + (p 0 * g 1 - p 1 * g 0)) + (1 - r ^ 2) * (a.w - w + (p 0 * a.p 1 - p 1 * a.p 0)) +
        r * (1 - r) * ((g - p) 0 * (a.p - p) 1 - (g - p) 1 * (a.p - p) 0) := by
      simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
      ring
    rw [e]
    refine (abs_add_three _ _ _).trans ?_
    rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg (sq_nonneg r), abs_of_nonneg (by linarith :
      0 ≤ 1 - r ^ 2), abs_of_nonneg (mul_nonneg hr0 (by linarith : 0 ≤ 1 - r))]
    have k1 := mul_le_mul_of_nonneg_left h1.2 (sq_nonneg r)
    have k2 := mul_le_mul_of_nonneg_left h2.2 (by linarith : 0 ≤ 1 - r ^ 2)
    have k3 := (cross_le (g - p) (a.p - p)).trans (mul_le_mul h1.1 h2.1 (norm_nonneg _) hK)
    have k4 : r * (1 - r) ≤ 1 := by nlinarith
    have k5 : r * (1 - r) * |(g - p) 0 * (a.p - p) 1 - (g - p) 1 * (a.p - p) 0| ≤ 1 * (K * K) :=
      mul_le_mul k4 k3 (abs_nonneg _) zero_le_one
    nlinarith

/-- The mean value of two affine pairs. -/
lemma RelG.mean {p g₁ g₂ : ℝ²} {w K ω₁ ω₂ : ℝ} (h1 : RelG p w K g₁ ω₁)
    (h2 : RelG p w K g₂ ω₂) : RelG p w K ((1 / 2 : ℝ) • (g₁ + g₂)) ((ω₁ + ω₂) / 2) := by
  constructor
  · rw [show (1 / 2 : ℝ) • (g₁ + g₂) - p = (1 / 2 : ℝ) • ((g₁ - p) + (g₂ - p)) by module, norm_smul,
      Real.norm_of_nonneg (by norm_num)]
    linarith [norm_add_le (g₁ - p) (g₂ - p), h1.1, h2.1]
  · have e : (ω₁ + ω₂) / 2 - w +
        (p 0 * ((1 / 2 : ℝ) • (g₁ + g₂)) 1 - p 1 * ((1 / 2 : ℝ) • (g₁ + g₂)) 0) =
        ((ω₁ - w + (p 0 * g₁ 1 - p 1 * g₁ 0)) + (ω₂ - w + (p 0 * g₂ 1 - p 1 * g₂ 0))) / 2 := by
      simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      ring
    rw [e, abs_div, abs_two]
    linarith [abs_add_le (ω₁ - w + (p 0 * g₁ 1 - p 1 * g₁ 0)) (ω₂ - w + (p 0 * g₂ 1 - p 1 * g₂ 0)),
      h1.2, h2.2]

end Confinement
