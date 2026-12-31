/-
Copyright (c) 2026 Sergio Conti, Francesco Maggi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sergio Conti, Francesco Maggi
-/
import Confinement.Junction.MeshTri

/-!
# The junctions of the mesh

[CM], Lemma 7.1 for the triangles of the mesh: the strips of the three edges agree to first order at
the corners, and the junction can be filled. All constants are uniform.
-/

open Set Metric Filter Topology
open scoped RealInnerProductSpace NNReal

namespace Confinement

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)

open GFrame (J inner_two)

/-- The second coordinate of a point of the junction in units of the strip. -/
lemma Jn.lJ_one_le {z : Jn.ZS} (h1 : 1 / 2 ≤ z.1) (h2 : ‖z.2.1‖ = 1) (h3 : ‖z.2.2.2‖ ≤ 1 / 2)
    (X : ℝ²) : Jn.Reg z ∧ |Jn.lJ (z, X) 1| ≤ 4 * ‖X‖ := by
  have b1 : |z.2.2.2.2.1.1| ≤ 1 / 2 :=
    (((norm_fst_le z.2.2.2.2.1).trans (norm_fst_le z.2.2.2.2)).trans (norm_snd_le z.2.2.2)).trans h3
  have b2 := (abs_le.1 b1).1
  have h4 : 1 / 4 ≤ z.1 * (1 + z.2.2.2.2.1.1) := by nlinarith
  refine ⟨⟨by linarith, by linarith⟩, ?_⟩
  have e1 : Jn.lJ (z, X) 1 = (z.1 * (1 + z.2.2.2.2.1.1))⁻¹ * ⟪J z.2.1, X⟫ := by
    simp [Jn.lJ, Jn.loc, fr, e]
  have h5 : |⟪J z.2.1, X⟫| ≤ ‖X‖ := by
    have := abs_real_inner_le_norm (J z.2.1) X
    rwa [norm_J, h2, one_mul] at this
  rw [e1, abs_mul, abs_of_pos (by positivity)]
  have h6 : (z.1 * (1 + z.2.2.2.2.1.1))⁻¹ ≤ 4 := by
    rw [inv_le_comm₀ (by linarith) (by norm_num)]
    linarith
  exact mul_le_mul h6 h5 (abs_nonneg _) (by norm_num)

namespace Dyadic.Dart

variable {a₀ κ K B : ℝ} {F : ℝ² → ℝ} {V : ℝ² → ℝ²} {R : Region} {N : ℕ} {x : Key × ℕ → ℝ}
  {Y : Coord R.β R.A a₀} {G : ℝ² → ℝ} {Z : ℝ² → ℝ²} {g : Fc R.β R.A a₀ → ℝ²}
  {A : Fc R.β R.A a₀ → ℝ² →L[ℝ] ℝ²}

/-! ### The corners -/

section

variable {M : MeshOK κ K N x Y} {r : ℝ} {P : Dart N x Y → ℝ²} {m s : Dart N x Y → ℝ}
  {Λ H U : ℝ} {h₀ e : Dart N x Y} {g' : ℝ² → ℝ} {v' : ℝ² → ℝ²}
  {n : ℕ} {Rk Rc : ℝ} {G' : ℕ → Pc.Th × ℝ² → ℝ} {W' : ℕ → Pc.Th × ℝ² → ℝ²} {z : Jn.ZS}
  (St : StripAt M F V g A r P m s Λ H U h₀ e g' v' n Rk G' W' z)
  (h1 : 1 / 2 ≤ z.1) (h2 : ‖z.2.1‖ = 1) (h3 : ‖z.2.2.2‖ ≤ 1 / 2)
  (hR : 2 * n + 1 + 4 * (Rc + 1) < Rk) {X : ℝ²} (hX : ‖X‖ < Rc + 1) {h' : Dart N x Y}

include St h1 h2 h3 hR hX

lemma StripAt.first (hl : ⟪(Jn.rl n 0 z).1, X⟫ = (Jn.rl n 0 z).2)
    (hh : h'.ja K F V s = e.ja K F V s) :
    Jt.First (fun y ↦ Jn.gJ (G' 0) (z, y)) (fun y ↦ Jn.wJ (G' 0) (W' 0) (z, y))
    (sAff K F V g r P s Λ H U h₀ h').g (sAff K F V g r P s Λ H U h₀ h').v X := by
  obtain ⟨hz, b1⟩ := Jn.lJ_one_le h1 h2 h3 X
  have hn : (0 : ℝ) ≤ n := n.cast_nonneg
  have h4 := Jn.rl_spec (k := 0) hz hl
  rw [Jt.kn_zero, zero_sub] at h4
  refine St.left _ ?_ rfl X h4 h' hh
  refine (vec_norm_le _).trans_lt ?_
  change |-(2 * (n : ℝ) + 1)| + |Jn.lJ (z, X) 1| < Rk
  rw [abs_neg, abs_of_nonneg (by positivity)]
  linarith

lemma StripAt.last
    (hl : ⟪(Jn.rl n (2 * (2 * n + 1) + 1) z).1, X⟫ = (Jn.rl n (2 * (2 * n + 1) + 1) z).2)
    (hh : h'.ja K F V s = e.nxt.ja K F V s) : Jt.First (fun y ↦ Jn.gJ (G' (2 * (2 * n + 1))) (z, y))
    (fun y ↦ Jn.wJ (G' (2 * (2 * n + 1))) (W' (2 * (2 * n + 1))) (z, y))
    (sAff K F V g r P s Λ H U h₀ h').g (sAff K F V g r P s Λ H U h₀ h').v X := by
  obtain ⟨hz, b1⟩ := Jn.lJ_one_le h1 h2 h3 X
  have hn : (0 : ℝ) ≤ n := n.cast_nonneg
  have h4 := Jn.rl_spec (k := 2 * (2 * n + 1) + 1) hz hl
  have e1 : ((2 * (2 * n + 1) : ℕ) : ℝ) - (2 * n + 1) = 2 * n + 1 := by push_cast; ring
  rw [Jt.kn_last, e1, Nat.add_sub_cancel] at h4
  refine St.right _ ?_ rfl X _ rfl h4 h' hh
  refine (vec_norm_le _).trans_lt ?_
  change |2 * (n : ℝ) + 1| + |Jn.lJ (z, X) 1| < Rk
  rw [abs_of_nonneg (by positivity)]
  linarith

end

/-- **[CM], Lemma 7.1, (H1) at the corners.** The strips of adjacent sides agree to first order,
since both continue the pair of the site. -/
theorem mesh_match (M : MeshOK κ K N x Y) {r C δ : ℝ} {P : Dart N x Y → ℝ²} {m s : Dart N x Y → ℝ}
    (Ju : Junctions M F V G g r (C * (δ + a₀)) P m s) {Λ H U : ℝ} {h₀ : Dart N x Y}
    {b : Fin 3 → Bool} {n : Fin 3 → ℕ} {g' : Fin 3 → ℝ² → ℝ} {v' : Fin 3 → ℝ² → ℝ²} {Rk Rc : ℝ}
    {G' : ℕ → ℕ → Pc.Th × ℝ² → ℝ} {W' : ℕ → ℕ → Pc.Th × ℝ² → ℝ²} {z : Fin 3 → Jn.ZS}
    (St : ∀ i, StripAt M F V g A r P m s Λ H U h₀ (side M h₀ b i) (g' i) (v' i) (n i) Rk (G' (n i))
    (W' (n i)) (z i)) (hz : ∀ i, 1 / 2 ≤ (z i).1 ∧ ‖(z i).2.1‖ = 1 ∧ ‖(z i).2.2.2‖ ≤ 1 / 2)
    (hR : ∀ i, 2 * n i + 1 + 4 * (Rc + 1) < Rk) (hC : Jt.Corners Rc (Jt.nM n) (Jt.LJ n b) z) :
    Jt.Match (Jt.nM n) (Jt.GJ n b G') (Jt.WJ n b G' W') (Jt.LJ n b) z := by
  -- the first and the last piece of a side
  have start : ∀ i X, ‖X‖ < Rc + 1 → ⟪(Jt.LJ n b i 0 z).1, X⟫ = (Jt.LJ n b i 0 z).2 →
      Jt.First (fun y ↦ Jt.GJ n b G' i 0 (z, y)) (fun y ↦ Jt.WJ n b G' W' i 0 (z, y))
      (sAff K F V g r P s Λ H U h₀ (tr3 h₀ i)).g (sAff K F V g r P s Λ H U h₀ (tr3 h₀ i)).v X :=
    fun i X hX hl ↦ by
    obtain ⟨z1, z2, z3⟩ := hz i
    have St := St i
    unfold Jt.GJ Jt.WJ
    unfold Jt.LJ at hl
    unfold side at St
    cases hb : b i
    · rw [hb, Bool.cond_false] at St hl
      simp only [Bool.cond_false, Nat.sub_zero]
      refine St.last z1 z2 z3 (hR i) hX ?_ (op_sites M Ju (tr3 h₀ i)).2.1.symm
      simpa using hl
    · rw [hb, Bool.cond_true] at St hl
      simp only [Bool.cond_true]
      exact St.first z1 z2 z3 (hR i) hX hl rfl
  have stop : ∀ i X, ‖X‖ < Rc + 1 → ⟪(Jt.LJ n b i (Jt.nM n i + 1) z).1, X⟫ =
      (Jt.LJ n b i (Jt.nM n i + 1) z).2 → Jt.First (fun y ↦ Jt.GJ n b G' i (Jt.nM n i) (z, y))
      (fun y ↦ Jt.WJ n b G' W' i (Jt.nM n i) (z, y)) (sAff K F V g r P s Λ H U h₀ (tr3 h₀ i).nxt).g
      (sAff K F V g r P s Λ H U h₀ (tr3 h₀ i).nxt).v X := fun i X hX hl ↦ by
    obtain ⟨z1, z2, z3⟩ := hz i
    have St := St i
    unfold Jt.GJ Jt.WJ
    unfold Jt.LJ at hl
    unfold side at St
    rw [Jt.nM] at hl ⊢
    cases hb : b i
    · rw [hb, Bool.cond_false] at St hl
      simp only [Bool.cond_false, Nat.sub_self]
      refine St.first z1 z2 z3 (hR i) hX ?_ (op_sites M Ju (tr3 h₀ i)).1.symm
      simpa using hl
    · rw [hb, Bool.cond_true] at St hl
      simp only [Bool.cond_true]
      exact St.last z1 z2 z3 (hR i) hX hl rfl
  intro i X
  obtain ⟨c1, c2, c3⟩ := hC i
  have f1 := start i X c1 c2
  have f2 := stop (i + 2) X c1 c3
  have e1 : (tr3 h₀ (i + 2)).nxt = tr3 h₀ i := by rw [← tr3_succ]; congr 1; fin_cases i <;> rfl
  rw [e1] at f2
  exact f1.trans f2.symm

/-! ### The junctions -/

/-- The pair `(g', v')` is a strip of the edge `e`, on the side `ν`, with `2 n + 1` teeth. This
includes the artificial edges, for which `dd = 0`. -/
def HasSided (M : MeshOK κ K N x Y) (F : ℝ² → ℝ) (V : ℝ² → ℝ²)
    (g : Fc R.β R.A a₀ → ℝ²) (r : ℝ) (m s : Dart N x Y → ℝ) (K₀ ζ : ℝ) (n : ℕ)
    (Yk Cs : ℝ) (e : Dart N x Y) (ν : ℝ) (g' : ℝ² → ℝ) (v' : ℝ² → ℝ²) : Prop :=
  let E := nums M F V g r m s e
  ∃ (P' : Six.Par) (F' : ℝ² → ℝ) (V' : ℝ² → ℝ²) (Φ' : ℝ² ≃ₜ ℝ²),
  Sided n Yk (dd M g r e) ν (Unit.w K₀ n (E.b 0)) (Unit.l K₀ (E.b 0)) (E.p 0) (E.p 1) E.ω (E.b 0)
  (E.b 1) E.c ζ Cs P' F' V' Φ' g' v'

/-- The statement of Lemma 7.1 for the mesh, with a constant `T`. -/
def JunctionT (κ K B C Rc d₀ d₁ : ℝ) (N₀ : ℕ) (Yk : ℝ) (Cs : ℕ → ℝ) (Rk : ℝ)
    (G' : ℕ → ℕ → Pc.Th × ℝ² → ℝ) (W' : ℕ → ℕ → Pc.Th × ℝ² → ℝ²) (T : ℝ≥0) : Prop :=
  ∀ (δ Cδ a₀ K₀ r Λ H U : ℝ) (F : ℝ² → ℝ) (V : ℝ² → ℝ²) (R : Region) (N : ℕ) (x : Key × ℕ → ℝ)
    (Y : Coord R.β R.A a₀) (G : ℝ² → ℝ) (Z : ℝ² → ℝ²) (g : Fc R.β R.A a₀ → ℝ²)
    (A : Fc R.β R.A a₀ → ℝ² →L[ℝ] ℝ²) (M : MeshOK κ K N x Y) (P : Dart N x Y → ℝ²)
    (m s : Dart N x Y → ℝ), Good δ Cδ a₀ F V R → ScalarOK B a₀ F R Y G g → (∀ q, ∀ z ∈ tri (Y.S q),
    Z z = V (Y.S q 0) + A q (z - Y.S q 0)) → (∀ q d, ⟪A q d, d⟫ = ⟪g q, d⟫ ^ 2) → 0 ≤ r → r < 1 →
    Junctions M F V G g r (C * (δ + a₀)) P m s → T * (δ + a₀) ≤ 1 → T * (6 * K₀ * (1 - r ^ 2)) ≤ 1 →
    ∀ h₀ : Dart N x Y, JUnits K₀ (1 - r ^ 2) (R.β h₀.s₁) (K * h₀.len) Λ H U → ∀ (b : Fin 3 → Bool)
    (n : Fin 3 → ℕ), (∀ i, n i ≤ N₀ ∧ Teeth d₀ d₁ (side M h₀ b i) (n i)) → ∀ (g' : Fin 3 → ℝ² → ℝ)
    (v' : Fin 3 → ℝ² → ℝ²), (∀ i, HasSided M F V g r m s K₀ (2 * (c₅ κ K B C * (δ + a₀))) (n i) Yk
    (Cs (n i)) (side M h₀ b i) (bif b i then 1 else -1) (g' i) (v' i)) →
    let c := ch K d₀ h₀
    ∃ ϑ : Fin 3 → Jn.P, (∀ i, ‖ϑ i‖ ≤ T * (δ + a₀)) ∧
      let z := Jt.zz b (Jt.yT (cor h₀) h₀.z (K * h₀.len) c n) ϑ
      (∀ i, StripAt M F V g A r P m s (Λ * c) (H * c) (U * c) h₀
      (side M h₀ b i) (g' i) (v' i) (n i) Rk (G' (n i)) (W' (n i)) (z i)) ∧
      (∀ i, StripPos M F V g r P m s (Λ * c) h₀ (side M h₀ b i) (bif b i then 1 else -1)
      (Unit.w K₀ (n i) ((nums M F V g r m s (side M h₀ b i)).b 0)) Yk (n i) Rk (z i)) ∧
      (∀ i, 1 / 2 ≤ (z i).1 ∧ ‖(z i).2.1‖ = 1 ∧ ‖(z i).2.2.2‖ ≤ 1 / 2) ∧
      (∀ i, 2 * n i + 1 + 4 * (Rc + 1) < Rk) ∧ Jt.Corners Rc (Jt.nM n) (Jt.LJ n b) z ∧
      Jt.Shape (gA κ K) (Jt.nM n) (Jt.LJ n b) z ∧ ∃ (Gf : ℝ² → ℝ) (Vf : ℝ² → ℝ²),
      Jt.Filled (T : ℝ)⁻¹ (T : ℝ)⁻¹ T T T (Jt.nM n) (Jt.cQ (Jt.nM n) (Jt.LJ n b) z)
      (Jt.ct (Jt.nM n) (Jt.LJ n b) z) (Jt.cσ (Jt.nM n) (Jt.LJ n b) z)
      (fun i k X ↦ Jt.GJ n b G' i k (z, X)) (fun i k X ↦ Jt.WJ n b G' W' i k (z, X)) Gf Vf

/-- **[CM], Lemma 7.1, for the mesh.** The constants are chosen in this order: the size `d₀` of the
teeth, which bounds their number; the width `Yk` of the strips; the constant `T`. -/
theorem mesh_junction {κ K B C : ℝ} (hκ : 0 < κ) (hK : 1 ≤ K) (hB : 1 ≤ B) (hC : 0 < C) (Ym : ℝ) :
    ∃ d₀ d₁ Yk : ℝ, 0 < d₀ ∧ 0 < d₁ ∧ d₁ ≤ 1 ∧ 2 * K * B * d₀ ≤ κ * d₁ ∧ 0 < Yk ∧ Ym < Yk ∧
    ∀ Cs : ℕ → ℝ, (∀ n, 0 < Cs n) → ∃ (Rk : ℝ) (ρ r' : ℕ → ℕ → ℝ) (G' : ℕ → ℕ → Pc.Th × ℝ² → ℝ)
    (W' : ℕ → ℕ → Pc.Th × ℝ² → ℝ²), Jt.Pieces ⌈K / d₀⌉₊ Rk ρ r' G' W' ∧
    ∃ T : ℝ≥0, 1 ≤ T ∧ JunctionT κ K B C (2 * K / d₀) d₀ d₁ ⌈K / d₀⌉₊ Yk Cs Rk G' W' T := by
  have hgA : 0 < gA κ K := by rw [gA]; positivity
  obtain ⟨ε, hε, HJ⟩ := Jt.junction_uniform hgA
  obtain ⟨d₁, hd₁⟩ : ∃ d₁, d₁ = min 1 ε / 6 := ⟨_, rfl⟩
  have d10 : 0 < d₁ := by rw [hd₁]; positivity
  have d11 : 6 * d₁ ≤ min 1 ε := by rw [hd₁]; linarith
  have d12 : d₁ ≤ 1 := by linarith [min_le_left 1 ε]
  obtain ⟨d₀, hd₀⟩ : ∃ d₀, d₀ = κ * d₁ / (2 * K * B) := ⟨_, rfl⟩
  have d00 : 0 < d₀ := by rw [hd₀]; positivity
  have d01 : 2 * K * B * d₀ ≤ κ * d₁ := by rw [hd₀, mul_div_cancel₀ _ (by positivity)]
  obtain ⟨N₀, hN₀⟩ : ∃ N₀, N₀ = ⌈K / d₀⌉₊ := ⟨_, rfl⟩
  -- the width of the strips
  have evY : ∀ᶠ Yk : ℝ in atTop, ∀ n ∈ Iic N₀, ∀ (Cs Rk S₁ : ℝ), 0 < Cs → 0 < Rk → 1 ≤ S₁ →
      ∀ (ρ r' : ℕ → ℝ) (G' : ℕ → Pc.Th × ℝ² → ℝ) (W' : ℕ → Pc.Th × ℝ² → ℝ²), (∀ k ≤ 2 * (2 * n + 1),
      Pc.IsPiece (-(2 * n + 1)) (Jn.bk n k) (Jp.cc k) (chain n) (closedBall 0 Rk) (ρ k)
      (r' k) (G' k) (W' k)) → ∀ᶠ T : ℝ in atTop, StripT κ K B C n Yk Cs Rk S₁ G' W' T :=
    (eventually_all_finite (finite_Iic _)).2 fun n _ ↦ by
    obtain ⟨Y₀, -, h⟩ := strip_mesh n hκ hK hB hC
    filter_upwards [eventually_ge_atTop Y₀] with Yk hYk Cs Rk S₁ using h Yk Cs Rk S₁ hYk
  obtain ⟨Yk, ⟨HY, hYk⟩, hYm⟩ :=
    ((evY.and (eventually_gt_atTop 0)).and (eventually_gt_atTop Ym)).exists
  refine ⟨d₀, d₁, Yk, d00, d10, d12, d01, hYk, hYm, fun Cs hCs ↦ ?_⟩
  rw [← hN₀]
  obtain ⟨Rc, hRc⟩ : ∃ Rc, Rc = 2 * K / d₀ := ⟨_, rfl⟩
  have Rc0 : 0 < Rc := by rw [hRc]; positivity
  obtain ⟨Rk, hRk⟩ :
      ∃ Rk, Rk = 2 * (Rc + 4 * (2 * N₀ + 1) + 5) + 2 * N₀ + 4 + 4 * (Rc + 1) := ⟨_, rfl⟩
  have hN0 : (0 : ℝ) ≤ N₀ := N₀.cast_nonneg
  obtain ⟨ρ, r', G', W', hP⟩ := Jt.exists_pieces N₀ Rk
  refine ⟨Rk, ρ, r', G', W', hP, ?_⟩
  obtain ⟨T₁, hT₁, HJ⟩ := HJ N₀ Rc Rk ρ r' G' W' hP (by rw [hRk]; linarith)
  obtain ⟨S₁, hS₁⟩ : ∃ S₁, S₁ = max 1 (K / d₀) := ⟨_, rfl⟩
  have evT : ∀ᶠ T : ℝ in atTop, ∀ n ∈ Iic N₀, StripT κ K B C n Yk (Cs n) Rk S₁ (G' n) (W' n) T :=
    (eventually_all_finite (finite_Iic _)).2
      fun n hn ↦ HY n hn (Cs n) Rk S₁ (hCs n) (by rw [hRk]; positivity)
      (by rw [hS₁]; exact le_max_left _ _) (ρ n) (r' n) (G' n) (W' n) (hP n hn)
  obtain ⟨T₂, HT, hT₂⟩ := (evT.and (eventually_ge_atTop 1)).exists
  have T10 : (1 : ℝ) ≤ T₁ := by exact_mod_cast hT₁
  obtain ⟨T, hT⟩ : ∃ T : ℝ, T = 2 * T₂ * T₁ + K / d₁ := ⟨_, rfl⟩
  have q1 : 0 < K / d₁ := by positivity
  have q2 : 2 * T₂ ≤ T := by rw [hT]; nlinarith
  have q3 : T₁ ≤ T := by rw [hT]; nlinarith
  have q4 : T₂ * T₁ ≤ T := by rw [hT]; nlinarith
  have q5 : K / d₁ ≤ T := by rw [hT]; nlinarith
  have q6 : T₂ ≤ T := by linarith
  have T0 : 0 < T := by linarith
  have eT : ((T.toNNReal : ℝ≥0) : ℝ) = T := Real.coe_toNNReal _ T0.le
  refine ⟨T.toNNReal, by rw [← NNReal.coe_le_coe, eT, NNReal.coe_one]; linarith, ?_⟩
  intro δ Cδ a₀ K₀ r Λ H U F V R N x Y G Z g A M P m s hG S hZ hA hr0 hr1 Ju hTε hTK h₀ hJ b n hn g'
    v' hSt c
  rw [eT] at hTε hTK
  obtain ⟨p0, -⟩ := sum_pos hG S M
  have hδ := hG.δ_nonneg
  have ha := hG.a_pos
  have εT : ∀ q, 0 ≤ q → q ≤ T → q * (δ + a₀) ≤ 1 :=
    fun q _ hq ↦ (mul_le_mul_of_nonneg_right hq p0.le).trans hTε
  have hKa : K * a₀ ≤ d₁ := by
    have h1 := εT _ q1.le q5
    rw [div_mul_eq_mul_div, div_le_one d10] at h1
    refine le_trans ?_ h1
    gcongr
    linarith
  have ref := refOK_mesh (M := M) hG S d00 d12 (le_refl (6 * d₁)) (d11.trans (min_le_left _ _)) hKa
      h₀ (fun i ↦ (hn i).2)
  have ref' : Jt.RefOK (gA κ K) Rc ε n (Jt.yT (cor h₀) h₀.z (K * h₀.len) c n) :=
    { ref with
      ratio := fun i ↦ (ref.ratio i).trans (d11.trans (min_le_right _ _))
      nA := fun i ↦ hRc ▸ ref.nA i
      nP := fun i ↦ hRc ▸ ref.nP i }
  obtain ⟨l0, l1, -⟩ := lu_spec hG M S h₀
  have hl := h₀.len_pos
  have hc : 0 < c := by
    change 0 < ch K d₀ h₀
    rw [ch]
    positivity
  have hcS : max 1 c⁻¹ ≤ S₁ := by
    rw [hS₁]
    refine max_le_max le_rfl ?_
    change (ch K d₀ h₀)⁻¹ ≤ _
    rw [ch, inv_div, div_le_div_iff₀ (by positivity) d00]
    calc K * h₀.len * d₀ ≤ K * h₀.lu * d₀ := by gcongr
      _ = _ := by ring
  have hK0 : 0 ≤ 6 * K₀ * (1 - r ^ 2) := by
    have := hJ.one_le
    have := hJ.τ_pos
    positivity
  have key : ∀ i, ∃ ϑ : Jn.P, ‖ϑ‖ ≤ T₂ * (δ + a₀) ∧ StripAt M F V g A r P m s (Λ * c)
      (H * c) (U * c) h₀ (side M h₀ b i) (g' i) (v' i) (n i) Rk (G' (n i)) (W' (n i))
      (zM K (n i) c h₀ (side M h₀ b i) ϑ) ∧ StripPos M F V g r P m s (Λ * c) h₀ (side M h₀ b i)
      (bif b i then 1 else -1) (Unit.w K₀ (n i) ((nums M F V g r m s (side M h₀ b i)).b 0)) Yk (n i)
      Rk (zM K (n i) c h₀ (side M h₀ b i) ϑ) := fun i ↦ by
    obtain ⟨P', F', V', Φ', e3⟩ := hSt i
    exact HT (n i) (hn i).1 δ Cδ a₀ K₀ r Λ H U F V R N x Y G Z g A M P m s hG S hZ hA hr0
      hr1 Ju (εT _ (by linarith) q6) ((mul_le_mul_of_nonneg_right q6 hK0).trans hTK) h₀ _ _ _
      (side_spec M h₀ b i) (tr3_tri h₀ i) hJ c hc hcS P' F' V' Φ' (g' i) (v' i) e3
  choose ϑ k1 k2 k2' using key
  simp only [zM_eq] at k2 k2'
  refine ⟨ϑ, fun i ↦ (k1 i).trans (by rw [eT]; gcongr), k2, k2', ?_⟩
  have k3 : ∀ i, ‖ϑ i‖ ≤ (T₁ : ℝ)⁻¹ := fun i ↦ by
    refine (k1 i).trans ?_
    rw [le_inv_comm₀ (by positivity) (by linarith), ← one_div, le_div_iff₀ (by positivity)]
    calc _ = T₂ * T₁ * (δ + a₀) := by ring
      _ ≤ 1 := εT _ (by positivity) q4
  have k4 : ∀ i, ‖ϑ i‖ ≤ 1 / 2 := fun i ↦ by
    have := εT _ (by linarith) q2
    linarith [k1 i]
  have k5 : ∀ i, 1 / 2 ≤ (Jt.zz b (Jt.yT (cor h₀) h₀.z (K * h₀.len) c n) ϑ
      i).1 ∧ ‖(Jt.zz b (Jt.yT (cor h₀) h₀.z (K * h₀.len) c n) ϑ i).2.1‖ = 1 ∧
      ‖(Jt.zz b (Jt.yT (cor h₀) h₀.z (K * h₀.len) c n) ϑ i).2.2.2‖ ≤ 1 / 2 := fun i ↦ by
    refine ⟨ref'.a_ge i, ?_, k4 i⟩
    have := ref'.tri.nt i
    simp only [Jt.zz]
    cases b i
    · rw [Bool.cond_false, norm_neg]
      exact this
    · exact this
  have k6 : ∀ i, 2 * n i + 1 + 4 * (Rc + 1) < Rk := fun i ↦ by
    have h1 : ((n i : ℕ) : ℝ) ≤ N₀ := by exact_mod_cast (hn i).1
    rw [hRk]
    linarith
  obtain ⟨kC, kS, Gf, Vf, Fi⟩ := HJ n b (fun i ↦ (hn i).1) _ ref' ϑ k3 (mesh_match M Ju k2 k5 k6)
  rw [hRc] at k6 kC
  refine ⟨k5, k6, kC, kS, Gf, Vf, ?_⟩
  have T11 : (0 : ℝ) < T₁ := by linarith
  have hi : T⁻¹ ≤ (T₁ : ℝ)⁻¹ := by gcongr
  rw [eT]
  exact Fi.mono (inv_pos.2 T0) hi hi q3 q3 (by rw [← NNReal.coe_le_coe, eT]; exact q3)

end Dyadic.Dart

end Confinement
