/-
Copyright (c) 2026 Sergio Conti, Francesco Maggi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sergio Conti, Francesco Maggi
-/
import Confinement.Junction.Fill
import Confinement.Junction.Chain
import Confinement.Junction.Reverse

/-!
# The junctions, with uniform constants

[CM], Lemma 7.1: the reference triangles with bounded angles and with a bounded number of teeth form
a compact family. Therefore the constants in `junction_local` are uniform, and so is the size of the
admissible perturbations.
-/

open Set Metric Filter Topology
open scoped RealInnerProductSpace ContDiff NNReal

namespace Confinement

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)

open GFrame (J inner_two)
open Jn (ZS gJ wJ rl)

namespace Jt

lemma Filled.mono {s c C K : ℝ} {L : ℝ≥0} {M : Fin 3 → ℕ} {Q t : Fin 3 → ℝ²}
    {σ : Fin 3 → ℕ → ℝ} {G : Fin 3 → ℕ → ℝ² → ℝ} {W : Fin 3 → ℕ → ℝ² → ℝ²} {Gf : ℝ² → ℝ}
    {Vf : ℝ² → ℝ²} (F : Filled s c C K L M Q t σ G W Gf Vf) {s' c' C' K' : ℝ} {L' : ℝ≥0}
    (h0 : 0 < s') (h1 : s' ≤ s) (h2 : c' ≤ c) (h3 : C ≤ C') (h4 : K ≤ K')
    (h5 : L ≤ L') : Filled s' c' C' K' L' M Q t σ G W Gf Vf := by
  refine ⟨F.lipG.weaken h5, F.lipV.weaken h5, F.val, fun i k hk X hX a1 a2 a3 ↦ ?_,
    F.diff, fun X hX Y hY ↦ ?_, ?_⟩
  · have hp : 0 < ht Q t i X := hX i
    have b : ∀ d, ht Q t i X < s' * d → ht Q t i X < s * d := fun d h ↦ by
      have : 0 < d := pos_of_mul_pos_right (hp.trans h) h0.le
      exact h.trans_le (by gcongr)
    obtain ⟨e1, e2⟩ := F.near i k hk X hX (b _ a1) (b _ a2) (a3.trans_le h1)
    exact ⟨e1.trans (by gcongr), e2.trans (by gcongr)⟩
  · exact (F.grad X hX Y hY).trans (by gcongr)
  · filter_upwards [F.two] with X h hX d
    obtain ⟨e1, e2⟩ := h hX d
    exact ⟨le_trans (by gcongr) e1, e2.trans (by gcongr)⟩

/-- The data of a side of the reference: half width of a tooth, tangent, value of the vector and
position of the first corner. -/
abbrev YS : Type := ℝ × ℝ² × ℝ² × ℝ²

/-- The reference triangles, with half teeth close to one, almost equal on the three sides. The
origin is the center of the circumscribed circle. -/
structure RefOK (g R ε : ℝ) (n : Fin 3 → ℕ) (y : Fin 3 → YS) : Prop where
  tri : TriG g (fun i ↦ (y i).2.2.2) (fun i ↦ (y i).2.1) fun i ↦ 2 * (2 * n i + 1) * (y i).1
  a_ge : ∀ i, 1 / 2 ≤ (y i).1
  a_le : ∀ i, (y i).1 ≤ 2
  ratio : ∀ i, |(y i).1 - (y (i + 1)).1| ≤ ε
  val : ∀ i, (y (i + 1)).2.2.1 = (y i).2.2.1 + ((y i).1 * (2 * (2 * n i + 1) / 12)) • (y i).2.1
  mid : ∀ i, ⟪(y i).2.1, (y i).2.2.2⟫ = -((2 * n i + 1) * (y i).1)
  nA : ∀ i, ‖(y i).2.2.1‖ ≤ R
  nP : ∀ i, ‖(y i).2.2.2‖ ≤ R

lemma RefOK.isCompact {g : ℝ} (hg : 0 < g) (R ε : ℝ)
    (n : Fin 3 → ℕ) : IsCompact {y | RefOK g R ε n y} := by
  have e : {y | RefOK g R ε n y} = {y : Fin 3 → YS | (∀ i, ‖(y i).2.1‖ = 1) ∧
      (∀ i, (y (i + 1)).2.2.2 = (y i).2.2.2 + (2 * (2 * n i + 1) * (y i).1) • (y i).2.1) ∧
      (∀ i, g ≤ (y i).2.1 0 * (y (i + 1)).2.1 1 - (y i).2.1 1 * (y (i + 1)).2.1 0) ∧
      (∀ i, 1 / 2 ≤ (y i).1) ∧ (∀ i, (y i).1 ≤ 2) ∧ (∀ i, |(y i).1 - (y (i + 1)).1| ≤ ε) ∧
      (∀ i, (y (i + 1)).2.2.1 = (y i).2.2.1 + ((y i).1 * (2 * (2 * n i + 1) / 12)) • (y i).2.1) ∧
      (∀ i, ⟪(y i).2.1, (y i).2.2.2⟫ = -((2 * n i + 1) * (y i).1)) ∧ (∀ i, ‖(y i).2.2.1‖ ≤ R) ∧
      ∀ i, ‖(y i).2.2.2‖ ≤ R} := by
    ext y
    refine ⟨fun h ↦ ⟨h.tri.nt, h.tri.step, h.tri.turn, h.a_ge, h.a_le, h.ratio,
      h.val, h.mid, h.nA, h.nP⟩, fun ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩ ↦
      ⟨⟨hg, h1, fun i ↦ ?_, h2, h3⟩, h4, h5, h6, h7, h8, h9, h10⟩⟩
    have := h4 i
    have h0 : (0 : ℝ) < (y i).1 := by linarith
    positivity
  refine Metric.isCompact_of_isClosed_isBounded ?_ ?_
  · rw [e]
    simp only [ofPred_and, ofPred_forall]
    refine IsClosed.inter (isClosed_iInter fun i ↦ isClosed_eq (by fun_prop) (by fun_prop)) <|
      IsClosed.inter (isClosed_iInter fun i ↦ isClosed_eq (by fun_prop) (by fun_prop)) <|
      IsClosed.inter (isClosed_iInter fun i ↦ isClosed_le (by fun_prop) (by fun_prop)) <|
      IsClosed.inter (isClosed_iInter fun i ↦ isClosed_le (by fun_prop) (by fun_prop)) <|
      IsClosed.inter (isClosed_iInter fun i ↦ isClosed_le (by fun_prop) (by fun_prop)) <|
      IsClosed.inter (isClosed_iInter fun i ↦ isClosed_le (by fun_prop) (by fun_prop)) <|
      IsClosed.inter (isClosed_iInter fun i ↦ isClosed_eq (by fun_prop) (by fun_prop)) <|
      IsClosed.inter (isClosed_iInter fun i ↦ isClosed_eq (by fun_prop) (by fun_prop)) <|
      IsClosed.inter (isClosed_iInter fun i ↦ isClosed_le (by fun_prop) (by fun_prop))
      (isClosed_iInter fun i ↦ isClosed_le (by fun_prop) (by fun_prop))
  · refine (isBounded_closedBall (x := (0 : Fin 3 → YS)) (r := max R 2)).subset
        fun y (h : RefOK g R ε n y) ↦ ?_
    rw [mem_closedBall_zero_iff, pi_norm_le_iff_of_nonneg (by positivity)]
    intro i
    have h1 := h.a_ge i
    have h2 := h.a_le i
    have h3 := h.tri.nt i
    simp only [Prod.norm_def, sup_le_iff]
    refine ⟨?_, ?_, (h.nA i).trans (le_max_left _ _), (h.nP i).trans (le_max_left _ _)⟩
    · rw [Real.norm_of_nonneg (by linarith)]
      exact h2.trans (le_max_right _ _)
    · rw [h3]
      exact le_trans (by norm_num) (le_max_right _ _)

/-! ### The strips on the three sides -/

/-- The parameters of the three strips. If `b i` is false, then the strip is oriented in the
opposite direction. -/
def zz (b : Fin 3 → Bool) (y : Fin 3 → YS) (ϑ : Fin 3 → Jn.P) : Fin 3 → ZS := fun i ↦ ((y i).1,
    bif b i then (y i).2.1 else -(y i).2.1, bif b i then (y i).2.2.1 else (y (i + 1)).2.2.1, ϑ i)

variable (n : Fin 3 → ℕ) (b : Fin 3 → Bool) (G' : ℕ → ℕ → Pc.Th × ℝ² → ℝ)
  (W' : ℕ → ℕ → Pc.Th × ℝ² → ℝ²)

noncomputable def GJ (i : Fin 3) (k : ℕ) (x : (Fin 3 → ZS) × ℝ²) : ℝ :=
  gJ (G' (n i) (bif b i then k else 2 * (2 * n i + 1) - k)) (x.1 i, x.2)
noncomputable def WJ (i : Fin 3) (k : ℕ) (x : (Fin 3 → ZS) × ℝ²) : ℝ² :=
  wJ (G' (n i) (bif b i then k else 2 * (2 * n i + 1) - k))
    (W' (n i) (bif b i then k else 2 * (2 * n i + 1) - k)) (x.1 i, x.2)
noncomputable def LJ (i : Fin 3) (k : ℕ) (z : Fin 3 → ZS) : ℝ² × ℝ :=
  bif b i then rl (n i) k (z i) else -rl (n i) (2 * (2 * n i + 1) + 1 - k) (z i)

lemma zz_cont : Continuous fun p : (Fin 3 → YS) × (Fin 3 → Jn.P) ↦ zz b p.1 p.2 := by
  refine continuous_pi fun i ↦ ?_
  unfold zz
  cases b i
  · simp only [Bool.cond_false]
    fun_prop
  · simp only [Bool.cond_true]
    fun_prop

variable {n G' W'} {g R ε Rk : ℝ} {N : ℕ} {ρ r' : ℕ → ℕ → ℝ} {y : Fin 3 → YS}

/-- The pieces of the strips, constructed in Section 6, for at most `2 N + 1` teeth. -/
def Pieces (N : ℕ) (Rk : ℝ) (ρ r' : ℕ → ℕ → ℝ)
    (G' : ℕ → ℕ → Pc.Th × ℝ² → ℝ) (W' : ℕ → ℕ → Pc.Th × ℝ² → ℝ²) : Prop :=
  ∀ n ≤ N, ∀ k ≤ 2 * (2 * n + 1), Pc.IsPiece (-(2 * n + 1)) (Jn.bk n k) (Jp.cc k) (chain n)
    (closedBall 0 Rk) (ρ n k) (r' n k) (G' n k) (W' n k)

lemma exists_pieces (N : ℕ) (Rk : ℝ) : ∃ ρ r' G' W', Pieces N Rk ρ r' G' W' := by
  have h := fun n k : ℕ ↦ Pc.exists_piece (a := -(2 * n + 1)) (b := Jn.bk n k) (c := Jp.cc k)
      (chain_prof n).lb (isCompact_closedBall (0 : ℝ²) Rk)
  choose ρ r' G' W' h using h
  exact ⟨ρ, r', G', W', fun n _ k _ ↦ h n k⟩

lemma RefOK.fam (h : RefOK g R ε n y) (hP : Pieces N Rk ρ r' G' W') (hn : ∀ i, n i ≤ N) {r : ℝ}
    (hR : 2 * r + 2 * N + 4 ≤ Rk) (i : Fin 3) : Fam (n i) (y i).1 (y i).2.1 (y i).2.2.1 r (zz b y 0)
    (GJ n b G' i) (WJ n b G' W' i) (LJ n b i) := by
  have hN : ((n i : ℕ) : ℝ) ≤ N := by exact_mod_cast hn i
  have hR' : 2 * r + 2 * (n i : ℕ) + 4 ≤ Rk := by linarith
  obtain ⟨π, hπ⟩ : ∃ π : (Fin 3 → ZS) →L[ℝ] ZS, π = ContinuousLinearMap.proj i := ⟨_, rfl⟩
  have eπ : ∀ z, π z = z i := fun z ↦ by rw [hπ]; rfl
  unfold GJ WJ LJ
  cases hb : b i
  · have F := (Jn.strip_fam hR' (hP _ (hn i)) (h.a_ge i) (τ := -(y i).2.1) (A := (y (i + 1)).2.2.1)
        (by rw [norm_neg, h.tri.nt])).rev
    have e : ((y i).1, -(y i).2.1, (y (i + 1)).2.2.1, 0) = π (zz b y 0) := by rw [eπ, zz, hb]; rfl
    have e' :
        (y (i + 1)).2.2.1 + ((y i).1 * (2 * (2 * n i + 1) / 12)) • -(y i).2.1 = (y i).2.2.1 := by
      rw [h.val i]; module
    rw [e, e', neg_neg] at F
    have F' := F.pull π
    simp only [eπ] at F'
    simpa only [Bool.cond_false] using F'
  · have F :=
      Jn.strip_fam hR' (hP _ (hn i)) (h.a_ge i) (τ := (y i).2.1) (A := (y i).2.2.1) (h.tri.nt i)
    have e : ((y i).1, (y i).2.1, (y i).2.2.1, 0) = π (zz b y 0) := by rw [eπ, zz, hb]; rfl
    rw [e] at F
    have F' := F.pull π
    simp only [eπ] at F'
    simpa only [Bool.cond_true] using F'

lemma RefOK.setup (h : RefOK g R ε n y) (hε : ε ≤ g ^ 2 / 8) (hP : Pieces N Rk ρ r' G' W')
    (hn : ∀ i, n i ≤ N) (hR : 2 * (R + 4 * (2 * N + 1) + 5) + 2 * N + 4 ≤ Rk) :
    Setup g n (fun i ↦ (y i).1) (fun i ↦ (y i).2.2.1) (fun i ↦ (y i).2.2.2) (fun i ↦ (y i).2.1)
    (R + 4 * (2 * N + 1) + 5) (zz b y 0) (GJ n b G') (WJ n b G' W') (LJ n b) := by
  have g0 := h.tri.g_pos
  have cs : ∀ i, max (-⟪(y i).2.1, (y (i + 1)).2.1⟫) 0 ≤ 1 - g ^ 2 / 2 := fun i ↦ by
    have h1 := h.tri.turn i
    have n1 : (y i).2.1 0 ^ 2 + (y i).2.1 1 ^ 2 = 1 := by rw [← normSq, h.tri.nt i, one_pow]
    have n2 : (y (i + 1)).2.1 0 ^ 2 + (y (i + 1)).2.1 1 ^ 2 = 1 := by
      rw [← normSq, h.tri.nt (i + 1), one_pow]
    simp only [wd] at h1
    rw [inner_two]
    obtain ⟨p, hp⟩ :
        ∃ p, p = (y i).2.1 0 * (y (i + 1)).2.1 1 - (y i).2.1 1 * (y (i + 1)).2.1 0 := ⟨_, rfl⟩
    obtain ⟨q, hq⟩ :
        ∃ q, q = (y i).2.1 0 * (y (i + 1)).2.1 0 + (y i).2.1 1 * (y (i + 1)).2.1 1 := ⟨_, rfl⟩
    have h2 : p ^ 2 + q ^ 2 = 1 := by
      rw [hp, hq]
      linear_combination ((y (i + 1)).2.1 0 ^ 2 + (y (i + 1)).2.1 1 ^ 2) * n1 + n2
    rw [← hp] at h1
    rw [← hq]
    have h3 : g ^ 2 ≤ p ^ 2 := by gcongr
    refine max_le ?_ (by nlinarith [sq_nonneg q])
    nlinarith [sq_nonneg (q + 1)]
  have key : ∀ i, ∀ s t : ℝ, 1 / 2 ≤ s → |s - t| ≤ ε →
      s * max (-⟪(y i).2.1, (y (i + 1)).2.1⟫) 0 < t := fun i s t hs hst ↦ by
    have h1 := (abs_le.1 hst).2
    calc _ ≤ s * (1 - g ^ 2 / 2) := by gcongr; exact cs i
      _ < t := by nlinarith [pow_pos g0 2]
  refine ⟨⟨h.tri, fun i ↦ by linarith [h.a_ge i], h.val, fun i ↦ key i _ _ (h.a_ge i) (h.ratio i),
    fun i ↦ key i _ _ (h.a_ge (i + 1)) (by rw [abs_sub_comm]; exact h.ratio i)⟩, h.a_ge, h.a_le,
    h.mid, fun i ↦ ?_, h.fam b hP hn hR⟩
  have hN : ((n i : ℕ) : ℝ) ≤ N := by exact_mod_cast hn i
  have h1 : 2 * (2 * ((n i : ℕ) : ℝ) + 1) * (y i).1 ≤ 2 * (2 * N + 1) * 2 := by
    have := h.a_le i
    have := h.a_ge i
    gcongr
  linarith [h.nP i]

/-- The corners are bounded, and they belong to the outermost rulings of both sides. -/
def Corners (R : ℝ) (M : Fin 3 → ℕ) (l : Fin 3 → ℕ → (Fin 3 → ZS) → ℝ² × ℝ)
    (z : Fin 3 → ZS) : Prop := ∀ i, ‖cQ M l z i‖ < R + 1 ∧ ⟪(l i 0 z).1, cQ M l z i⟫ = (l i 0 z).2 ∧
    ⟪(l (i + 2) (M (i + 2) + 1) z).1, cQ M l z i⟫ = (l (i + 2) (M (i + 2) + 1) z).2

/-- **The shape of the junction**: a triangle with ordered knots on the sides. -/
def Shape (g : ℝ) (M : Fin 3 → ℕ) (l : Fin 3 → ℕ → (Fin 3 → ZS) → ℝ² × ℝ) (z : Fin 3 → ZS) : Prop :=
  TriG (g / 2) (cQ M l z) (ct M l z) (cl M l z) ∧ Cuts (1 / 8) (cl M l z) M (cσ M l z) ∧
    ∀ i, ∀ k ≤ M i + 1, 0 < ⟪(l i k z).1, ct M l z i⟫

/-- **[CM], Lemma 7.1.** The threshold for the ratio of the sizes of the teeth depends only on the
angles. The other constants depend also on the number of teeth. The pair is defined in the triangle
bounded by the outermost rulings of the strips, for all small perturbations of the reference. -/
theorem junction_uniform (hg : 0 < g) :
  ∃ ε : ℝ, 0 < ε ∧ ∀ (N : ℕ) (R Rk : ℝ) (ρ r' : ℕ → ℕ → ℝ) (G' : ℕ → ℕ → Pc.Th × ℝ² → ℝ)
  (W' : ℕ → ℕ → Pc.Th × ℝ² → ℝ²), Pieces N Rk ρ r' G' W' → 2 * (R + 4 * (2 * N + 1) + 5) + 2 * N +
  4 ≤ Rk → ∃ T : ℝ≥0, 1 ≤ T ∧ ∀ (n : Fin 3 → ℕ) (b : Fin 3 → Bool), (∀ i, n i ≤ N) →
  ∀ (y : Fin 3 → YS), RefOK g R ε n y → ∀ ϑ : Fin 3 → Jn.P, (∀ i, ‖ϑ i‖ ≤ (T : ℝ)⁻¹) →
      let z := zz b y ϑ
      (Corners R (nM n) (LJ n b) z → Match (nM n) (GJ n b G') (WJ n b G' W') (LJ n b) z) →
      Corners R (nM n) (LJ n b) z ∧ Shape g (nM n) (LJ n b) z ∧
      ∃ (Gf : ℝ² → ℝ) (Vf : ℝ² → ℝ²), Filled (T : ℝ)⁻¹ (T : ℝ)⁻¹ T T T (nM n)
      (cQ (nM n) (LJ n b) z) (ct (nM n) (LJ n b) z) (cσ (nM n) (LJ n b) z)
      (fun i k X ↦ GJ n b G' i k (z, X)) (fun i k X ↦ WJ n b G' W' i k (z, X)) Gf Vf := by
  obtain ⟨ε₀, hε₀, H⟩ := junction_local hg
  refine ⟨min (ε₀ / 4) (g ^ 2 / 8), by positivity, fun N R Rk ρ r' G' W' hP hR ↦ ?_⟩
  suffices h : ∀ᶠ T : ℝ≥0 in atTop, ∀ n ∈ Icc (0 : Fin 3 → ℕ) (fun _ ↦ N),
      ∀ b : Fin 3 → Bool, ∀ y ∈ {y | RefOK g R (min (ε₀ / 4) (g ^ 2 / 8)) n y}, ∀ ϑ : Fin 3 → Jn.P,
      (∀ i, ‖ϑ i‖ ≤ (T : ℝ)⁻¹) → (Corners R (nM n) (LJ n b) (zz b y ϑ) → Match (nM n)
      (GJ n b G') (WJ n b G' W') (LJ n b) (zz b y ϑ)) → Corners R (nM n) (LJ n b) (zz b y ϑ) ∧
      Shape g (nM n) (LJ n b) (zz b y ϑ) ∧ ∃ (Gf : ℝ² → ℝ) (Vf : ℝ² → ℝ²), Filled (T : ℝ)⁻¹
      (T : ℝ)⁻¹ T T T (nM n) (cQ (nM n) (LJ n b) (zz b y ϑ)) (ct (nM n) (LJ n b) (zz b y ϑ))
      (cσ (nM n) (LJ n b) (zz b y ϑ)) (fun i k X ↦ GJ n b G' i k (zz b y ϑ, X))
      (fun i k X ↦ WJ n b G' W' i k (zz b y ϑ, X)) Gf Vf by
    obtain ⟨T, h1, h2⟩ := (h.and (eventually_ge_atTop 1)).exists
    exact ⟨T, h2, fun n b hn y hy ϑ hϑ ↦ h1 n ⟨fun i ↦ Nat.zero_le _, hn⟩ b y hy ϑ hϑ⟩
  refine (eventually_all_finite (finite_Icc _ _)).2 fun n hn ↦ eventually_all.2 fun b ↦ ?_
  refine (RefOK.isCompact hg R _ n).induction_on (p :=
    fun S ↦ ∀ᶠ T : ℝ≥0 in atTop, ∀ y ∈ S, ∀ ϑ : Fin 3 → Jn.P, (∀ i, ‖ϑ i‖ ≤ (T : ℝ)⁻¹) →
      (Corners R (nM n) (LJ n b) (zz b y ϑ) → Match (nM n) (GJ n b G') (WJ n b G' W') (LJ n b)
      (zz b y ϑ)) → Corners R (nM n) (LJ n b) (zz b y ϑ) ∧ Shape g (nM n) (LJ n b) (zz b y ϑ) ∧
      ∃ (Gf : ℝ² → ℝ) (Vf : ℝ² → ℝ²), Filled (T : ℝ)⁻¹ (T : ℝ)⁻¹ T T T (nM n) (cQ (nM n)
      (LJ n b) (zz b y ϑ)) (ct (nM n) (LJ n b) (zz b y ϑ)) (cσ (nM n) (LJ n b) (zz b y ϑ))
      (fun i k X ↦ GJ n b G' i k (zz b y ϑ, X)) (fun i k X ↦ WJ n b G' W' i k (zz b y ϑ, X)) Gf Vf)
      (.of_forall fun _ _ h ↦ h.elim) (fun S S' h h' ↦ h'.mono fun T h' y hy ↦ h' y (h hy))
      (fun S S' h h' ↦ ?_) fun y₀ hy₀ ↦ ?_
  · filter_upwards [h, h'] with T h h' y hy
    exact hy.elim (h y) (h' y)
  have hy : RefOK g R (min (ε₀ / 4) (g ^ 2 / 8)) n y₀ := hy₀
  have S := hy.setup b (min_le_right _ _) hP hn.2 hR
  obtain ⟨s, c, C, K, L, hs, hc, hE⟩ := H _ _ _ _ _ _ _ _ _ _ _ S fun i ↦ by
    have h1 := hy.a_ge i
    have h2 := hy.a_ge (i + 1)
    have h3 := (hy.ratio i).trans (min_le_left _ _)
    have h4 : 1 / (y₀ i).1 - 1 / (y₀ (i + 1)).1 =
        ((y₀ (i + 1)).1 - (y₀ i).1) / ((y₀ i).1 * (y₀ (i + 1)).1) := by
      field_simp [show (y₀ i).1 ≠ 0 by linarith, show (y₀ (i + 1)).1 ≠ 0 by linarith]
    have h5 : (1 : ℝ) / 4 ≤ (y₀ i).1 * (y₀ (i + 1)).1 := by nlinarith
    rw [h4, abs_div, abs_sub_comm, abs_of_pos (by linarith : (0 : ℝ) < (y₀ i).1 * (y₀ (i + 1)).1),
      div_le_iff₀ (by linarith)]
    nlinarith
  have hC : ∀ᶠ z in 𝓝 (zz b y₀ 0), Corners R (nM n) (LJ n b) z := eventually_all.2 fun i ↦ by
    obtain ⟨q1, q2, q3, q4⟩ := cQ_at S.lines i
    have h1 : ‖cQ (nM n) (LJ n b) (zz b y₀ 0) i‖ < R + 1 := by
      rw [q2]
      linarith [hy.nP i]
    filter_upwards [q1.norm.eventually (gt_mem_nhds h1), q3.eventually_ne q4] with z h2 h3
    exact ⟨h2, cr_spec h3⟩
  have hc' : ContinuousAt (fun p : (Fin 3 → YS) × (Fin 3 → Jn.P) ↦ zz b p.1 p.2) (y₀, 0) :=
    (zz_cont b).continuousAt
  obtain ⟨δ, hδ, hE⟩ :=
    Metric.eventually_nhds_iff.1 (hc'.eventually ((hE.and hC).and (lines_tri S.lines)))
  refine ⟨ball y₀ δ, mem_nhdsWithin_of_mem_nhds (ball_mem_nhds _ hδ), ?_⟩
  have big : ∀ q : ℝ, ∀ᶠ T : ℝ≥0 in atTop, q ≤ T :=
    fun q ↦ (eventually_ge_atTop q.toNNReal).mono fun T hT ↦ Real.toNNReal_le_iff_le_coe.1 hT
  filter_upwards [big 1, big (2 / δ), big s⁻¹, big c⁻¹, big C, big K, eventually_ge_atTop L]
    with T b1 b2 b3 b4 b5 b6 b7 y hy ϑ hϑ hM
  have T0 : (0 : ℝ) < T := by linarith
  have hT : (T : ℝ)⁻¹ < δ := by
    rw [inv_lt_comm₀ T0 hδ]
    refine lt_of_lt_of_le ?_ b2
    rw [div_eq_mul_inv]
    linarith [inv_pos.2 hδ]
  have hd : dist (y, ϑ) (y₀, 0) < δ := by
    rw [Prod.dist_eq, max_lt_iff]
    refine ⟨hy, ?_⟩
    simp only
    rw [dist_zero_right, pi_norm_lt_iff hδ]
    exact fun i ↦ (hϑ i).trans_lt hT
  obtain ⟨⟨hE₁, hE₂⟩, t1, t2, t3, -⟩ := hE hd
  obtain ⟨Gf, Vf, F⟩ := hE₁ (hM hE₂)
  exact ⟨hE₂, ⟨t1, t2, t3⟩, Gf, Vf,
    F.mono (inv_pos.2 T0) ((inv_le_comm₀ T0 hs).2 b3) ((inv_le_comm₀ T0 hc).2 b4) b5 b6 b7⟩

end Jt

end Confinement
