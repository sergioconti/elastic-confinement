/-
Copyright (c) 2026 Sergio Conti, Francesco Maggi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sergio Conti, Francesco Maggi
-/
import Confinement.Regions.Glue
import Confinement.Regions.TentContact
import Confinement.Regions.JunctionField

/-!
# The choices in the construction

[CM], Section 7.2. The structure `Build` contains the choices which define the pair in all regions:
an orientation of the edges, the corners of the junctions, the numbers of teeth, the strips, the
rounded creases and the pairs in the junctions, with the properties from `mesh_lines`, `mesh_tent`
and `mesh_junction`. There is one strip for each edge and each triangle which contains it, one
rounded crease for each genuine edge, and one pair for each triangle of the triangulation, which is
attached to one of its three darts. Then the pairs in the regions satisfy `Parts` (`Build.parts`),
so that `Parts.glue` applies.
-/

open Set Metric Filter Topology
open scoped RealInnerProductSpace NNReal

namespace Confinement

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)

open GFrame (J inner_two)

namespace Dyadic.Dart

variable {a₀ κ K : ℝ} {R : Region} {N : ℕ} {x : Key × ℕ → ℝ} {Y : Coord R.β R.A a₀}

section

variable (M : MeshOK κ K N x Y) (b : Dart N x Y → Bool)

/-- The oriented edge of the dart `h`. -/
noncomputable def ed (h : Dart N x Y) : Dart N x Y := bif b h then h else h.op M
/-- The side of the oriented edge on which the triangle of `h` is. -/
def sg (h : Dart N x Y) : ℝ := bif b h then 1 else -1

variable {M b}

lemma ed_side (h : Dart N x Y) : Side M (ed M b h) h (sg b h) := by
  rw [ed, sg]
  cases b h
  · exact .inr ⟨rfl, (op_op M h).symm⟩
  · exact .inl ⟨rfl, rfl⟩

lemma ed_op (hb : ∀ h, b (h.op M) = !b h) (h : Dart N x Y) : ed M b (h.op M) = ed M b h := by
  rw [ed, ed, hb]
  cases b h
  · rfl
  · exact op_op M h

lemma ed_gen (h : Dart N x Y) (hq : (h.op M).q ≠ h.q) : ((ed M b h).op M).q ≠ (ed M b h).q := by
  rw [ed]
  cases b h
  · change ((h.op M).op M).q ≠ (h.op M).q
    rw [op_op]
    exact hq.symm
  · exact hq

lemma ed_true (hb : ∀ h, b (h.op M) = !b h) (h : Dart N x Y) : b (ed M b h) = true := by
  rw [ed]
  cases hh : b h
  · change b (h.op M) = true
    rw [hb, hh]
    rfl
  · exact hh

end

/-- The pair of one junction, in the frame of the junction, with the properties from
`mesh_junction`. -/
structure JunOK (M : MeshOK κ K N x Y) (F : ℝ² → ℝ) (V : ℝ² → ℝ²) (g : Fc R.β R.A a₀ → ℝ²)
    (A : Fc R.β R.A a₀ → ℝ² →L[ℝ] ℝ²) (r : ℝ) (P : Dart N x Y → ℝ²)
    (m s : Dart N x Y → ℝ) (K₀ d₀ Yk Rk Rc : ℝ) (G' : ℕ → ℕ → Pc.Th × ℝ² → ℝ)
    (W' : ℕ → ℕ → Pc.Th × ℝ² → ℝ²) (Tj : ℝ≥0) (b : Dart N x Y → Bool) (n : Dart N x Y → ℕ)
    (gs : Dart N x Y → ℝ² → ℝ) (vs : Dart N x Y → ℝ² → ℝ²) (h₀ : Dart N x Y) (Λ H U : ℝ)
    (z : Fin 3 → Jn.ZS) (Gf : ℝ² → ℝ) (Vf : ℝ² → ℝ²) : Prop where
  Λ_pos : 0 < Λ
  H_pos : 0 < H
  U_pos : 0 < U
  /-- the units, with the factor for the size of the teeth -/
  units : ∃ Λ' H' U' : ℝ, JUnits K₀ (1 - r ^ 2) (R.β h₀.s₁) (K * h₀.len) Λ' H' U' ∧
    Λ = Λ' * ch K d₀ h₀ ∧ H = H' * ch K d₀ h₀ ∧ U = U' * ch K d₀ h₀
  strip : ∀ i, StripAt M F V g A r P m s Λ H U h₀ (ed M b (tr3 h₀ i)) (gs (tr3 h₀ i))
    (vs (tr3 h₀ i)) (n (tr3 h₀ i)) Rk (G' (n (tr3 h₀ i))) (W' (n (tr3 h₀ i))) (z i)
  pos : ∀ i, StripPos M F V g r P m s Λ h₀ (ed M b (tr3 h₀ i)) (sg b (tr3 h₀ i))
    (Unit.w K₀ (n (tr3 h₀ i)) ((nums M F V g r m s (ed M b (tr3 h₀ i))).b 0)) Yk (n (tr3 h₀ i)) Rk
    (z i)
  num : ∀ i, 1 / 2 ≤ (z i).1 ∧ ‖(z i).2.1‖ = 1 ∧ ‖(z i).2.2.2‖ ≤ 1 / 2
  rad : ∀ i, 2 * n (tr3 h₀ i) + 1 + 4 * (Rc + 1) < Rk
  corners :
    Jt.Corners Rc (Jt.nM fun i ↦ n (tr3 h₀ i)) (Jt.LJ (fun i ↦ n (tr3 h₀ i)) fun i ↦ b (tr3 h₀ i)) z
  shape : Jt.Shape (gA κ K) (Jt.nM fun i ↦ n (tr3 h₀ i))
    (Jt.LJ (fun i ↦ n (tr3 h₀ i)) fun i ↦ b (tr3 h₀ i)) z
  filled : Jt.Filled (Tj : ℝ)⁻¹ (Tj : ℝ)⁻¹ Tj Tj Tj (Jt.nM fun i ↦ n (tr3 h₀ i))
    (Jt.cQ (Jt.nM fun i ↦ n (tr3 h₀ i)) (Jt.LJ (fun i ↦ n (tr3 h₀ i)) fun i ↦ b (tr3 h₀ i)) z)
    (Jt.ct (Jt.nM fun i ↦ n (tr3 h₀ i)) (Jt.LJ (fun i ↦ n (tr3 h₀ i)) fun i ↦ b (tr3 h₀ i)) z)
    (Jt.cσ (Jt.nM fun i ↦ n (tr3 h₀ i)) (Jt.LJ (fun i ↦ n (tr3 h₀ i)) fun i ↦ b (tr3 h₀ i)) z)
    (fun i k X ↦ Jt.GJ (fun i ↦ n (tr3 h₀ i)) (fun i ↦ b (tr3 h₀ i)) G' i k (z, X))
    (fun i k X ↦ Jt.WJ (fun i ↦ n (tr3 h₀ i)) (fun i ↦ b (tr3 h₀ i)) G' W' i k (z, X)) Gf Vf

/-- **The choices in the construction.** -/
structure Build (M : MeshOK κ K N x Y) (F : ℝ² → ℝ) (V : ℝ² → ℝ²) (g : Fc R.β R.A a₀ → ℝ²)
    (A : Fc R.β R.A a₀ → ℝ² →L[ℝ] ℝ²) (r : ℝ) (P : Dart N x Y → ℝ²)
    (m s : Dart N x Y → ℝ) (K₀ ζ d₀ d₁ Yk Rk Rc θ δ' : ℝ) (N₀ : ℕ) (C₁ Cδ' Cs : ℕ → ℝ) (k : Cst)
    (G' : ℕ → ℕ → Pc.Th × ℝ² → ℝ) (W' : ℕ → ℕ → Pc.Th × ℝ² → ℝ²) (Tj : ℝ≥0) where
  /-- the orientation -/
  b : Dart N x Y → Bool
  b_op : ∀ h, b (h.op M) = !b h
  /-- the corners -/
  ε : ℝ
  Q : Dart N x Y → ℝ²
  t : Dart N x Y → ℝ²
  L : Dart N x Y → ℝ
  lines : Lines M ε Q t (ra M F V g r m s b) (rb M F V g r m s b) L
  small : Small κ K ε
  la_eq : ∀ h, la Q (ra M F V g r m s b) h = ga M F V g r m s K₀ b h
  lb_eq : ∀ h, lb Q (rb M F V g r m s b) h = gb M F V g r m s K₀ b h
  /-- the numbers of teeth -/
  n : Dart N x Y → ℕ
  n_op : ∀ h, n (h.op M) = n h
  teeth : ∀ h, n h ≤ N₀ ∧ Teeth d₀ d₁ (ed M b h) (n h)
  /-- the strip of the edge of `h`, in the triangle of `h` -/
  gs : Dart N x Y → ℝ² → ℝ
  vs : Dart N x Y → ℝ² → ℝ²
  strip : ∀ h, HasSided M F V g r m s K₀ ζ (n h) Yk (Cs (n h)) (ed M b h) (sg b h) (gs h) (vs h)
  strip_op : ∀ h, (h.op M).q = h.q → gs (h.op M) = gs h ∧ vs (h.op M) = vs h
  /-- the rounded crease of the genuine edges -/
  T : Dart N x Y → Th k
  Φ : Dart N x Y → ℝ² ≃ₜ ℝ²
  gt : Dart N x Y → ℝ² → ℝ
  vt : Dart N x Y → ℝ² → ℝ²
  Rt : Dart N x Y → Region
  par : ∀ h, (h.op M).q ≠ h.q → TentPar M F V g r m s K₀ (ed M b h) (n h) (T (ed M b h))
  ret : ∀ h, (h.op M).q ≠ h.q → let E := nums M F V g r m s (ed M b h)
    ∃ (G₀ : ℝ² → ℝ) (V₀ : Fin 2 → ℝ² → ℝ),
    Th.Returned (T (ed M b h)) (dd M g r (ed M b h)) (n h) (E.p 0) (E.p 1) E.ω (E.b 0) (E.b 1) E.c
    δ' (C₁ (n h)) (Cδ' (n h)) G₀ V₀ (Φ (ed M b h)) (gt (ed M b h)) (vt (ed M b h)) (Rt (ed M b h))
  strand : ∀ h, (h.op M).q ≠ h.q → let E := nums M F V g r m s (ed M b h)
    ∃ (C₂ : ℝ) (P₁ : Six.Par) (F₁ : ℝ² → ℝ) (V₁ : ℝ² → ℝ²) (Φ₁ : ℝ² ≃ₜ ℝ²),
    Th.Strand (T (ed M b h)) (n h) Yk (dd M g r (ed M b h)) (sg b h) 1 (E.p 0) (E.p 1) E.ω (E.b 0)
    (E.b 1) E.c ζ C₂ (Φ (ed M b h)) (gt (ed M b h)) (vt (ed M b h)) P₁ F₁ V₁ Φ₁ (gs h) (vs h)
  width : ∀ h, (h.op M).q ≠ h.q → 3 * (T (ed M b h)).ε ≤ Yk ∧ 80 * (T (ed M b h)).ε ≤ θ
  /-- the junctions, attached to one of the three darts -/
  rep : Dart N x Y → Dart N x Y
  rep_tri : ∀ h, Tri (rep h) h
  rep_eq : ∀ h h', Tri h h' → rep h = rep h'
  Λ : Dart N x Y → ℝ
  H : Dart N x Y → ℝ
  U : Dart N x Y → ℝ
  z : Dart N x Y → Fin 3 → Jn.ZS
  Gf : Dart N x Y → ℝ² → ℝ
  Vf : Dart N x Y → ℝ² → ℝ²
  jun : ∀ h, JunOK M F V g A r P m s K₀ d₀ Yk Rk Rc G' W' Tj b n gs vs (rep h) (Λ (rep h))
    (H (rep h)) (U (rep h)) (z (rep h)) (Gf (rep h)) (Vf (rep h))

/-- The conditions which are used for the contact. -/
structure Units (M : MeshOK κ K N x Y) (F : ℝ² → ℝ) (V : ℝ² → ℝ²) (g : Fc R.β R.A a₀ → ℝ²)
    (r : ℝ) (m s : Dart N x Y → ℝ) (Yk : ℝ) : Prop where
  β_pos : ∀ e : Dart N x Y, 0 < R.β e.s₁
  m_le : ∀ e, |m e| ≤ 1 / 2
  u_pos : ∀ e, 0 < (nums M F V g r m s e).b 0
  T₀_pos : ∀ e,
    0 < Lift.T₀ ((nums M F V g r m s e).p 0) ((nums M F V g r m s e).b 0) (nums M F V g r m s e).c
  u_le : ∀ e, (nums M F V g r m s e).b 0 ≤ 5 / 4 * (1 - r ^ 2)
  u_ge : ∀ e, 1 / 2 * (1 - r ^ 2) ≤ (nums M F V g r m s e).b 0
  Yk_gt : 2 * cQ κ K + 1 < Yk

namespace Build

variable {M : MeshOK κ K N x Y} {F : ℝ² → ℝ} {V : ℝ² → ℝ²} {g : Fc R.β R.A a₀ → ℝ²}
  {A : Fc R.β R.A a₀ → ℝ² →L[ℝ] ℝ²} {r : ℝ} {P : Dart N x Y → ℝ²}
  {m s : Dart N x Y → ℝ} {K₀ ζ d₀ d₁ Yk Rk Rc θ δ' : ℝ} {N₀ : ℕ} {C₁ Cδ' Cs : ℕ → ℝ}
  {k : Cst} {G' : ℕ → ℕ → Pc.Th × ℝ² → ℝ} {W' : ℕ → ℕ → Pc.Th × ℝ² → ℝ²} {Tj : ℝ≥0}
  (X : Build M F V g A r P m s K₀ ζ d₀ d₁ Yk Rk Rc θ δ' N₀ C₁ Cδ' Cs k G' W' Tj)

/-- The pairs of the strips. -/
noncomputable def cF : PairFam (Dart N x Y) := ⟨fun h ↦ eG M F V g A r m s (ed M X.b h) (X.gs h),
    fun h ↦ eV M F V g A r m s (ed M X.b h) (X.gs h) (X.vs h)⟩
/-- The pairs of the tents. -/
noncomputable def tF : PairFam (Dart N x Y) :=
  ⟨fun h ↦ eG M F V g A r m s (ed M X.b h) (X.gt (ed M X.b h)),
    fun h ↦ eV M F V g A r m s (ed M X.b h) (X.gt (ed M X.b h)) (X.vt (ed M X.b h))⟩
/-- The affine frame of a junction, and its center. -/
noncomputable def γ (h : Dart N x Y) : Aff := pr K F V g A r P s (X.rep h) (X.rep h)
noncomputable def O (h : Dart N x Y) : ℝ² := (X.rep h).z + P (X.rep h)
/-- The pairs of the junctions. -/
noncomputable def jF : PairFam (Dart N x Y) :=
  ⟨fun h ↦ (X.γ h).jG (X.O h) (X.Λ (X.rep h)) (X.H (X.rep h)) (X.Gf (X.rep h)), fun h ↦ (X.γ h).jV
    (X.O h) (X.Λ (X.rep h)) (X.H (X.rep h)) (X.U (X.rep h)) (X.Gf (X.rep h)) (X.Vf (X.rep h))⟩
/-- The tents and their cores. -/
noncomputable def TT (h : Dart N x Y) : Set ℝ² :=
  tentP (X.T (ed M X.b h)) (X.Φ (ed M X.b h)) m (ed M X.b h)
noncomputable def CC (h : Dart N x Y) : Set ℝ² :=
  core (X.T (ed M X.b h)) (X.Φ (ed M X.b h)) m (ed M X.b h)
/-- The domain of a junction, in its frame. -/
noncomputable def dJ (h : Dart N x Y) : Set ℝ² :=
  Jt.Om (Jt.cQ (Jt.nM fun i ↦ X.n (tr3 h i)) (Jt.LJ (fun i ↦ X.n (tr3 h i)) fun i ↦ X.b (tr3 h i))
    (X.z h)) (Jt.ct (Jt.nM fun i ↦ X.n (tr3 h i))
    (Jt.LJ (fun i ↦ X.n (tr3 h i)) fun i ↦ X.b (tr3 h i)) (X.z h))
/-- The derivatives of the scalars in the junctions, from the ones in the frames. -/
noncomputable def jD (D₀ : Dart N x Y → ℝ² → ℝ² →L[ℝ] ℝ) (h : Dart N x Y) : ℝ² → ℝ² →L[ℝ] ℝ :=
  (X.γ h).jD (X.O h) (X.Λ (X.rep h)) (X.H (X.rep h)) (D₀ (X.rep h))

/-- The derivative of the scalar in a junction, up to the boundary. -/
def JD (Tj : ℝ≥0) (Gf : ℝ² → ℝ) (S : Set ℝ²) (D : ℝ² → ℝ² →L[ℝ] ℝ) : Prop := Continuous D ∧
    (∀ X ∈ S, D X = fderiv ℝ Gf X) ∧ (∀ X ∈ closure S, HasFDerivWithinAt Gf (D X) (closure S) X) ∧
    ∀ X ∈ closure S, ∀ X' ∈ closure S, ‖D X - D X'‖ ≤ Tj * ‖X - X'‖

variable {B : ℝ} {G : ℝ² → ℝ} {Z : ℝ² → ℝ²} (S : ScalarOK B a₀ F R Y G g)
  (hZ : ∀ q, ∀ z ∈ tri (Y.S q), Z z = V (Y.S q 0) + A q (z - Y.S q 0))
  (hA : ∀ q d, ⟪A q d, d⟫ = ⟪g q, d⟫ ^ 2) (Un : Units M F V g r m s Yk)

section

include Un

lemma eu_lt (h : Dart N x Y) {z : ℝ²} (hz : z ∈ tri (Y.S h.q)) (i : Fin 2) :
    |eu m (ed M X.b h) z i| < Yk := (eu_le M (ed_side h) (Un.m_le _) hz i).trans_lt Un.Yk_gt

omit Un in
lemma n_ne (h : Dart N x Y) : (X.b h = true → nA M F V g r m s h 1 ≠ 0 ∧ nB M F V g r m s h 1 ≠ 0) ∧
    (X.b h = false → nA M F V g r m s (h.op M) (-1) ≠ 0 ∧ nB M F V g r m s (h.op M) (-1) ≠ 0) := by
  have h1 := X.lines.near_a h
  have h2 := X.lines.near_b h
  have h3 : ‖h.dir‖ = 1 := (h.dir_spec M).2.1
  have h4 : X.ε < 1 := by linarith [X.small.ang, (gA_le M h).2]
  have k : ∀ w : ℝ², ‖w - h.dir‖ ≤ X.ε → w ≠ 0 := fun w hw e ↦ by
    rw [e, zero_sub, norm_neg, h3] at hw
    linarith
  have k1 := k _ h1
  have k2 := k _ h2
  rw [ra] at k1
  rw [rb] at k2
  refine ⟨fun hb ↦ ?_, fun hb ↦ ?_⟩ <;> rw [hb] at k1 k2
  · exact ⟨k1, k2⟩
  · exact ⟨neg_ne_zero.1 k2, neg_ne_zero.1 k1⟩

include S hZ hA

theorem strip_a {ε' : ℝ} (Ju : Junctions M F V G g r ε' P m s) (h : Dart N x Y)
    {z : ℝ²} (hz : z ∈ tri (Y.S h.q)) (hl : la X.Q (ra M F V g r m s X.b) h z ≤ 0) :
    Jt.Agr (X.cF.G h) (X.cF.V h) (sG K F V g r s h) (sV K F V g A r s h) z := by
  rw [X.la_eq, ga] at hl
  have h1 := X.eu_lt Un h hz 1
  have hS := ed_side (M := M) (b := X.b) h
  have hH := X.strip h
  obtain ⟨n1, n2⟩ := X.n_ne h
  change Jt.Agr (eG M F V g A r m s (ed M X.b h) (X.gs h))
    (eV M F V g A r m s (ed M X.b h) (X.gs h) (X.vs h)) _ _ z
  rw [ed] at h1 hH hS ⊢
  rw [sg] at hS hH
  rcases Bool.eq_false_or_eq_true (X.b h) with hb | hb <;> rw [hb] at hl h1 hH hS ⊢
  · exact strip_left_agr S hZ hA hS (Un.β_pos _) rfl hH (n1 hb).1 rfl h1 hl
  · exact strip_right_agr S hZ hA hS (Un.β_pos _) rfl hH (n2 hb).2 (Un.u_pos _).ne'
      (Un.T₀_pos _).ne' (site_congr Ju (op_spec M h).2.1.symm) h1 (neg_nonpos.1 hl)

theorem strip_b {ε' : ℝ} (Ju : Junctions M F V G g r ε' P m s) (h : Dart N x Y)
    {z : ℝ²} (hz : z ∈ tri (Y.S h.q)) (hl : 0 ≤ lb X.Q (rb M F V g r m s X.b) h z) :
    Jt.Agr (X.cF.G h) (X.cF.V h) (sG K F V g r s h.nxt) (sV K F V g A r s h.nxt) z := by
  rw [X.lb_eq, gb] at hl
  have h1 := X.eu_lt Un h hz 1
  have hS := ed_side (M := M) (b := X.b) h
  have hH := X.strip h
  obtain ⟨n1, n2⟩ := X.n_ne h
  change Jt.Agr (eG M F V g A r m s (ed M X.b h) (X.gs h))
    (eV M F V g A r m s (ed M X.b h) (X.gs h) (X.vs h)) _ _ z
  rw [ed] at h1 hH hS ⊢
  rw [sg] at hS hH
  rcases Bool.eq_false_or_eq_true (X.b h) with hb | hb <;> rw [hb] at hl h1 hH hS ⊢
  · exact strip_right_agr S hZ hA hS (Un.β_pos _) (h' := h.nxt) rfl hH (n1 hb).2 (Un.u_pos _).ne'
        (Un.T₀_pos _).ne' rfl h1 hl
  · exact strip_left_agr S hZ hA hS (Un.β_pos _) (h' := h.nxt) rfl hH (n2 hb).1
        (site_congr Ju (op_spec M h).1.symm) h1 (neg_nonneg.1 hl)

end

/-! ### The tents -/

lemma ends (h : Dart N x Y) : ((ed M X.b h).s₁ = h.s₁ ∧ (ed M X.b h).s₂ = h.s₂) ∨
    ((ed M X.b h).s₁ = h.s₂ ∧ (ed M X.b h).s₂ = h.s₁) := by
  rw [ed]
  cases X.b h
  · exact .inr ⟨(op_spec M h).1, (op_spec M h).2.1⟩
  · exact .inl ⟨rfl, rfl⟩

theorem tent_op (h : Dart N x Y) : X.TT (h.op M) = X.TT h ∧ X.CC (h.op M) = X.CC h ∧
    X.tF.G (h.op M) = X.tF.G h ∧ X.tF.V (h.op M) = X.tF.V h := by
  have e := ed_op X.b_op h
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [TT, TT, e]
  · rw [CC, CC, e]
  · change eG M F V g A r m s (ed M X.b (h.op M)) (X.gt (ed M X.b (h.op M))) =
      eG M F V g A r m s (ed M X.b h) (X.gt (ed M X.b h))
    rw [e]
  · change eV M F V g A r m s (ed M X.b (h.op M)) (X.gt (ed M X.b (h.op M))) (X.vt (ed M X.b
      (h.op M))) = eV M F V g A r m s (ed M X.b h) (X.gt (ed M X.b h)) (X.vt (ed M X.b h))
    rw [e]

theorem tent_thin (h : Dart N x Y) (hq : (h.op M).q ≠ h.q) {z : ℝ²}
    (hz : z ∈ X.TT h) : Thin θ h.s₁ h.s₂ z := by
  obtain ⟨G₀, V₀, H⟩ := X.ret h hq
  obtain ⟨b, b1, b2, b3⟩ := (X.par h hq).thin H hz
  have h1 := (X.width h hq).2
  have h2 : Thin θ (ed M X.b h).s₁ (ed M X.b h).s₂ z :=
    ⟨b, b1, b2.trans (by gcongr), b3.trans (by gcongr)⟩
  rcases X.ends h with ⟨e1, e2⟩ | ⟨e1, e2⟩ <;> rw [e1, e2] at h2
  exacts [h2, h2.symm]

theorem seg_core (h : Dart N x Y) (hq : (h.op M).q ≠ h.q) {u : ℝ} (u0 : 0 < u)
    (u1 : u < 1) : h.s₁ + u • h.vec ∈ X.CC h := by
  obtain ⟨G₀, V₀, H⟩ := X.ret h hq
  rcases X.ends h with ⟨e1, e2⟩ | ⟨e1, e2⟩
  · have := (X.par h hq).seg_core H u0 u1
    rw [vec, e1, e2] at this
    exact this
  · have := (X.par h hq).seg_core H (t := 1 - u) (by linarith) (by linarith)
    rw [vec, e1, e2] at this
    have e : h.s₂ + (1 - u) • (h.s₁ - h.s₂) = h.s₁ + u • h.vec := by
      rw [vec]
      module
    rw [e] at this
    exact this

lemma not_sites {h : Dart N x Y} {z : ℝ²} (n1 : z ≠ h.s₁)
    (n2 : z ≠ h.s₂) : z ≠ (ed M X.b h).s₁ ∧ z ≠ (ed M X.b h).s₂ := by
  rcases X.ends h with ⟨e1, e2⟩ | ⟨e1, e2⟩ <;> rw [e1, e2]
  exacts [⟨n1, n2⟩, ⟨n2, n1⟩]

theorem tent_dif (h : Dart N x Y) (hq : (h.op M).q ≠ h.q) {z : ℝ²} (hz : z ∈ X.TT h) (n1 : z ≠ h.s₁)
    (n2 : z ≠ h.s₂) : Jt.Dif (X.tF.G h) (X.tF.V h) z := by
  obtain ⟨G₀, V₀, H⟩ := X.ret h hq
  obtain ⟨m1, m2⟩ := X.not_sites n1 n2
  exact e_diff ⟨((X.par h hq).regular H hz m1 m2).1.self_of_nhds, H.lip_v.continuous.continuousAt⟩

theorem tent_strip (h : Dart N x Y) (hq : (h.op M).q ≠ h.q) {z : ℝ²} (hz : z ∈ tri (Y.S h.q))
    (h1 : z ∈ X.TT h) (h2 : z ∉ X.CC h) (n1 : z ≠ h.s₁) (n2 : z ≠ h.s₂) :
    Jt.Agr (X.tF.G h) (X.tF.V h) (X.cF.G h) (X.cF.V h) z := by
  obtain ⟨G₀, V₀, H⟩ := X.ret h hq
  obtain ⟨C₂, P₁, F₁, V₁, Φ₁, St⟩ := X.strand h hq
  obtain ⟨m1, m2⟩ := X.not_sites n1 n2
  exact Jt.first_near ((X.par h hq).strip_near H (ed_gen h hq) (ed_side h) hz h1 h2 m1 m2
    (X.width h hq).1 St).2

/-! ### The junctions -/

/-- The derivatives in the junctions. -/
theorem exists_D (hTj : 1 ≤ Tj) : ∃ D₀ : Dart N x Y → ℝ² → ℝ² →L[ℝ] ℝ,
  ∀ h, JD Tj (X.Gf (X.rep h)) (X.dJ (X.rep h)) (D₀ (X.rep h)) ∧ ∀ i, ∀ w ∈ closure (X.dJ (X.rep h)),
  Jt.ht (Jt.cQ (Jt.nM fun i ↦ X.n (tr3 (X.rep h) i)) (Jt.LJ (fun i ↦ X.n (tr3 (X.rep h) i))
  fun i ↦ X.b (tr3 (X.rep h) i)) (X.z (X.rep h))) (Jt.ct (Jt.nM fun i ↦ X.n (tr3 (X.rep h) i))
  (Jt.LJ (fun i ↦ X.n (tr3 (X.rep h) i)) fun i ↦ X.b (tr3 (X.rep h) i)) (X.z (X.rep h))) i w = 0 →
      let p := pJ P (X.Λ (X.rep h)) (X.rep h) w
      X.jF.G h p = X.cF.G (tr3 (X.rep h) i) p ∧ X.jF.V h p = X.cF.V (tr3 (X.rep h) i) p ∧
      X.jD D₀ h p = fderiv ℝ (X.cF.G (tr3 (X.rep h) i)) p := by
  have key : ∀ h, ∃ D : ℝ² → ℝ² →L[ℝ] ℝ,
    JD Tj (X.Gf (X.rep h)) (X.dJ (X.rep h)) D ∧ ∀ i, ∀ w ∈ closure (X.dJ (X.rep h)),
    Jt.ht (Jt.cQ (Jt.nM fun i ↦ X.n (tr3 (X.rep h) i)) (Jt.LJ (fun i ↦ X.n (tr3 (X.rep h) i))
    fun i ↦ X.b (tr3 (X.rep h) i)) (X.z (X.rep h))) (Jt.ct (Jt.nM fun i ↦ X.n (tr3 (X.rep h) i))
    (Jt.LJ (fun i ↦ X.n (tr3 (X.rep h) i)) fun i ↦ X.b (tr3 (X.rep h) i)) (X.z (X.rep h))) i w = 0 →
        let p := pJ P (X.Λ (X.rep h)) (X.rep h) w
        X.jF.G h p = X.cF.G (tr3 (X.rep h) i) p ∧ X.jF.V h p = X.cF.V (tr3 (X.rep h) i) p ∧
        (X.γ h).jD (X.O h) (X.Λ (X.rep h)) (X.H (X.rep h)) D p =
        fderiv ℝ (X.cF.G (tr3 (X.rep h) i)) p := fun h ↦ by
    have O := X.jun h
    have T0 : (0 : ℝ) < Tj := by
      have : (1 : ℝ) ≤ Tj := by exact_mod_cast hTj
      linarith
    obtain ⟨D, d1, d2, d3, d4, d5⟩ :=
      junction_field O.Λ_pos O.H_pos O.U_pos (b := fun i ↦ X.b (tr3 (X.rep h) i))
        (n := fun i ↦ X.n (tr3 (X.rep h) i)) (g' := fun i ↦ X.gs (tr3 (X.rep h) i))
        (v' := fun i ↦ X.vs (tr3 (X.rep h) i)) O.strip O.pos (fun i ↦ X.strip (tr3 (X.rep h) i))
        O.num O.rad O.corners O.shape (inv_pos.2 T0) T0.le O.filled
    exact ⟨D, ⟨d1, d2, d3, d4⟩, fun i w hw h0 ↦ (d5 i w hw h0).2⟩
  have hrep : ∀ h, X.rep (X.rep h) = X.rep h := fun h ↦ X.rep_eq _ _ (X.rep_tri h)
  choose D hD hD' using key
  refine ⟨D, fun h ↦ ?_⟩
  have k1 := hD (X.rep h)
  have k2 := hD' (X.rep h)
  have e1 : X.jF.G (X.rep h) = X.jF.G h := by simp only [jF, γ, O, hrep]
  have e2 : X.jF.V (X.rep h) = X.jF.V h := by simp only [jF, γ, O, hrep]
  have e3 : X.γ (X.rep h) = X.γ h ∧ X.O (X.rep h) = X.O h := by simp only [γ, O, hrep, and_self]
  rw [e1, e2, e3.1, e3.2] at k2
  simp only [hrep] at k1 k2
  exact ⟨k1, k2⟩

/-- The regions of the junctions are the domains. -/
theorem mem_junction (h : Dart N x Y) (w : ℝ²) :
    pJ P (X.Λ (X.rep h)) (X.rep h) w ∈ junction X.Q X.t h ↔ w ∈ closure (X.dJ (X.rep h)) := by
  have O := X.jun h
  rw [← junction_tri (X.rep_tri h)]
  exact mem_junction_iff (n := fun i ↦ X.n (tr3 (X.rep h) i)) O.pos O.num O.rad X.lines X.small
      X.la_eq X.lb_eq O.corners O.Λ_pos O.shape.1 w

lemma tri_tr3 {h₀ h : Dart N x Y} (hT : Tri h₀ h) : ∃ i, h = tr3 h₀ i := by
  rcases hT with rfl | rfl | rfl
  exacts [⟨0, rfl⟩, ⟨1, rfl⟩, ⟨2, rfl⟩]

lemma pJ_c (h : Dart N x Y) (z : ℝ²) :
    pJ P (X.Λ (X.rep h)) (X.rep h) (Aff.cX (X.O h) (X.Λ (X.rep h)) z) = z :=
  (Aff.cX_pt (O := X.O h) (X.jun h).Λ_pos.ne' z).2

include S hZ hA Un

/-- **The pairs of the construction** satisfy the conditions for the gluing. -/
theorem parts {ε' : ℝ} (Ju : Junctions M F V G g r ε' P m s)
    (hTj : 1 ≤ Tj) : ∃ D₀ : Dart N x Y → ℝ² → ℝ² →L[ℝ] ℝ, (∀ h, JD Tj (X.Gf (X.rep h))
    (X.dJ (X.rep h)) (D₀ (X.rep h))) ∧ Parts M X.Q X.t (ra M F V g r m s X.b) (rb M F V g r m s X.b)
    θ ⟨sG K F V g r s, sV K F V g A r s⟩ X.cF X.tF X.jF (X.jD D₀) X.TT X.CC := by
  obtain ⟨D₀, hD⟩ := X.exists_D hTj
  refine ⟨D₀, fun h ↦ (hD h).1, ?_⟩
  have maps : ∀ h, MapsTo (Aff.cX (X.O h) (X.Λ (X.rep h))) (junction X.Q X.t h)
      (closure (X.dJ (X.rep h))) := fun h z hz ↦ by
    rw [← X.pJ_c h z] at hz
    exact (X.mem_junction h _).1 hz
  exact
    { site_eq := fun h h' hq hs ↦ sG_congr hq (site_congr Ju hs)
      site_dif := fun h z ↦ site_diff hA h z
      strip_dif := fun h z hz ↦ strip_diff (X.strip h) (X.eu_lt Un h hz 1)
      strip_op := fun h hq ↦ by
        obtain ⟨e1, e2⟩ := X.strip_op h hq
        have e := ed_op X.b_op h
        refine ⟨?_, ?_⟩
        · change eG M F V g A r m s (ed M X.b (h.op M)) (X.gs (h.op M)) =
            eG M F V g A r m s (ed M X.b h) (X.gs h)
          rw [e, e1]
        · change eV M F V g A r m s (ed M X.b (h.op M)) (X.gs (h.op M)) (X.vs (h.op M)) =
            eV M F V g A r m s (ed M X.b h) (X.gs h) (X.vs h)
          rw [e, e1, e2]
      strip_a := fun h z hz hl ↦ X.strip_a S hZ hA Un Ju h hz hl
      strip_b := fun h z hz hl ↦ X.strip_b S hZ hA Un Ju h hz hl
      tent_op := fun h _ ↦ X.tent_op h
      tent_closed := fun h hq ↦ (X.par h hq).closed _
      tent_thin := fun h hq z hz ↦ X.tent_thin h hq hz
      seg_core := fun h hq u u0 u1 ↦ X.seg_core h hq u0 u1
      tent_dif := fun h hq z hz n1 n2 ↦ X.tent_dif h hq hz n1 n2
      tent_strip := fun h hq z hz h1 h2 n1 n2 ↦ X.tent_strip h hq hz h1 h2 n1 n2
      jun_eq := fun h h' hT ↦ by
        have e := X.rep_eq h h' hT
        simp only [jF, jD, γ, O, e, and_self]
      jun_deriv := fun h z hz ↦ by
        refine ⟨Aff.jG_deriv ((hD h).1.2.2.1 _ (maps h hz)) (maps h), ?_⟩
        have c1 := (X.jun h).filled.lipG.continuous
        have c2 := (X.jun h).filled.lipV.continuous
        have c3 : Continuous (Aff.cX (X.O h) (X.Λ (X.rep h))) :=
          continuous_iff_continuousAt.2 fun z ↦ (Aff.cX_deriv z).continuousAt
        have c4 : Continuous fun z ↦ (X.γ h).v (z - X.O h) :=
          (Aff.diff (X.γ h)).2.continuous.comp (continuous_id.sub continuous_const)
        exact (((c2.comp c3).const_smul (X.U (X.rep h))).add
          ((continuous_const.mul (continuous_const.mul (c1.comp c3))).smul continuous_const)).add c4
          |>.continuousWithinAt
      jun_strip := fun h z hz h0 ↦ by
        obtain ⟨i, hi⟩ := tri_tr3 (X.rep_tri h)
        have O := X.jun h
        have h1 := lh_eq (n := fun i ↦ X.n (tr3 (X.rep h) i)) O.pos O.num O.rad X.lines X.small
            X.la_eq X.lb_eq O.corners O.Λ_pos i (Aff.cX (X.O h) (X.Λ (X.rep h)) z)
        rw [X.pJ_c, ← hi, h0] at h1
        have h2 := (hD h).2 i _ (maps h hz) ((mul_eq_zero.1 h1.symm).resolve_left O.Λ_pos.ne')
        rw [X.pJ_c, ← hi] at h2
        exact h2 }

/-- **[CM], Section 7.2, "Coverage and traces", for the construction.** The choices define a pair in
the domain without the sites. -/
theorem glue {ε' : ℝ} (Ju : Junctions M F V G g r ε' P m s)
    (hTj : 1 ≤ Tj) (hθ : ThinOK κ K θ) :
    ∃ D₀ : Dart N x Y → ℝ² → ℝ² →L[ℝ] ℝ,
    (∀ h, JD Tj (X.Gf (X.rep h)) (X.dJ (X.rep h)) (D₀ (X.rep h))) ∧
    let St : PairFam (Dart N x Y) := ⟨sG K F V g r s, sV K F V g A r s⟩
    ∃ (F₁ : ℝ² → ℝ) (V₁ : ℝ² → ℝ²), ∀ z ∈ Parts.dom N x Y,
    (∃ i, z ∈ Parts.set M X.Q X.t (ra M F V g r m s X.b) (rb M F V g r m s X.b) X.TT X.CC i) ∧
    (∀ i, z ∈ Parts.set M X.Q X.t (ra M F V g r m s X.b) (rb M F V g r m s X.b) X.TT X.CC i →
    F₁ z = Parts.fG St X.cF X.tF X.jF i z ∧ V₁ z = Parts.fV St X.cF X.tF X.jF i z ∧
    HasFDerivAt F₁ (Parts.fD St X.cF X.tF (X.jD D₀) i z) z) ∧ ContinuousAt V₁ z := by
  obtain ⟨D₀, h1, h2⟩ := X.parts S hZ hA Un Ju hTj
  exact ⟨D₀, h1, Parts.glue X.lines X.small hθ h2⟩

end Build

end Dyadic.Dart

end Confinement
