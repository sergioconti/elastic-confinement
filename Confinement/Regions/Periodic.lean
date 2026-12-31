/-
Copyright (c) 2026 Sergio Conti, Francesco Maggi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sergio Conti, Francesco Maggi
-/
import Confinement.Regions.MeshTwo
import Confinement.Propositions
import Confinement.Mesh.JunctionShift

/-!
# The construction commutes with translations

[CM], Section 7.2, periodicity. If the mesh and the data are invariant under a translation (`Sym`),
and the choices are invariant (`Build.Inv`), then the closed regions, the pairs in the regions and
the new sets are translated. So the change of the pair is periodic (`Build.Inv.pair_per`).
-/

open Set Metric Filter Topology MeasureTheory
open scoped RealInnerProductSpace NNReal ENNReal

namespace Confinement

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)

open GFrame (J inner_two)

lemma phx_add (t C v z : ℝ²) (ℓ : ℝ) : phx t (C + v) ℓ (z + v) = phx t C ℓ z := by
  rw [phx, phx, add_sub_add_right_eq_sub]

namespace Dyadic.Dart

variable {a₀ κ K B : ℝ} {F : ℝ² → ℝ} {V : ℝ² → ℝ²} {R : Region} {N : ℕ} {x : Key × ℕ → ℝ}
  {Y : Coord R.β R.A a₀} {G : ℝ² → ℝ} {Z : ℝ² → ℝ²} {g : Fc R.β R.A a₀ → ℝ²}
  {A : Fc R.β R.A a₀ → ℝ² →L[ℝ] ℝ²} {M : MeshOK κ K N x Y} {r : ℝ} {m s : Dart N x Y → ℝ}
  {P : Dart N x Y → ℝ²} {b : Dart N x Y → Bool} {v w : ℝ²} {σ : Equiv.Perm (Dart N x Y)}

lemma Sym.tri (S : Sym M F V g A P m s b v w σ) (h : Dart N x Y)
    (z : ℝ²) : z + v ∈ Confinement.tri (Y.S (σ h).q) ↔ z ∈ Confinement.tri (Y.S h.q) := by
  have hO := Y.orient_S M.hA M.ha M.ha' M.hβ
  rw [mem_tri_iff (hO _), mem_tri_iff (hO _)]
  exact forall_congr' fun l ↦ by rw [lam_add (S.S h)]

/-- The translate of a region. -/
def mv4 (σ : Dart N x Y → Dart N x Y) : Pc4 (Dart N x Y) → Pc4 (Dart N x Y)
  | .cell h => .cell (σ h)
  | .cor h => .cor (σ h)
  | .ten h => .ten (σ h)
  | .jun h => .jun (σ h)

namespace Build

variable {K₀ ζ d₀ d₁ Yk Rk Rc θ δ' : ℝ} {N₀ : ℕ} {C₁ Cδ' Cs : ℕ → ℝ} {k : Cst}
  {G' : ℕ → ℕ → Pc.Th × ℝ² → ℝ} {W' : ℕ → ℕ → Pc.Th × ℝ² → ℝ²} {Tj : ℝ≥0}
  {X : Build M F V g A r P m s K₀ ζ d₀ d₁ Yk Rk Rc θ δ' N₀ C₁ Cδ' Cs k G' W' Tj} {δj Cj Cδj : ℝ}
  {I : X.Iso δj Cj Cδj}

namespace Inv

variable (S : Sym M F V g A P m s X.b v w σ) (H : X.Inv v σ) (h : Dart N x Y) (z : ℝ²)

include H in
lemma lh : Dart.lh X.Q X.t (σ h) (z + v) = Dart.lh X.Q X.t h z := by
  rw [Dart.lh, Dart.lh, H.Q, H.t, add_sub_add_right_eq_sub]

include S H

lemma la :
    Dart.la X.Q (ra M F V g r m s X.b) (σ h) (z + v) = Dart.la X.Q (ra M F V g r m s X.b) h z := by
  rw [Dart.la, Dart.la, H.Q, S.ra, add_sub_add_right_eq_sub]
lemma lb :
    Dart.lb X.Q (rb M F V g r m s X.b) (σ h) (z + v) = Dart.lb X.Q (rb M F V g r m s X.b) h z := by
  rw [Dart.lb, Dart.lb, ← S.nxt, H.Q, S.rb, add_sub_add_right_eq_sub]

lemma junction : z + v ∈ Dart.junction X.Q X.t (σ h) ↔ z ∈ Dart.junction X.Q X.t h := by
  simp only [Dart.junction, mem_ofPred_eq, ← S.nxt, H.lh]

lemma CC : z + v ∈ X.CC (σ h) ↔ z ∈ X.CC h := by
  simp only [Build.CC, core, mem_ofPred_eq, S.ed, H.T, H.Φ, S.eu]
lemma TT : z + v ∈ X.TT (σ h) ↔ z ∈ X.TT h := by
  simp only [Build.TT, tentP, mem_ofPred_eq, S.ed, H.T, H.Φ, S.eu]

lemma noCC : (∀ e : Dart N x Y, (e.op M).q ≠ e.q → e.q = (σ h).q → z + v ∉ X.CC e) ↔
    ∀ e : Dart N x Y, (e.op M).q ≠ e.q → e.q = h.q → z ∉ X.CC e := by
  rw [← σ.forall_congr_right]
  refine forall_congr' fun e ↦ ?_
  rw [H.CC S, S.q, ne_eq, S.gen]

lemma cell : z + v ∈ Dart.cell X.Q (ra M F V g r m s X.b) (rb M F V g r m s X.b) (σ h).q (σ h).s₁ ↔
    z ∈ Dart.cell X.Q (ra M F V g r m s X.b) (rb M F V g r m s X.b) h.q h.s₁ := by
  refine and_congr (S.tri h z) ?_
  rw [← σ.forall_congr_right]
  refine forall_congr' fun e ↦ ?_
  rw [H.la S, H.lb S, S.q, S.s₁, S.s₁, S.s₂, add_left_inj, add_left_inj]

lemma corridor : z + v ∈ Dart.corridor M X.Q X.t (ra M F V g r m s X.b) (rb M F V g r m s X.b)
    (σ h) ↔ z ∈ Dart.corridor M X.Q X.t (ra M F V g r m s X.b) (rb M F V g r m s X.b) h := by
  refine and_congr (S.tri h z) ?_
  rw [H.la S, H.lb S, H.lh, S.gen, ← S.op, H.lh]

/-- **The regions** are translated. -/
theorem set (i : Pc4 (Dart N x Y)) :
    z + v ∈ Parts.set M X.Q X.t (ra M F V g r m s X.b) (rb M F V g r m s X.b) X.TT X.CC (mv4 σ i) ↔
    z ∈ Parts.set M X.Q X.t (ra M F V g r m s X.b) (rb M F V g r m s X.b) X.TT X.CC i := by
  rcases i with h | h | h | h
  · exact and_congr (H.cell S h z) (H.noCC S h z)
  · exact and_congr (H.corridor S h z) (H.noCC S h z)
  · refine and_congr (not_congr (S.gen h)) (and_congr (H.TT S h z) (or_congr (S.tri h z) ?_))
    rw [← S.op]
    exact S.tri _ z
  · exact H.junction S h z

lemma cG : X.cF.G (σ h) (z + v) = X.cF.G h z := by
  change eG M F V g A r m s (Dart.ed M X.b (σ h)) (X.gs (σ h)) (z + v) = _
  rw [S.ed, H.gs, S.eG]
  rfl
lemma cV : X.cF.V (σ h) (z + v) = X.cF.V h z + w := by
  change eV M F V g A r m s (Dart.ed M X.b (σ h)) (X.gs (σ h)) (X.vs (σ h)) (z + v) = _
  rw [S.ed, H.gs, H.vs, S.eV]
  rfl
lemma tG : X.tF.G (σ h) (z + v) = X.tF.G h z := by
  change eG M F V g A r m s (Dart.ed M X.b (σ h)) (X.gt (Dart.ed M X.b (σ h))) (z + v) = _
  rw [S.ed, H.gt, S.eG]
  rfl
lemma tV : X.tF.V (σ h) (z + v) = X.tF.V h z + w := by
  change eV M F V g A r m s (Dart.ed M X.b (σ h)) (X.gt (Dart.ed M X.b (σ h)))
    (X.vt (Dart.ed M X.b (σ h))) (z + v) = _
  rw [S.ed, H.gt, H.vt, S.eV]
  rfl

lemma dJ : X.dJ (σ h) = X.dJ h := by
  have k1 : ∀ i, X.n (Dart.tr3 (σ h) i) = X.n (Dart.tr3 h i) := fun i ↦ by rw [S.tr3, H.n]
  have k2 : ∀ i, X.b (Dart.tr3 (σ h) i) = X.b (Dart.tr3 h i) := fun i ↦ by rw [S.tr3, S.b]
  simp only [Build.dJ, k1, k2, H.z]
lemma O : X.O (σ h) = X.O h + v := by
  rw [Build.O, Build.O, H.rep, S.z, S.P, add_right_comm]
lemma γ : X.γ (σ h) = (X.γ h).up w := by
  rw [Build.γ, Build.γ, H.rep, S.pr]

variable (hI : ∀ h, I.G (σ h) = I.G h ∧ I.V (σ h) = I.V h ∧ I.R (σ h) = I.R h)

include hI

lemma jG : I.jF.G (σ h) (z + v) = I.jF.G h z := by
  change (X.γ (σ h)).jG (X.O (σ h)) (X.Λ (X.rep (σ h))) (X.H (X.rep (σ h))) (I.G (X.rep (σ h)))
    (z + v) = (X.γ h).jG (X.O h) (X.Λ (X.rep h)) (X.H (X.rep h)) (I.G (X.rep h)) z
  rw [H.γ S, H.O S, H.rep, H.Λ, H.H, (hI _).1, Aff.jG, Aff.jG, Aff.cX, Aff.cX,
    add_sub_add_right_eq_sub, Aff.up_G]
lemma jV : I.jF.V (σ h) (z + v) = I.jF.V h z + w := by
  change (X.γ (σ h)).jV (X.O (σ h)) (X.Λ (X.rep (σ h))) (X.H (X.rep (σ h))) (X.U (X.rep (σ h)))
    (I.G (X.rep (σ h))) (I.V (X.rep (σ h))) (z + v) = (X.γ h).jV (X.O h) (X.Λ (X.rep h))
    (X.H (X.rep h)) (X.U (X.rep h)) (I.G (X.rep h)) (I.V (X.rep h)) z + w
  rw [H.γ S, H.O S, H.rep, H.Λ, H.H, H.U, (hI _).1, (hI _).2.1, Aff.jV, Aff.jV, Aff.cX, Aff.cX,
    add_sub_add_right_eq_sub, Aff.up_V]

/-- **The pairs in the regions** are translated. -/
theorem fields (i : Pc4 (Dart N x Y)) : let St : PairFam (Dart N x Y) :=
  ⟨sG K F V g r s, sV K F V g A r s⟩
    Parts.fG St X.cF X.tF I.jF (mv4 σ i) (z + v) = Parts.fG St X.cF X.tF I.jF i z ∧
    Parts.fV St X.cF X.tF I.jF (mv4 σ i) (z + v) = Parts.fV St X.cF X.tF I.jF i z + w := by
  rcases i with h | h | h | h
  exacts [⟨S.sG h z r, S.sV h z r⟩, ⟨H.cG S h z, H.cV S h z⟩, ⟨H.tG S h z, H.tV S h z⟩,
    ⟨H.jG S h z hI, H.jV S h z hI⟩]

omit h z in
/-- **The new pair** is translated. -/
theorem pair_per (hΩ : R.Ω = univ) (hc : ∀ z, ∃ i,
    z ∈ Parts.set M X.Q X.t (ra M F V g r m s X.b) (rb M F V g r m s X.b) X.TT X.CC i) {F₂ : ℝ² → ℝ}
    {V₂ : ℝ² → ℝ²} (hF : let St : PairFam (Dart N x Y) := ⟨sG K F V g r s, sV K F V g A r s⟩
      ∀ z ∈ R.Ω, ∀ i, z ∈ Parts.set M X.Q X.t (ra M F V g r m s X.b) (rb M F V g r m s X.b) X.TT
      X.CC i → F₂ z = Parts.fG St X.cF X.tF I.jF i z ∧ V₂ z = Parts.fV St X.cF X.tF I.jF i z)
      (z : ℝ²) : F₂ (z + v) = F₂ z ∧ V₂ (z + v) = V₂ z + w := by
  obtain ⟨i, hi⟩ := hc z
  have u : ∀ z, z ∈ R.Ω := fun z ↦ hΩ ▸ mem_univ z
  obtain ⟨a1, a2⟩ := hF z (u _) i hi
  obtain ⟨b1, b2⟩ := hF (z + v) (u _) (mv4 σ i) ((H.set S z i).2 hi)
  obtain ⟨c1, c2⟩ := H.fields S z hI i
  exact ⟨by rw [a1, b1, c1], by rw [a2, b2, c2]⟩

omit hI in
/-- **The new sets** are translated. -/
theorem NT : z + v ∈ (X.NT (σ h)).Ω ↔ z ∈ (X.NT h).Ω := by
  change phx _ _ _ (z + v) ∈ (X.Rt (Dart.ed M X.b (σ h))).Ω ↔
    phx _ _ _ z ∈ (X.Rt (Dart.ed M X.b h)).Ω
  rw [S.ed, H.Rt, S.dir, S.cut, S.vec, phx_add]
theorem NJ : z + v ∈ (I.NJ (σ h)).Ω ↔ z ∈ (I.NJ h).Ω := by
  change phx _ _ _ (z + v) ∈ (I.R (X.rep (σ h))).Ω ↔ phx _ _ _ z ∈ (I.R (X.rep h)).Ω
  rw [H.rep, (hI _).2.2, H.O S, H.Λ, phx_add]

end Inv

end Build

/-! ### The squares -/

/-- A translation of the mesh by a vector of the grid `2 ^ k ℤ²`. -/
lemma hsq_add {k : ℤ} {w : Fin 2 → ℤ} (hv : ∀ i, v i = 2 ^ k * w i) {j : ℤ} (hj : j ≤ k)
    (n : Fin 2 → ℤ) (z : ℝ²) : z + v ∈ hsq (j, n + sh k w j) ↔ z ∈ hsq (j, n) := by
  have h0 : (0 : ℝ) < 2 ^ j := by positivity
  simp only [hsq, mem_ofPred_eq, funext_iff, pos, Pi.add_apply, PiLp.add_apply]
  refine forall_congr' fun i ↦ ?_
  have e : (z i + v i) / 2 ^ j = z i / 2 ^ j + (sh k w j i : ℤ) := by
    rw [hv, ← sh_real hj w i]
    field_simp
  rw [e, Int.floor_add_intCast, add_left_inj]

lemma hsq_nonempty (c : ℤ × (Fin 2 → ℤ)) : (hsq c).Nonempty := by
  refine ⟨WithLp.toLp 2 fun i ↦ c.2 i * (2 : ℝ) ^ c.1, funext fun i ↦ ?_⟩
  have h0 : (2 : ℝ) ^ c.1 ≠ 0 := by positivity
  change ⌊(c.2 i * (2 : ℝ) ^ c.1) / 2 ^ c.1⌋ = _
  rw [mul_div_cancel_right₀ _ h0, Int.floor_intCast]

/-- The half-open unit square. -/
def cell₀ : Set ℝ² := {z | ∀ i, z i ∈ Ico (0 : ℝ) 1}

lemma lat_apply (k : ℤ × ℤ) : ∀ i, lat 1 k i = 2 ^ (0 : ℤ) * ((![k.1, k.2] i : ℤ) : ℝ) :=
  Fin.forall_fin_two.2 ⟨by simp [lat], by simp [lat]⟩

/-- A small square of the grid is contained in one unit square. -/
lemma hsq_cell {j : ℤ} (hj : j ≤ 0) (n : Fin 2 → ℤ) :
    ∃ k : ℤ × ℤ, ∀ z ∈ hsq (j, n), z - lat 1 k ∈ cell₀ := by
  have key : ∀ i, ∃ k : ℤ, ∀ z ∈ hsq (j, n), z i - k ∈ Ico (0 : ℝ) 1 := fun i ↦ by
    obtain ⟨l, rfl⟩ : ∃ l : ℕ, j = -l := ⟨j.natAbs, by omega⟩
    have h2 : (0 : ℤ) < 2 ^ l := by positivity
    refine ⟨n i / 2 ^ l, fun z hz ↦ ?_⟩
    have h1 : ⌊z i / 2 ^ (-(l : ℤ))⌋ = n i := congrFun hz i
    have e1 : z i / 2 ^ (-(l : ℤ)) = z i * 2 ^ l := by
      rw [zpow_neg, zpow_natCast, div_inv_eq_mul]
    rw [e1, Int.floor_eq_iff] at h1
    have h0 : (0 : ℝ) < 2 ^ l := by positivity
    have a1 : (2 : ℤ) ^ l * (n i / 2 ^ l) ≤ n i := Int.mul_ediv_self_le h2.ne'
    have a2 : n i + 1 ≤ (2 : ℤ) ^ l * (n i / 2 ^ l) + 2 ^ l := by
      have := Int.lt_mul_ediv_self_add (x := n i) h2
      omega
    have b1 : (2 : ℝ) ^ l * ((n i / 2 ^ l : ℤ) : ℝ) ≤ n i := by exact_mod_cast a1
    have b2 : (n i : ℝ) + 1 ≤ 2 ^ l * ((n i / 2 ^ l : ℤ) : ℝ) + 2 ^ l := by exact_mod_cast a2
    constructor
    · refine le_of_mul_le_mul_left ?_ h0
      linarith [h1.1]
    · refine lt_of_mul_lt_mul_left ?_ h0.le
      linarith [h1.2]
  choose k hk using key
  refine ⟨(k 0, k 1), fun z hz ↦ Fin.forall_fin_two.2 ⟨?_, ?_⟩⟩
  · have := hk 0 z hz
    simpa [lat] using this
  · have := hk 1 z hz
    simpa [lat] using this

/-- Two points of the unit square do not differ by a vector of the lattice. -/
lemma cell₀_lat {z : ℝ²} {k : ℤ × ℤ} (h : z ∈ cell₀) (h' : z + lat 1 k ∈ cell₀) : k = 0 := by
  have key : ∀ (t : ℝ) (n : ℤ), t ∈ Ico (0 : ℝ) 1 → t + n ∈ Ico (0 : ℝ) 1 → n = 0 :=
    fun t n h1 h2 ↦ by
    have a1 : (n : ℝ) < 1 := by linarith [h1.1, h2.2]
    have a2 : (-1 : ℝ) < n := by linarith [h1.2, h2.1]
    have b1 : n < 1 := by exact_mod_cast a1
    have b2 : -1 < n := by exact_mod_cast a2
    omega
  refine Prod.ext (key _ _ (h 0) ?_) (key _ _ (h 1) ?_)
  · have := h' 0
    simpa [lat] using this
  · have := h' 1
    simpa [lat] using this

lemma lat_zero : lat 1 0 = 0 := by
  ext i
  revert i
  exact Fin.forall_fin_two.2 ⟨by simp [lat], by simp [lat]⟩
lemma lat_add (k k' : ℤ × ℤ) : lat 1 (k + k') = lat 1 k + lat 1 k' := by
  ext i
  revert i
  exact Fin.forall_fin_two.2 ⟨by simp [lat], by simp [lat]⟩
lemma lat_sub (k k' : ℤ × ℤ) : lat 1 (k - k') = lat 1 k - lat 1 k' := by
  rw [eq_sub_iff_add_eq, ← lat_add, sub_add_cancel]

namespace Build

variable {K₀ ζ d₀ d₁ Yk Rk Rc θ δ' : ℝ} {N₀ : ℕ} {C₁ Cδ' Cs : ℕ → ℝ} {k : Cst}
  {G' : ℕ → ℕ → Pc.Th × ℝ² → ℝ} {W' : ℕ → ℕ → Pc.Th × ℝ² → ℝ²} {Tj : ℝ≥0}
  {X : Build M F V g A r P m s K₀ ζ d₀ d₁ Yk Rk Rc θ δ' N₀ C₁ Cδ' Cs k G' W' Tj} {δj Cj Cδj : ℝ}

variable (X) in
/-- The mesh, the data and the choices are invariant under the lattice `ℤ²`. -/
structure Latt (I : X.Iso δj Cj Cδj) (bV : ℤ × ℤ → ℝ²)
    (σ : ℤ × ℤ → Equiv.Perm (Dart N x Y)) : Prop where
  sym : ∀ k, Sym M F V g A P m s X.b (lat 1 k) (bV k) (σ k)
  inv : ∀ k, X.Inv (lat 1 k) (σ k)
  iso : ∀ k h, I.G (σ k h) = I.G h ∧ I.V (σ k h) = I.V h ∧ I.R (σ k h) = I.R h
  sq : ∀ k h z, z + lat 1 k ∈ hsq (σ k h).q.1.1.1.1 ↔ z ∈ hsq h.q.1.1.1.1
  small : ∀ h : Dart N x Y, ∃ k, ∀ z ∈ hsq h.q.1.1.1.1, z - lat 1 k ∈ cell₀

variable {I : X.Iso δj Cj Cδj} {bV : ℤ × ℤ → ℝ²} {σ : ℤ × ℤ → Equiv.Perm (Dart N x Y)}
  (T : Latt X I bV σ)

/-- The dart of a new set. -/
def nd {D : Set ℝ²} : X.NI D → Dart N x Y := Sum.elim (fun h ↦ h.1) fun h ↦ h.1

include T

/-- The translate of an index. -/
lemma Latt.exists_ix {D D' : Set ℝ²} (k : ℤ × ℤ) (i : X.NI D)
    (hD : ∀ z ∈ hsq (nd i).q.1.1.1.1, z + lat 1 k ∈ D') : ∃ j : X.NI D', nd j = σ k (nd i) ∧
    (∀ z, z + lat 1 k ∈ (I.NS D' j).Ω ↔ z ∈ (I.NS D i).Ω) ∧ (j.isLeft = i.isLeft) := by
  have hs : ∀ h : Dart N x Y,
      (∀ z ∈ hsq h.q.1.1.1.1, z + lat 1 k ∈ D') → hsq (σ k h).q.1.1.1.1 ⊆ D' := fun h hh z hz ↦ by
    have := hh (z - lat 1 k) ((T.sq k h _).1 (by rwa [sub_add_cancel]))
    rwa [sub_add_cancel] at this
  rcases i with ⟨h, ⟨h1, h2⟩, h3⟩ | ⟨h, h1, h3⟩
  · refine ⟨.inl ⟨σ k h, ⟨by rw [(T.sym k).b, h1], fun h' ↦ h2 (((T.sym k).gen h).1 h')⟩, hs h hD⟩,
      rfl, fun z ↦ (T.inv k).NT (T.sym k) h z, rfl⟩
  · exact ⟨.inr ⟨σ k h, by rw [(T.inv k).rep, h1], hs h hD⟩,
      rfl, fun z ↦ (T.inv k).NJ (T.sym k) h z (T.iso k), rfl⟩

omit T in lemma nd_inj {D D' : Set ℝ²} (i : X.NI D) (j : X.NI D') (h : i.isLeft = j.isLeft)
    (h' : nd i = nd j) (i' : X.NI D) (h1 : i'.isLeft = j.isLeft) (h1' : nd i' = nd j) : i = i' := by
  rcases i with ⟨a, ha⟩ | ⟨a, ha⟩ <;> rcases i' with ⟨a', ha'⟩ | ⟨a', ha'⟩ <;>
    rcases j with j | j <;> simp only [Sum.isLeft_inl, Sum.isLeft_inr, reduceCtorEq] at h h1
  all_goals
    have e : a = a' := h'.trans h1'.symm
    subst e
    rfl

/-- **The translates of the new sets of one period cell are disjoint.** -/
theorem Latt.disj (hU : ∀ i i' : X.NI univ, i ≠ i' → Disjoint (I.NS univ i).Ω (I.NS univ i').Ω)
    (i i' : X.NI cell₀) (k k' : ℤ × ℤ) {q : ℝ²} (h : q - lat 1 k ∈ (I.NS cell₀ i).Ω)
    (h' : q - lat 1 k' ∈ (I.NS cell₀ i').Ω) : i = i' ∧ k = k' := by
  obtain ⟨j, a1, a2, a3⟩ := T.exists_ix (D' := univ) k i fun _ _ ↦ mem_univ _
  obtain ⟨j', b1, b2, b3⟩ := T.exists_ix (D' := univ) k' i' fun _ _ ↦ mem_univ _
  have h1 := (a2 _).2 h
  have h2 := (b2 _).2 h'
  rw [sub_add_cancel] at h1 h2
  have e : j = j' := by
    by_contra hne
    exact Set.disjoint_left.1 (hU j j' hne) h1 h2
  subst e
  have hsub : ∀ i : X.NI cell₀, hsq (nd i).q.1.1.1.1 ⊆ cell₀ := fun i ↦ by
    rcases i with i | i
    exacts [i.2.2, i.2.2]
  obtain ⟨z, hz⟩ := hsq_nonempty (nd i).q.1.1.1.1
  have hz1 := (T.sq k _ z).2 hz
  rw [← a1, b1] at hz1
  have hz2 : z + lat 1 (k - k') ∈ hsq (nd i').q.1.1.1.1 := by
    refine (T.sq k' _ _).1 ?_
    rwa [lat_sub, add_assoc, sub_add_cancel]
  have hk := cell₀_lat (hsub i hz) (hsub i' hz2)
  have hk' : k = k' := sub_eq_zero.1 hk
  subst hk'
  refine ⟨?_, rfl⟩
  have e2 : nd i = nd i' := (σ k).injective (a1.symm.trans b1)
  exact nd_inj i i' (a3.symm.trans b3) e2 i' rfl rfl

/-- **The translates of the new sets of one period cell are all new sets.** -/
theorem Latt.all (j : X.NI univ) {q : ℝ²} (hq : q ∈ (I.NS univ j).Ω) :
    ∃ (i : X.NI cell₀) (k : ℤ × ℤ), q - lat 1 k ∈ (I.NS cell₀ i).Ω := by
  obtain ⟨k, hk⟩ := T.small (nd j)
  have e : lat 1 (-k) = -lat 1 k := by
    rw [← zero_sub, lat_sub, lat_zero, zero_sub]
  obtain ⟨i, -, h2, -⟩ := T.exists_ix (D' := cell₀) (-k) j fun z hz ↦ by
    rw [e, ← sub_eq_add_neg]
    exact hk z hz
  refine ⟨i, k, ?_⟩
  rw [sub_eq_add_neg, ← e]
  exact (h2 q).2 hq

end Build

/-! ### The mesh -/

/-- **A translation of the triangulation acts on the darts.** -/
theorem _root_.Confinement.Dyadic.Trans.sym {bV : ℝ²}
    {τ τ' : Idx R.β R.A a₀ → Idx R.β R.A a₀} (S : ScalarOK B a₀ F R Y G g)
    (hZ : ∀ q, ∀ z ∈ Confinement.tri (Y.S q), Z z = V (Y.S q 0) + A q (z - Y.S q 0))
    (T : Trans F V Y G N x v bV τ) (T' : Trans F V Y G N x (-v) (-bV) τ')
    (hZv : ∀ z, Z (z + v) = Z z + bV) (hJ :
    ∀ h h' : Dart N x Y, h'.s₁ = h.s₁ + v → h'.s₂ = h.s₂ + v → P h' = P h ∧ m h' = m h ∧ s h' = s h)
    (hb : ∀ h h' : Dart N x Y, h.vec = h'.vec → b h = b h') :
    Sym M F V g A P m s b v bV (tlP M T T') where
  F := T.F
  V := T.V
  β := T.β
  z _ := rfl
  s₁ _ := rfl
  s₂ _ := rfl
  nxt _ := rfl
  op h := (symm_tl M T T').opp h
  S h i := T.S _ _ _ i
  q h h' := by
    refine ⟨fun e ↦ ?_, fun e ↦ ?_⟩
    · have k : ∀ h : Dart N x Y, ((τ' (tl T h).q.1.1, h.q.1.2), h.q.2) = h.q := fun h ↦ by
        have := congrArg Dart.q ((tlP M T T').left_inv h)
        exact this
      change (tl T h).q = (tl T h').q at e
      have e2 : h.q.1.2 = h'.q.1.2 := congrArg (fun q ↦ q.1.2) e
      have e3 : h.q.2 = h'.q.2 := congrArg (fun q ↦ q.2) e
      rw [← k h, ← k h', e, e2, e3]
    · change ((τ h.q.1.1, h.q.1.2), h.q.2) = ((τ h'.q.1.1, h'.q.1.2), h'.q.2)
      rw [e]
  len := len_tl T
  g := g_tl S T
  A h := by
    have hS : ∀ i, Y.S (tl T h).q i = Y.S h.q i + v := T.S h.q.1.1 h.q.1.2 h.q.2
    have key : ∀ i, A (tl T h).q (Y.S h.q i - Y.S h.q 0) = A h.q (Y.S h.q i - Y.S h.q 0) :=
      fun i ↦ by
      have h1 := hZ (tl T h).q (Y.S (tl T h).q i) (subset_convexHull ℝ _ (mem_range_self i))
      have h2 := hZ h.q (Y.S h.q i) (subset_convexHull ℝ _ (mem_range_self i))
      rw [hS, hS, hZv, T.V, add_sub_add_right_eq_sub, h2] at h1
      have h3 : V (Y.S h.q 0) + A h.q (Y.S h.q i - Y.S h.q 0) + bV =
          V (Y.S h.q 0) + A (tl T h).q (Y.S h.q i - Y.S h.q 0) + bV := by
        rw [h1]
        abel
      exact (add_left_cancel (add_right_cancel h3)).symm
    change A (tl T h).q = A h.q
    refine ContinuousLinearMap.ext fun y ↦ ext_inner_right ℝ fun u ↦ ?_
    have hP := Y.orient_S M.hA M.ha M.ha' M.hβ h.q
    have e : (A (tl T h).q).adjoint u = (A h.q).adjoint u := by
      refine eq_of_sides hP ?_ ?_ <;>
        rw [ContinuousLinearMap.adjoint_inner_left, ContinuousLinearMap.adjoint_inner_left, key]
    rw [← ContinuousLinearMap.adjoint_inner_right, ← ContinuousLinearMap.adjoint_inner_right, e]
  P h := (hJ h (tl T h) rfl rfl).1
  m h := (hJ h (tl T h) rfl rfl).2.1
  s h := (hJ h (tl T h) rfl rfl).2.2
  b h := (hb h (tl T h) (add_sub_add_right_eq_sub _ _ _).symm).symm

/-- The squares are translated. -/
theorem _root_.Confinement.Dyadic.Trans.sq {bV : ℝ²} {τ : Idx R.β R.A a₀ → Idx R.β R.A a₀}
    (M : MeshOK κ K N x Y) (T : Trans F V Y G N x v bV τ) {k : ℤ} {w : Fin 2 → ℤ}
    (hv : ∀ i, v i = 2 ^ k * w i) (hK : ∀ z, a₀ * R.β z ≤ 2 ^ k * R.A) (h : Dart N x Y)
    (z : ℝ²) : (z + v ∈ hsq (tl T h).q.1.1.1.1 ↔ z ∈ hsq h.q.1.1.1.1) ∧ h.q.1.1.1.1.1 + 1 ≤ k := by
  obtain ⟨t', h1, h2, h3⟩ := translate_idx M.hA hv T.β hK h.q.1.1
  have e : τ h.q.1.1 = t' := by
    by_contra hne
    refine not_range_subset M.hA M.ha.le M.ha' M.hβ hne ?_
    rintro _ ⟨l, rfl⟩
    refine ⟨l, ?_⟩
    rw [h1, T.shift h.q.1.1 l]
  refine ⟨?_, h2⟩
  change z + v ∈ hsq (τ h.q.1.1).1.1 ↔ _
  rw [e, h3]
  exact hsq_add hv (by omega) _ z

end Dyadic.Dart

end Confinement
