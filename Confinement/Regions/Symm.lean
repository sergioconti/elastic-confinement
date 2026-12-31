/-
Copyright (c) 2026 Sergio Conti, Francesco Maggi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sergio Conti, Francesco Maggi
-/
import Confinement.Regions.Build
import Confinement.Regions.EdgeData

/-!
# Translations of the mesh and of the data

[CM], Section 7.2, periodicity. `Sym` is a translation by `v` under which the mesh and the data are
invariant, up to a constant `w` for the vectors. It acts on the darts by a permutation `σ`. All
numbers and all fields of the edges and of the junctions are invariant. If a property is invariant,
then the choices can be made invariant as well (`choose_inv`).
-/

open Set Metric Filter Topology
open scoped RealInnerProductSpace NNReal

namespace Confinement

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)

open GFrame (J inner_two)

/-- **Invariant choices.** -/
lemma choose_inv {α β : Type*} {r : α → α → Prop} (hr : Equivalence r) {Q : α → β → Prop}
    (hQ : ∀ a, ∃ b, Q a b) (hi : ∀ a a', r a a' → ∀ b, Q a b → Q a' b) :
    ∃ f : α → β, (∀ a, Q a (f a)) ∧ ∀ a a', r a a' → f a = f a' := by
  let S : Setoid α := ⟨r, hr⟩
  choose f hf using hQ
  refine ⟨fun a ↦ f (Quotient.mk S a).out, fun a ↦ hi _ _ (Quotient.mk_out (s := S) a) _ (hf _),
      fun a a' h ↦ ?_⟩
  exact congrArg f (congrArg Quotient.out (Quotient.sound (s := S) h))

/-- The change of the constant of the vector. -/
def Aff.up (w : ℝ²) (γ : Aff) : Aff := ⟨γ.p, γ.c, γ.ω, γ.b + w⟩

lemma Aff.up_G (w : ℝ²) (γ : Aff) (g₀ : ℝ) (y : ℝ²) : (γ.up w).G g₀ y = γ.G g₀ y := rfl
lemma Aff.up_V (w : ℝ²) (γ : Aff) (g₀ : ℝ) (v₀ y : ℝ²) : (γ.up w).V g₀ v₀ y = γ.V g₀ v₀ y + w := by
  simp only [Aff.V, Aff.v, Aff.up]
  abel

namespace SiteJet

/-- The translate of a jet. -/
def mv (v w : ℝ²) (a : SiteJet) : SiteJet := ⟨a.x + v, a.p, a.f, a.v + w, a.w⟩

variable (v w : ℝ²) (r : ℝ) (a b : SiteJet) (O : ℝ²) (G : ℝ) (Z g : ℝ²) (ω : ℝ)

lemma mv_fG : (a.mv v w).fG r (O + v) G = a.fG r O G := by
  simp only [fG, mv, add_sub_add_right_eq_sub]

lemma mv_fZ : (a.mv v w).fZ r (O + v) G (Z + w) = a.fZ r O G Z + w := by
  simp only [fZ, mv, add_sub_add_right_eq_sub]
  module

lemma mv_fZ' : (a.mv v w).fZ r (O + v) G Z = a.fZ r O G Z + (1 - r ^ 2) • w := by
  simp only [fZ, mv, add_sub_add_right_eq_sub]
  module

lemma mv_aff : aff r (a.mv v w) (O + v) G (Z + w) g ω = (aff r a O G Z g ω).up w := by
  simp only [aff, Aff.up, mv_fG, mv_fZ]
  rfl

lemma mv_rel : rel r (a.mv v w) (b.mv v w) (O + v) G g = rel r a b O G g := by
  have h1 : dW (a.mv v w) (b.mv v w) = dW a b := by
    simp only [dW, mv]
  have h2 : axis r (a.mv v w) (b.mv v w) (O + v) G 0 g = axis r a b O G 0 g := by
    rw [axis, axis, mv_fZ', mv_fZ', mv_fG, mv_fG, add_sub_add_right_eq_sub]
    rfl
  simp only [rel, mv_fG, h1, h2]
  rfl

lemma mv_rot (c : ℝ) : (a.mv v w).rot c = (a.rot c).mv v w := rfl

end SiteJet

namespace Dyadic.Dart

variable {a₀ κ K : ℝ} {R : Region} {N : ℕ} {x : Key × ℕ → ℝ} {Y : Coord R.β R.A a₀}

/-- **A translation** by `v` under which the mesh and the data are invariant. -/
structure Sym (M : MeshOK κ K N x Y) (F : ℝ² → ℝ) (V : ℝ² → ℝ²) (g : Fc R.β R.A a₀ → ℝ²)
    (A : Fc R.β R.A a₀ → ℝ² →L[ℝ] ℝ²) (P : Dart N x Y → ℝ²) (m s : Dart N x Y → ℝ)
    (b : Dart N x Y → Bool) (v w : ℝ²) (σ : Equiv.Perm (Dart N x Y)) : Prop where
  F : ∀ z, F (z + v) = F z
  V : ∀ z, V (z + v) = V z + w
  β : ∀ z, R.β (z + v) = R.β z
  z : ∀ h, (σ h).z = h.z + v
  s₁ : ∀ h, (σ h).s₁ = h.s₁ + v
  s₂ : ∀ h, (σ h).s₂ = h.s₂ + v
  nxt : ∀ h, σ h.nxt = (σ h).nxt
  op : ∀ h, σ (h.op M) = (σ h).op M
  S : ∀ h i, Y.S (σ h).q i = Y.S h.q i + v
  q : ∀ h h', (σ h).q = (σ h').q ↔ h.q = h'.q
  len : ∀ h, (σ h).len = h.len
  g : ∀ h, g (σ h).q = g h.q
  A : ∀ h, A (σ h).q = A h.q
  P : ∀ h, P (σ h) = P h
  m : ∀ h, m (σ h) = m h
  s : ∀ h, s (σ h) = s h
  b : ∀ h, b (σ h) = b h

section

variable {M : MeshOK κ K N x Y} {F : ℝ² → ℝ} {V : ℝ² → ℝ²} {g : Fc R.β R.A a₀ → ℝ²}
  {A : Fc R.β R.A a₀ → ℝ² →L[ℝ] ℝ²} {P : Dart N x Y → ℝ²}
  {m s : Dart N x Y → ℝ} {b : Dart N x Y → Bool} {v w v' w' : ℝ²} {σ σ' : Equiv.Perm (Dart N x Y)}

lemma Sym.refl : Sym M F V g A P m s b 0 0 1 := by
  constructor <;> simp

lemma Sym.symm (S : Sym M F V g A P m s b v w σ) : Sym M F V g A P m s b (-v) (-w) σ⁻¹ := by
  have e : ∀ h, σ (σ⁻¹ h) = h := fun h ↦ σ.apply_symm_apply h
  have k : ∀ {E : Type} {f : Dart N x Y → E}, (∀ h, f (σ h) = f h) → ∀ h, f (σ⁻¹ h) = f h :=
    fun {E f} H h ↦ by
    have := H (σ⁻¹ h)
    rw [e] at this
    exact this.symm
  have k' : ∀ {f : Dart N x Y → ℝ²}, (∀ h, f (σ h) = f h + v) → ∀ h, f (σ⁻¹ h) = f h + -v :=
    fun {f} H h ↦ by
    have := H (σ⁻¹ h)
    rw [e] at this
    rw [this, add_neg_cancel_right]
  exact
    { F := fun z ↦ by rw [← S.F, neg_add_cancel_right]
      V := fun z ↦ by
        have := S.V (z + -v)
        rw [neg_add_cancel_right] at this
        rw [this, add_neg_cancel_right]
      β := fun z ↦ by rw [← S.β, neg_add_cancel_right]
      z := k' S.z
      s₁ := k' S.s₁
      s₂ := k' S.s₂
      nxt := fun h ↦ by rw [Equiv.Perm.inv_eq_iff_eq, S.nxt, e]
      op := fun h ↦ by rw [Equiv.Perm.inv_eq_iff_eq, S.op, e]
      S := fun h i ↦ k' (f := fun h ↦ Y.S h.q i) (fun h ↦ S.S h i) h
      q := fun h h' ↦ by rw [← S.q, e, e]
      len := k S.len
      g := k (f := fun h ↦ g h.q) S.g
      A := k (f := fun h ↦ A h.q) S.A
      P := k S.P
      m := k S.m
      s := k S.s
      b := k S.b }

lemma Sym.trans (S : Sym M F V g A P m s b v w σ)
    (S' : Sym M F V g A P m s b v' w' σ') : Sym M F V g A P m s b (v + v') (w + w') (σ' * σ) :=
  { F := fun z ↦ by rw [← add_assoc, S'.F, S.F]
    V := fun z ↦ by rw [← add_assoc, S'.V, S.V, add_assoc]
    β := fun z ↦ by rw [← add_assoc, S'.β, S.β]
    z := fun h ↦ by rw [Equiv.Perm.mul_apply, S'.z, S.z, add_assoc]
    s₁ := fun h ↦ by rw [Equiv.Perm.mul_apply, S'.s₁, S.s₁, add_assoc]
    s₂ := fun h ↦ by rw [Equiv.Perm.mul_apply, S'.s₂, S.s₂, add_assoc]
    nxt := fun h ↦ by rw [Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, S.nxt, S'.nxt]
    op := fun h ↦ by rw [Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, S.op, S'.op]
    S := fun h i ↦ by rw [Equiv.Perm.mul_apply, S'.S, S.S, add_assoc]
    q := fun h h' ↦ by rw [Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, S'.q, S.q]
    len := fun h ↦ by rw [Equiv.Perm.mul_apply, S'.len, S.len]
    g := fun h ↦ by rw [Equiv.Perm.mul_apply, S'.g, S.g]
    A := fun h ↦ by rw [Equiv.Perm.mul_apply, S'.A, S.A]
    P := fun h ↦ by rw [Equiv.Perm.mul_apply, S'.P, S.P]
    m := fun h ↦ by rw [Equiv.Perm.mul_apply, S'.m, S.m]
    s := fun h ↦ by rw [Equiv.Perm.mul_apply, S'.s, S.s]
    b := fun h ↦ by rw [Equiv.Perm.mul_apply, S'.b, S.b] }

variable (M F V g A P m s b) in
/-- Two darts are translates of each other. -/
def Orb (h h' : Dart N x Y) : Prop := ∃ v w σ, Sym M F V g A P m s b v w σ ∧ σ h = h'

variable (M F V g A P m s b) in lemma orb_equiv : Equivalence (Orb M F V g A P m s b) :=
  ⟨fun _ ↦ ⟨0, 0, 1, Sym.refl, rfl⟩, fun {h h'} ⟨v, w, σ, S, e⟩ ↦
    ⟨_, _, _, S.symm, by rw [← e]; exact σ.symm_apply_apply h⟩, fun ⟨_, _, _, S, e⟩
    ⟨_, _, _, S', e'⟩ ↦ ⟨_, _, _, S.trans S', by rw [Equiv.Perm.mul_apply, e, e']⟩⟩

end

lemma _root_.Confinement.phG_up (v w z : ℝ²) (γ : Aff) (t C : ℝ²) (ℓ D : ℝ)
    (g' : ℝ² → ℝ) : phG (γ.up w) t (C + v) ℓ D g' (z + v) = phG γ t C ℓ D g' z := by
  rw [phG, phG, add_sub_add_right_eq_sub, Aff.up_G]
lemma _root_.Confinement.phV_up (v w z : ℝ²) (γ : Aff) (t C : ℝ²) (ℓ D : ℝ) (g' : ℝ² → ℝ)
    (v' : ℝ² → ℝ²) : phV (γ.up w) t (C + v) ℓ D g' v' (z + v) = phV γ t C ℓ D g' v' z + w := by
  rw [phV, phV, add_sub_add_right_eq_sub, Aff.up_V]

namespace Sym

variable {M : MeshOK κ K N x Y} {F : ℝ² → ℝ} {V : ℝ² → ℝ²} {g : Fc R.β R.A a₀ → ℝ²}
  {A : Fc R.β R.A a₀ → ℝ² →L[ℝ] ℝ²} {P : Dart N x Y → ℝ²}
  {m s : Dart N x Y → ℝ} {b : Dart N x Y → Bool} {v w : ℝ²} {σ : Equiv.Perm (Dart N x Y)}
  (S : Sym M F V g A P m s b v w σ) (h h₀ e : Dart N x Y) (z O : ℝ²) (r : ℝ)

include S

/-! ### The edges -/

lemma vec : (σ h).vec = h.vec := by rw [Dart.vec, Dart.vec, S.s₁, S.s₂, add_sub_add_right_eq_sub]
lemma dir : (σ h).dir = h.dir := by rw [Dart.dir, Dart.dir, S.vec]
lemma cut : (σ h).cut m = h.cut m + v := by
  rw [Dart.cut, Dart.cut, cutPt, cutPt, S.vec, S.m, S.s₁]
  abel
lemma lu : (σ h).lu = h.lu := by rw [Dart.lu, Dart.lu, S.s₁, S.β]
lemma β₁ : R.β (σ h).s₁ = R.β h.s₁ := by rw [S.s₁, S.β]
lemma gen : ((σ h).op M).q = (σ h).q ↔ (h.op M).q = h.q := by rw [← S.op, S.q]
lemma ed : Dart.ed M b (σ h) = σ (Dart.ed M b h) := by
  rw [Dart.ed, Dart.ed, S.b]
  cases b h
  · exact (S.op h).symm
  · rfl
lemma sg : Dart.sg b (σ h) = Dart.sg b h := by rw [Dart.sg, Dart.sg, S.b]
lemma tr3 (i : Fin 3) : Dart.tr3 (σ h) i = σ (Dart.tr3 h i) := by
  fin_cases i
  · rfl
  · exact (S.nxt h).symm
  · change (σ h).nxt.nxt = σ h.nxt.nxt
    rw [S.nxt, S.nxt]

lemma jet : (σ h).jet K F V = (h.jet K F V).mv v w := by
  rw [Dart.jet, Dart.jet, S.s₁, sjet, sjet, grad_add S.F, S.F, S.V, S.β, crot_add S.F S.V]
  rfl
lemma ja : (σ h).ja K F V s = (h.ja K F V s).mv v w := by
  rw [Dart.ja, Dart.ja, S.jet, S.β₁, S.s]
  rfl
lemma val : (σ h).val F g (O + v) = h.val F g O := by
  rw [Dart.val, Dart.val, S.S, S.F, S.g, add_sub_add_right_eq_sub]
lemma valZ : (σ h).valZ V A (O + v) = h.valZ V A O + w := by
  rw [Dart.valZ, Dart.valZ, S.S, S.V, S.A, add_sub_add_right_eq_sub]
  abel
lemma rot : (σ h).rot g A = h.rot g A := by rw [Dart.rot, Dart.rot, S.A, S.g]
lemma slp : Dart.slp M g (σ h) = Dart.slp M g h := by rw [Dart.slp, Dart.slp, ← S.op, S.g, S.g]
lemma jmp : Dart.jmp M g (σ h) = Dart.jmp M g h := by
  rw [Dart.jmp, Dart.jmp, ← S.op, S.g, S.g, S.dir]
lemma rtm : Dart.rtm M g A (σ h) = Dart.rtm M g A h := by
  rw [Dart.rtm, Dart.rtm, ← S.op, S.rot, S.rot]

/-- **The numbers of an edge** are invariant. -/
lemma nums : Dart.nums M F V g r m s (σ h) = Dart.nums M F V g r m s h := by
  rw [Dart.nums, Dart.nums, relC, relC, S.dir, S.vec, S.β₁, S.ja, ← S.nxt, S.ja, S.cut, S.val,
    S.slp, SiteJet.mv_rel]
lemma dd : Dart.dd M g r (σ h) = Dart.dd M g r h := by rw [Dart.dd, Dart.dd, S.jmp, S.β₁]
lemma gam : Dart.gam M F V g A r m s (σ h) = (Dart.gam M F V g A r m s h).up w := by
  rw [Dart.gam, Dart.gam, S.ja, S.cut, S.val, S.valZ, S.slp, S.rtm, SiteJet.mv_aff]
lemma eu : Dart.eu m (σ h) (z + v) = Dart.eu m h z := by
  rw [Dart.eu, Dart.eu, S.vec, S.dir, S.cut, add_sub_add_right_eq_sub]

lemma eG (g' : ℝ² → ℝ) :
    Dart.eG M F V g A r m s (σ h) g' (z + v) = Dart.eG M F V g A r m s h g' z := by
  rw [Dart.eG, Dart.eG, S.gam, S.dir, S.cut, S.vec, S.β₁, phG_up]
lemma eV (g' : ℝ² → ℝ) (v' : ℝ² → ℝ²) :
    Dart.eV M F V g A r m s (σ h) g' v' (z + v) = Dart.eV M F V g A r m s h g' v' z + w := by
  rw [Dart.eV, Dart.eV, S.gam, S.dir, S.cut, S.vec, S.β₁, phV_up]

/-- The pairs of the sites. -/
lemma sG : Dart.sG K F V g r s (σ h) (z + v) = Dart.sG K F V g r s h z := by
  rw [Dart.sG, Dart.sG, S.ja, S.val, SiteJet.mv_fG]
lemma sV : Dart.sV K F V g A r s (σ h) (z + v) = Dart.sV K F V g A r s h z + w := by
  rw [Dart.sV, Dart.sV, S.ja, S.val, S.valZ, SiteJet.mv_fZ]

/-! ### The rulings -/

lemma mm (ν : ℝ) : Dart.mm M F V g r m s (σ h) ν = Dart.mm M F V g r m s h ν := by
  rw [Dart.mm, Dart.mm, S.nums, S.dd]
lemma mB (ν : ℝ) : Dart.mB M F V g r m s (σ h) ν = Dart.mB M F V g r m s h ν := by
  simp only [Dart.mB, S.nums, S.dd]
lemma tB : Dart.tB M F V g r m s (σ h) = Dart.tB M F V g r m s h := by
  simp only [Dart.tB, S.nums]
lemma nA (ν : ℝ) : Dart.nA M F V g r m s (σ h) ν = Dart.nA M F V g r m s h ν := by
  rw [Dart.nA, Dart.nA, S.dir, S.mm]
lemma nB (ν : ℝ) : Dart.nB M F V g r m s (σ h) ν = Dart.nB M F V g r m s h ν := by
  rw [Dart.nB, Dart.nB, S.dir, S.mB, S.tB]
lemma fA (K₀ ν : ℝ) :
    Dart.fA M F V g r m s K₀ (σ h) ν (z + v) = Dart.fA M F V g r m s K₀ h ν z := by
  rw [Dart.fA, Dart.fA, S.nA, S.cut, add_sub_add_right_eq_sub, S.nums, S.vec]
lemma fB (K₀ ν : ℝ) :
    Dart.fB M F V g r m s K₀ (σ h) ν (z + v) = Dart.fB M F V g r m s K₀ h ν z := by
  simp only [Dart.fB]
  rw [S.nB, S.cut, add_sub_add_right_eq_sub, S.nums, S.vec]
lemma ra : Dart.ra M F V g r m s b (σ h) = Dart.ra M F V g r m s b h := by
  rw [Dart.ra, Dart.ra, S.b, ← S.op, S.nA, S.nB]
lemma rb : Dart.rb M F V g r m s b (σ h) = Dart.rb M F V g r m s b h := by
  rw [Dart.rb, Dart.rb, S.b, ← S.op, S.nA, S.nB]
lemma ga (K₀ : ℝ) : Dart.ga M F V g r m s K₀ b (σ h) (z + v) = Dart.ga M F V g r m s K₀ b h z := by
  rw [Dart.ga, Dart.ga, S.b, ← S.op, S.fA, S.fB]
lemma gb (K₀ : ℝ) : Dart.gb M F V g r m s K₀ b (σ h) (z + v) = Dart.gb M F V g r m s K₀ b h z := by
  rw [Dart.gb, Dart.gb, S.b, ← S.op, S.fA, S.fB]

/-! ### The junctions -/

lemma pr : Dart.pr K F V g A r P s (σ h₀) (σ h) = (Dart.pr K F V g A r P s h₀ h).up w := by
  rw [Dart.pr, Dart.pr, S.ja, S.z, S.P, add_right_comm, S.val, S.valZ, S.g, S.rot, SiteJet.mv_aff]
lemma sAff (Λ H U : ℝ) :
    Dart.sAff K F V g r P s Λ H U (σ h₀) (σ h) = Dart.sAff K F V g r P s Λ H U h₀ h := by
  rw [Dart.sAff, Dart.sAff, S.ja, S.ja, S.z, S.P, add_right_comm, S.val, S.g, SiteJet.mv_rel]

lemma inFrame {Λ H U : ℝ} {g' : ℝ² → ℝ} {v' : ℝ² → ℝ²} {X : ℝ²} {Jg : ℝ}
    {Jv : ℝ²} (H' : InFrame M F V g A r P m s Λ H U h₀ e g' v' X Jg Jv) :
    InFrame M F V g A r P m s Λ H U (σ h₀) (σ e) g' v' X Jg Jv := by
  obtain ⟨h1, h2⟩ := H'
  have e1 : (σ h₀).z + P (σ h₀) + Λ • X = h₀.z + P h₀ + Λ • X + v := by
    rw [S.z, S.P]
    abel
  rw [InFrame, e1, S.gam, S.dir, S.cut, S.vec, S.β₁, phG_up, phV_up, S.pr, Aff.up_G, Aff.up_V, h1,
    h2]
  exact ⟨rfl, rfl⟩

omit h h₀ e z O r in
/-- The third site. -/
lemma s₃ (h : Dart N x Y) : (σ h).s₃ = h.s₃ + v := by
  have := S.s₂ h.nxt
  rw [S.nxt] at this
  exact this

lemma xE (Λ : ℝ) (X : ℝ²) : Dart.xE P m Λ (σ h₀) (σ e) X = Dart.xE P m Λ h₀ e X := by
  rw [Dart.xE, Dart.xE, S.vec, S.dir, S.cut, S.z, S.P]
  congr 2
  abel

omit h h₀ e z O r in lemma ja_iff {h h' : Dart N x Y} :
    h.ja K F V s = (σ h').ja K F V s ↔ (σ⁻¹ h).ja K F V s = h'.ja K F V s := by
  have h1 := S.ja (σ⁻¹ h)
  rw [show σ (σ⁻¹ h) = h from σ.apply_symm_apply h] at h1
  rw [h1, S.ja]
  constructor
  · intro H
    have k : ∀ a b : SiteJet, a.mv v w = b.mv v w → a = b := by
      rintro ⟨a1, a2, a3, a4, a5⟩ ⟨b1, b2, b3, b4, b5⟩ H
      simpa only [SiteJet.mv, SiteJet.mk.injEq, add_left_inj] using H
    exact k _ _ H
  · intro H
    rw [H]

omit h z O in lemma stripAt {Λ H U : ℝ} {g' : ℝ² → ℝ} {v' : ℝ² → ℝ²} {n : ℕ}
    {Rk : ℝ} {G' : ℕ → Pc.Th × ℝ² → ℝ} {W' : ℕ → Pc.Th × ℝ² → ℝ²} {z : Jn.ZS}
    (St : StripAt M F V g A r P m s Λ H U h₀ e g' v' n Rk G' W' z) :
    StripAt M F V g A r P m s Λ H U (σ h₀) (σ e) g' v' n Rk G' W' z := by
  have k : ∀ h', Dart.sAff K F V g r P s Λ H U (σ h₀) h' =
      Dart.sAff K F V g r P s Λ H U h₀ (σ⁻¹ h') := fun h' ↦ by
    have := S.sAff (σ⁻¹ h') h₀ r Λ H U
    rwa [show σ (σ⁻¹ h') = h' from σ.apply_symm_apply h'] at this
  refine ⟨fun k hk p h1 h2 h3 X h4 ↦ S.inFrame h₀ e r (St.mid k hk p h1 h2 h3 X h4),
    fun p h1 h2 X h3 h' h4 ↦ ?_, fun p h1 h2 X j hj h3 h' h4 ↦ ?_⟩
  · rw [k]
    exact St.left p h1 h2 X h3 _ (S.ja_iff.1 h4)
  · rw [k]
    rw [← S.nxt] at h4
    exact St.right p h1 h2 X j hj h3 _ (S.ja_iff.1 h4)

omit h z O in lemma stripPos {Λ ν w' Yk : ℝ} {n : ℕ} {Rk : ℝ} {z : Jn.ZS} (St : StripPos M F V g r P
    m s Λ h₀ e ν w' Yk n Rk z) : StripPos M F V g r P m s Λ (σ h₀) (σ e) ν w' Yk n Rk z := by
  simp only [StripPos, S.nums, S.dd, S.xE]
  exact St

omit h h₀ z O r in
lemma teeth {d₀ d₁ : ℝ} {n : ℕ} (H : Teeth d₀ d₁ e n) : Teeth d₀ d₁ (σ e) n := by
  rw [Teeth, S.vec, S.lu]
  exact H

omit h h₀ z O in lemma hasSided {K₀ ζ Yk Cs ν : ℝ} {n : ℕ} {g' : ℝ² → ℝ}
    {v' : ℝ² → ℝ²} (H : HasSided M F V g r m s K₀ ζ n Yk Cs e ν g' v') :
    HasSided M F V g r m s K₀ ζ n Yk Cs (σ e) ν g' v' := by
  simp only [HasSided, S.nums, S.dd]
  exact H

omit h h₀ z O in lemma tentPar {K₀ : ℝ} {n : ℕ} {k : Cst} {T : Th k}
    (H : TentPar M F V g r m s K₀ e n T) : TentPar M F V g r m s K₀ (σ e) n T := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14⟩ := H
  constructor <;> (try simp only [S.nums, S.m, S.tB]) <;> assumption

omit h h₀ z O in
/-- **The data of an edge** can be used for its translates. -/
lemma edgeData {K₀ ζ Yk θ δ' Cs C₁ Cδ' : ℝ} {k : Cst} {n : ℕ} {gs : ℝ → ℝ² → ℝ}
    {vs : ℝ → ℝ² → ℝ²} {T : Th k} {Φ : ℝ² ≃ₜ ℝ²} {gt : ℝ² → ℝ} {vt : ℝ² → ℝ²} {Rt : Region}
    (H : EdgeData M F V g r m s K₀ ζ Yk θ δ' Cs C₁ Cδ' e n gs vs T Φ gt vt Rt) :
    EdgeData M F V g r m s K₀ ζ Yk θ δ' Cs C₁ Cδ' (σ e) n gs vs T Φ gt vt Rt := by
  have hq := S.gen e
  refine ⟨fun ν hν ↦ S.hasSided e r (H.strip ν hν), fun h ↦ H.art (hq.1 h),
    fun h ↦ S.tentPar e r (H.par fun h' ↦ h (hq.2 h')), fun h ↦ ?_, fun h ↦ ?_,
    fun h ↦ H.width fun h' ↦ h (hq.2 h')⟩
  · simp only [S.nums, S.dd]
    exact H.ret fun h' ↦ h (hq.2 h')
  · simp only [S.nums, S.dd]
    exact H.strand fun h' ↦ h (hq.2 h')

omit h z O e in
/-- **The data of a junction** can be used for its translates. -/
lemma junOK {K₀ d₀ Yk Rk Rc : ℝ} {G' : ℕ → ℕ → Pc.Th × ℝ² → ℝ} {W' : ℕ → ℕ → Pc.Th × ℝ² → ℝ²}
    {Tj : ℝ≥0} {n : Dart N x Y → ℕ} {gs : Dart N x Y → ℝ² → ℝ} {vs : Dart N x Y → ℝ² → ℝ²}
    (hn : ∀ h, n (σ h) = n h) (hg : ∀ h, gs (σ h) = gs h) (hv : ∀ h, vs (σ h) = vs h)
    {Λ H U : ℝ} {z : Fin 3 → Jn.ZS} {Gf : ℝ² → ℝ} {Vf : ℝ² → ℝ²}
    (O : JunOK M F V g A r P m s K₀ d₀ Yk Rk Rc G' W' Tj b n gs vs h₀ Λ H U z Gf Vf) :
    JunOK M F V g A r P m s K₀ d₀ Yk Rk Rc G' W' Tj b n gs vs (σ h₀) Λ H U z Gf Vf := by
  have hc : ch K d₀ (σ h₀) = ch K d₀ h₀ := by rw [ch, ch, S.lu, S.len]
  refine ⟨O.Λ_pos, O.H_pos, O.U_pos, ?_, fun i ↦ ?_, fun i ↦ ?_, O.num, fun i ↦ ?_, ?_, ?_, ?_⟩
  · rw [S.β₁, S.len, hc]
    exact O.units
  · simp only [S.tr3, S.ed, hn, hg, hv]
    exact S.stripAt h₀ _ r (O.strip i)
  · simp only [S.tr3, S.ed, S.sg, S.nums, hn]
    exact S.stripPos h₀ _ r (O.pos i)
  · simp only [S.tr3, hn]
    exact O.rad i
  · simp only [S.tr3, hn, S.b]
    exact O.corners
  · simp only [S.tr3, hn, S.b]
    exact O.shape
  · simp only [S.tr3, hn, S.b]
    exact O.filled

omit h h₀ e z O in
/-- **The corners of the junctions** are translated. -/
lemma corner {K₀ : ℝ} {Q t : Dart N x Y → ℝ²}
    (hQ : Q = rQ (fun h ↦ h.z + P h) (Dart.ra M F V g r m s b) (Dart.rb M F V g r m s b) (fun h ↦
    -Dart.ga M F V g r m s K₀ b h (h.z + P h)) (fun h ↦ -Dart.gb M F V g r m s K₀ b h (h.z + P h)))
    (ht : t = rt Q) (h : Dart N x Y) : Q (σ h) = Q h + v ∧ t (σ h) = t h := by
  have o : ∀ h, (σ h).z + P (σ h) = h.z + P h + v := fun h ↦ by rw [S.z, S.P, add_right_comm]
  have k : ∀ h, Q (σ h) = Q h + v := fun h ↦ by
    rw [hQ, rQ, rQ]
    rw [← S.nxt, ← S.nxt, o, o, S.ga, S.gb, S.ra, S.rb]
    abel
  refine ⟨k h, ?_⟩
  rw [ht, rt, rt, ← S.nxt, k, k, add_sub_add_right_eq_sub]

end Sym

end Dyadic.Dart

end Confinement
