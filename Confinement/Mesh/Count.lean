/-
Copyright (c) 2026 Sergio Conti, Francesco Maggi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sergio Conti, Francesco Maggi
-/
import Confinement.Mesh.Lengths
import Confinement.Mesh.Second

/-!
# Bounds for the number of triangles at a point

The number of triangles which contain a point is bounded, and the lengths of their edges are
comparable, with absolute constants. The distance between different sites is comparable to the
length of the edges.
-/

open Set Metric
open scoped RealInnerProductSpace

namespace Confinement

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)

open GFrame (J inner_two)

section

variable {N : ℕ} {P : Fin 3 → ℝ²} {t : Fin 3 → ℕ → ℝ} {c : ℝ}

lemma lam_sp (h : Sited c N P t) (l : Fin 3) (i : ℕ) : lam P (l + 2) (sp P t l i) = t l i := by
  rw [sp, lam_line, lam_vertex h.orient, lam_vertex h.orient, ite_eq_right (by revert l; decide),
    ite_eq_left rfl]
  ring

/-- **The sites are separated.** -/
theorem sites_sep (h : Sited c N P t) {D : ℝ} (hD : ∀ x ∈ tri P, ∀ y ∈ tri P, dist x y ≤ D)
    {u a : ℝ²} (hu : u ∈ sites N P t) (ha : a ∈ sites N P t) (hne : u ≠ a) : c ≤ D * dist u a := by
  have fin : ∀ b ∈ sites N P t, c ≤ ⟪u - a, u - b⟫ → c ≤ D * dist u a := fun b hb hc ↦ by
    refine (hc.trans (real_inner_le_norm _ _)).trans ?_
    rw [mul_comm, dist_eq_norm]
    gcongr
    rw [← dist_eq_norm]
    exact hD _ (sites_subset h hu) _ (sites_subset h hb)
  obtain ⟨⟨l, i⟩, rfl⟩ := ha
  have hi : (i : ℕ) ≤ N := by omega
  change u ≠ sp P t l i at hne
  by_cases h1 : u = sp P t l (i + 1)
  · -- use the preceding interval
    have hlt := h.lt l i hi
    rcases Nat.eq_zero_or_pos (i : ℕ) with h0 | h0
    · have e : sp P t (l + 2) (N + 1) = sp P t l i := by
        rw [sp_corner h, h0, (by decide : ∀ l : Fin 3, l + 2 + 1 = l) l]
      have hn : u ≠ sp P t (l + 2) N := fun e' ↦ by
        have k1 := sp_mem_side h (l + 2) N
        rw [← e', h1, lam_sp h, ← h.zero l] at k1
        rw [h0] at hlt k1
        exact hlt.ne' k1
      have := h.inner_ge (l := l + 2) le_rfl hu hn (by rwa [e])
      rw [e, real_inner_comm] at this
      exact fin _ (sp_mem h _ (by omega)) this
    · have e : (i : ℕ) - 1 + 1 = i := by omega
      have hn : u ≠ sp P t l (i - 1) := fun e' ↦ by
        have k1 := congrArg (lam P (l + 2)) e'
        rw [h1, lam_sp h, lam_sp h] at k1
        have k2 := h.lt l (i - 1) (by omega)
        rw [e] at k2
        linarith
      have := h.inner_ge (l := l) (i := i - 1) (by omega) hu hn (by rwa [e])
      rw [e, real_inner_comm] at this
      exact fin _ (sp_mem h _ (by omega)) this
  · exact fin _ (sp_mem h _ (by omega)) (h.inner_ge hi hu hne h1)

/-- The area of a triangle and its circumradius. -/
lemma area_radius {z s a b : ℝ²} (h1 : gap s a z = 0) (h2 : gap s b z = 0) :
    4 * dist z s ^ 2 * cr (a - s) (b - s) ^ 2 = dist a s ^ 2 * dist b s ^ 2 * dist a b ^ 2 := by
  simp only [gap, dist_sq_two] at h1 h2
  simp only [cr, dist_sq_two, PiLp.sub_apply]
  obtain ⟨x, hx⟩ : ∃ x, x = z 0 - s 0 := ⟨_, rfl⟩
  obtain ⟨y, hy⟩ : ∃ y, y = z 1 - s 1 := ⟨_, rfl⟩
  obtain ⟨p, hp⟩ : ∃ p, p = a 0 - s 0 := ⟨_, rfl⟩
  obtain ⟨p', hp'⟩ : ∃ p', p' = a 1 - s 1 := ⟨_, rfl⟩
  obtain ⟨r, hr⟩ : ∃ r, r = b 0 - s 0 := ⟨_, rfl⟩
  obtain ⟨r', hr'⟩ : ∃ r', r' = b 1 - s 1 := ⟨_, rfl⟩
  have e1 : a 0 - b 0 = p - r := by rw [hp, hr]; ring
  have e2 : a 1 - b 1 = p' - r' := by rw [hp', hr']; ring
  have k1 : p ^ 2 + p' ^ 2 = 2 * (x * p + y * p') := by
    rw [hx, hy, hp, hp']
    linear_combination h1
  have k2 : r ^ 2 + r' ^ 2 = 2 * (x * r + y * r') := by
    rw [hx, hy, hr, hr']
    linear_combination h2
  rw [e1, e2, ← hx, ← hy, ← hp, ← hp', ← hr, ← hr']
  -- the circumcenter by Cramer's rule
  have k3 : 2 * x * (p * r' - p' * r) = (p ^ 2 + p' ^ 2) * r' - (r ^ 2 + r' ^ 2) * p' := by
    linear_combination (-r') * k1 + p' * k2
  have k4 : 2 * y * (p * r' - p' * r) = (r ^ 2 + r' ^ 2) * p - (p ^ 2 + p' ^ 2) * r := by
    linear_combination r * k1 - p * k2
  have k5 : 4 * (x ^ 2 + y ^ 2) * (p * r' - p' * r) ^ 2 =
      (2 * x * (p * r' - p' * r)) ^ 2 + (2 * y * (p * r' - p' * r)) ^ 2 := by ring
  rw [k5, k3, k4]
  ring

end

namespace Dyadic

lemma length_mesh : ∀ r b, (meshOf r b).length ≤ 1000 := by decide +kernel

variable {β : ℝ² → ℝ} {A₀ a₀ : ℝ}

lemma tri_T_subset (t : Idx β A₀ a₀) : tri (T β A₀ a₀ t) ⊆ sq t.1.1.1 t.1.1.2 :=
  tri_piece_subset _ _

lemma level_le (hA : 0 < A₀) (ha : 0 < a₀) (ha' : a₀ < 1 / 2)
    (hβ : ∀ z w, |β z - β w| ≤ A₀ * ‖z - w‖) {t u : Idx β A₀ a₀} {z : ℝ²}
    (ht : z ∈ tri (T β A₀ a₀ t)) (hu : z ∈ tri (T β A₀ a₀ u)) : u.1.1.1 ≤ t.1.1.1 + 1 := by
  have := Maxi.le_add_one hA ha.le ha' hβ t.1.2 u.1.2 (sq_subset_par _ _ (tri_T_subset t ht))
    (sq_subset_par _ _ (tri_T_subset u hu))
  omega

/-- **The number of triangles at a point.** -/
theorem card_at (hA : 0 < A₀) (ha : 0 < a₀) (ha' : a₀ < 1 / 2)
    (hβ : ∀ z w, |β z - β w| ≤ A₀ * ‖z - w‖) (z : ℝ²) : Finite {t : Idx β A₀ a₀ //
    z ∈ tri (T β A₀ a₀ t)} ∧ Nat.card {t : Idx β A₀ a₀ // z ∈ tri (T β A₀ a₀ t)} ≤ 12000 := by
  rcases isEmpty_or_nonempty {t : Idx β A₀ a₀ // z ∈ tri (T β A₀ a₀ t)} with h0 | ⟨⟨t₀, h₀⟩⟩
  · exact ⟨inferInstance, by simp⟩
  have hsq : ∀ (k : ℤ) (m : Fin 2 → ℤ), z ∈ sq k m → ∀ i, m i = pos k z i ∨ m i = pos k z i - 1 :=
    fun k m hm i ↦ by
    have hu : (0 : ℝ) < 2 ^ k := by positivity
    obtain ⟨h1, h2⟩ := mem_sq.1 hm i
    have h3 : (m i : ℝ) ≤ z i / 2 ^ k := (le_div_iff₀ hu).2 h1
    have h4 : z i / 2 ^ k ≤ (m i : ℝ) + 1 := (div_le_iff₀ hu).2 h2
    have h5 : m i ≤ pos k z i := Int.le_floor.2 h3
    have h6 : pos k z i ≤ m i + 1 := by
      have := Int.floor_le_floor h4
      have e : ⌊(m i : ℝ) + 1⌋ = m i + 1 := by
        rw [Int.floor_add_one, Int.floor_intCast]
      rwa [e] at this
    omega
  -- a code for the triangles
  let S : Finset (ℤ × ℤ × ℤ × ℕ) :=
    Finset.Icc (-1) 1 ×ˢ Finset.Icc (-1) 0 ×ˢ Finset.Icc (-1) 0 ×ˢ Finset.range 1000
  let f : {t : Idx β A₀ a₀ // z ∈ tri (T β A₀ a₀ t)} → S := fun t ↦ ⟨(t.1.1.1.1 - t₀.1.1.1,
      t.1.1.1.2 0 - pos t.1.1.1.1 z 0, t.1.1.1.2 1 - pos t.1.1.1.1 z 1, t.1.2.1), by
      have h1 := level_le hA ha ha' hβ h₀ t.2
      have h2 := level_le hA ha ha' hβ t.2 h₀
      have h3 := hsq _ _ (tri_T_subset _ t.2)
      have h4 := h3 0
      have h5 := h3 1
      have h6 : t.1.2.1 < 1000 := t.1.2.2.trans_le (length_mesh _ _)
      simp only [S, Finset.mem_product, Finset.mem_Icc, Finset.mem_range]
      refine ⟨⟨by omega, by omega⟩, ⟨by omega, by omega⟩, ⟨by omega, by omega⟩, h6⟩⟩
  have hf : Function.Injective f := by
    rintro ⟨⟨⟨⟨k, m⟩, hc⟩, i⟩, h1⟩ ⟨⟨⟨⟨k', m'⟩, hc'⟩, i'⟩, h2⟩ h
    have h3 := congrArg Subtype.val h
    simp only [f, Prod.mk.injEq] at h3
    obtain ⟨e1, e2, e3, e4⟩ := h3
    have hk : k = k' := by omega
    subst hk
    have hm : m = m' := by
      funext j
      revert j
      exact Fin.forall_fin_two.2 ⟨by omega, by omega⟩
    subst hm
    obtain rfl : i = i' := Fin.ext e4
    rfl
  have hfin : Finite {t : Idx β A₀ a₀ // z ∈ tri (T β A₀ a₀ t)} := Finite.of_injective f hf
  refine ⟨hfin, (Nat.card_le_card_of_injective f hf).trans ?_⟩
  rw [Nat.card_eq_fintype_card, Fintype.card_coe]
  simp [S]

/-- **The lengths at a point are comparable.** -/
theorem exists_compare : ∃ K : ℝ, 1 ≤ K ∧ ∀ (β : ℝ² → ℝ) (A₀ a₀ : ℝ), 0 < A₀ → 0 < a₀ → a₀ < 1 / 2 →
    (∀ z w, |β z - β w| ≤ A₀ * ‖z - w‖) → ∀ (p p' : Ed β A₀ a₀) (z : ℝ²), z ∈ tri (T β A₀ a₀ p.1) →
      z ∈ tri (T β A₀ a₀ p'.1) → edgeH (eA p') (eB p') ≤ K * edgeH (eA p) (eB p) := by
  have h0 : ∀ f : {f : ℝ // f ∈ lens ∧ 0 < f}, 0 < f.1 := fun f ↦ f.2.2
  have hsub : {f : ℝ | f ∈ lens ∧ 0 < f} ⊆ lens := fun f hf ↦ hf.1
  have hf : Finite {f : ℝ // f ∈ lens ∧ 0 < f} := (lens_finite.subset hsub).to_subtype
  obtain ⟨m, hm, H⟩ := exists_le_finite h0
  obtain ⟨M, hM⟩ := lens_finite.bddAbove
  refine ⟨max 1 (2 * M / m), le_max_left _ _, fun β A₀ a₀ hA ha ha' hβ p p' z hz hz' ↦ ?_⟩
  obtain ⟨f, hf, e⟩ := edgeH_eq p
  obtain ⟨f', hf', e'⟩ := edgeH_eq p'
  have h1 := edgeH_e_pos p
  have h1' := edgeH_e_pos p'
  have hf0 : 0 < f := by
    rw [e] at h1
    exact (mul_pos_iff_of_pos_left (by positivity)).1 h1
  have hf0' : 0 < f' := by
    rw [e'] at h1'
    exact (mul_pos_iff_of_pos_left (by positivity)).1 h1'
  have h2 : (2 : ℝ) ^ p'.1.1.1.1 ≤ 2 * 2 ^ p.1.1.1.1 := by
    have := zpow_le_zpow_right₀ (one_le_two : (1 : ℝ) ≤ 2) (level_le hA ha ha' hβ hz hz')
    rwa [zpow_add_one₀ two_ne_zero, mul_comm] at this
  have h3 : m ≤ f := H ⟨f, hf, hf0⟩
  have h4 : f' ≤ M := hM hf'
  have hM0 : 0 < M := hf0'.trans_le h4
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (le_max_right _ _) h1.le)
  rw [e, e']
  calc _ ≤ 2 * 2 ^ p.1.1.1.1 * M := by gcongr
    _ = 2 * M / m * (2 ^ p.1.1.1.1 * m) := by field_simp
    _ ≤ _ := by gcongr

end Dyadic

end Confinement
