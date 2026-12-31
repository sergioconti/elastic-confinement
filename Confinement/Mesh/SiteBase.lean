/-
Copyright (c) 2026 Sergio Conti, Francesco Maggi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sergio Conti, Francesco Maggi
-/
import Confinement.Mesh.SiteGeneric

/-!
# Sites for finitely many reference triangles

[CM], Section 4.3, existence of the sites. Given are finitely many reference triangles `P`, and for
each of them units of length `u l` for the distance of the first sites from the vertex `P l`. The
relative positions on a side depend only on the key of the side, which consists of the type of the
side and of the two units, divided by the length of the side, and on the orientation. We find
positions such that (a) and (b) hold, with a margin, for all triangles close to a reference
triangle.
-/

open Set Metric Topology Filter
open scoped RealInnerProductSpace

namespace Confinement

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)

/-- The type of a side and the two units at its endpoints, divided by the length. -/
abbrev Key := Fin 5 × ℝ × ℝ

/-- The key of the side opposite to `P l`, with the type `ty l`. If `fl l` is true, then the
endpoints are exchanged. -/
noncomputable def keyOf (P : Fin 3 → ℝ²) (u : Fin 3 → ℝ) (ty : Fin 3 → Fin 5) (fl : Fin 3 → Bool)
    (l : Fin 3) : Key × Bool :=
  ((ty l, u (if fl l then l + 2 else l + 1) / ‖P (l + 2) - P (l + 1)‖,
    u (if fl l then l + 1 else l + 2) / ‖P (l + 2) - P (l + 1)‖), fl l)

lemma AngleGe.symm {c : ℝ} {u w : ℝ²} (h : AngleGe c u w) : AngleGe c w u := by
  rw [AngleGe, real_inner_comm, mul_comm (‖w‖ ^ 2)]
  exact h

/-- The positions as a function of the variables have the same properties. -/
lemma Par.pr {κ : Type*} {N : ℕ} {d d' η : ℝ} {t : κ → ℕ → ℝ} {k : κ}
    (h : Par N d d' η (t k)) : Par N d d' η (pr N (fun v ↦ t v.1 v.2) (k, false)) := by
  have e : ∀ i, Confinement.pr N (fun v : κ × ℕ ↦ t v.1 v.2) (k, false) i = t k i := fun i ↦ by
    rw [Confinement.pr]
    by_cases h0 : i = 0
    · rw [ite_eq_left h0, h0, h.zero]
    by_cases h1 : i = N + 1
    · rw [ite_eq_right h0, ite_eq_left h1, h1, h.one]
    · rw [ite_eq_right h0, ite_eq_right h1]
      rfl
  rw [show Confinement.pr N (fun v : κ × ℕ ↦ t v.1 v.2) (k, false) = t k from funext e]
  exact h

/-- The positions in the reversed order. -/
lemma Par.flip {κ : Type*} {N : ℕ} {d d' η : ℝ} {x : κ × ℕ → ℝ} {k : κ} (hN : 1 ≤ N)
    (h : Par N d d' η (Confinement.pr N x (k, false))) :
    Par N d' d η (Confinement.pr N x (k, true)) := by
  have e : ∀ {i}, i ≤ N + 1 → Confinement.pr N x (k, true) i =
      1 - Confinement.pr N x (k, false) (N + 1 - i) := pr_flip x k false
  refine ⟨rfl, by simp [Confinement.pr], ?_, ?_, fun i hi ↦ ?_, fun i h1 h2 ↦ ?_⟩
  · rw [e (by omega), Nat.add_sub_cancel, h.last]
    ring
  · rw [e (by omega), Nat.add_sub_cancel_left, h.first]
  · have h1 := h.lt (N - i) (by omega)
    rw [e (by omega), e (by omega), show N + 1 - (i + 1) = N - i by omega]
    rw [show N - i + 1 = N + 1 - i by omega] at h1
    linarith
  · have h3 := h.gap (N - i) (by omega) (by omega)
    rw [e (by omega), e (by omega), show N + 1 - (i + 1) = N - i by omega]
    rw [show N - i + 1 = N + 1 - i by omega] at h3
    linarith

/-- **[CM], Section 4.3, existence of the sites.** -/
theorem exists_sites_finite {ι : Type*} [Finite ι] (P : ι → Fin 3 → ℝ²) (u : ι → Fin 3 → ℝ)
    (hP : ∀ τ, orient (P τ 0) (P τ 1) (P τ 2) ≠ 0) (hu : ∀ τ l, 0 < u τ l)
    (ty : ι → Fin 3 → Fin 5) (fl : ι → Fin 3 → Bool) (hty : ∀ τ, Function.Injective (ty τ)) :
    ∃ (N : ℕ) (x : Key × ℕ → ℝ) (c η : ℝ), 1 ≤ N ∧ 0 < c ∧ 0 < η ∧ ∀ τ,
      (∀ l, ∀ i ≤ N, pr N x (keyOf (P τ) (u τ) (ty τ) (fl τ) l) i <
        pr N x (keyOf (P τ) (u τ) (ty τ) (fl τ) l) (i + 1)) ∧
      ∀ P' : Fin 3 → ℝ², (∀ i, dist (P' i) (P τ i) < η) →
        SiteOK c N P' fun l ↦ pr N x (keyOf (P τ) (u τ) (ty τ) (fl τ) l) := by
  have hor : ∀ τ l, orient (P τ l) (P τ (l + 1)) (P τ (l + 2)) ≠ 0 := fun τ l ↦ by
    have e : ∀ l : Fin 3, (l = 0 ∧ l + 1 = 1 ∧ l + 2 = 2) ∨ (l = 1 ∧ l + 1 = 2 ∧ l + 2 = 0) ∨
        (l = 2 ∧ l + 1 = 0 ∧ l + 2 = 1) := by decide
    have h := hP τ
    rcases e l with ⟨a, b, c⟩ | ⟨a, b, c⟩ | ⟨a, b, c⟩ <;> rw [b, c, a]
    · exact h
    · intro h1
      refine h ?_
      simp only [orient] at h1 ⊢
      linarith
    · intro h1
      refine h ?_
      simp only [orient] at h1 ⊢
      linarith
  have hne : ∀ τ l, P τ (l + 2) ≠ P τ (l + 1) := fun τ l e ↦ hor τ l (by
    rw [e, orient]
    ring)
  have hn : ∀ τ l, 0 < ‖P τ (l + 2) - P τ (l + 1)‖ :=
    fun τ l ↦ norm_pos_iff.2 (sub_ne_zero.2 (hne τ l))
  -- the angles
  choose κ hκ hκ' using fun q : ι × Fin 3 ↦ exists_angleGe (hor q.1 q.2)
  obtain ⟨c₁, hc₁, H1⟩ := exists_le_finite hκ
  obtain ⟨c, hc⟩ : ∃ c, c = min c₁ 1 := ⟨_, rfl⟩
  have hc0 : 0 < c := by
    rw [hc]
    positivity
  have hc1 : c ≤ 1 := hc ▸ min_le_right _ _
  have hang : ∀ τ l, AngleGe c (P τ (l + 1) - P τ l) (P τ (l + 2) - P τ l) := fun τ l ↦
    hκ' (τ, l) c hc0.le ((hc ▸ min_le_left _ _).trans (H1 (τ, l)))
  -- the units
  have k1 : ∀ q : ι × Fin 3, 0 < u q.1 (q.2 + 1) / ‖P q.1 (q.2 + 2) - P q.1 (q.2 + 1)‖ :=
    fun q ↦ div_pos (hu _ _) (hn _ _)
  have k2 : ∀ q : ι × Fin 3, 0 < u q.1 (q.2 + 2) / ‖P q.1 (q.2 + 2) - P q.1 (q.2 + 1)‖ :=
    fun q ↦ div_pos (hu _ _) (hn _ _)
  obtain ⟨m₁, hm₁, M1⟩ := exists_le_finite k1
  obtain ⟨m₂, hm₂, M2⟩ := exists_le_finite k2
  obtain ⟨m₃, hm₃, M3⟩ := exists_le_finite fun q ↦ inv_pos.2 (k1 q)
  obtain ⟨m₄, hm₄, M4⟩ := exists_le_finite fun q ↦ inv_pos.2 (k2 q)
  -- the parameters
  obtain ⟨r, hr⟩ : ∃ r, r = c / 4 * min m₃ m₄ := ⟨_, rfl⟩
  have hr0 : 0 < r := by
    rw [hr]
    positivity
  have small : ∀ v m : ℝ, 0 < v → m ≤ v⁻¹ → min m₃ m₄ ≤ m → 4 * (r * v) ≤ c := fun v m hv h1 h2 ↦ by
    have h3 : min m₃ m₄ * v ≤ 1 := by
      have := mul_le_mul_of_nonneg_right (h2.trans h1) hv.le
      rwa [inv_mul_cancel₀ hv.ne'] at this
    calc 4 * (r * v) = c * (min m₃ m₄ * v) := by rw [hr]; ring
      _ ≤ c * 1 := by gcongr
      _ = c := mul_one c
  obtain ⟨η, hη⟩ : ∃ η, η = c * (r * min m₁ m₂) / 2 := ⟨_, rfl⟩
  have hη0 : 0 < η := by
    rw [hη]
    positivity
  have big : ∀ v, min m₁ m₂ ≤ v → η < c * (r * v) := fun v h1 ↦ by
    have h2 : c * (r * min m₁ m₂) ≤ c * (r * v) := by gcongr
    linarith
  obtain ⟨n, hn1⟩ := exists_nat_ge (1 / η)
  obtain ⟨N, hN⟩ : ∃ N, N = n + 2 := ⟨_, rfl⟩
  have hNη : 1 / ((N : ℝ) - 1) ≤ η := by
    have h1 : 1 / η ≤ (N : ℝ) - 1 := by
      rw [hN]
      push_cast
      linarith
    exact (one_div_le (lt_of_lt_of_le (by positivity) h1) hη0).2 h1
  -- the positions which satisfy (a)
  classical
  obtain ⟨t, ht⟩ : ∃ t : Key → ℕ → ℝ, ∀ τ l, Par N
      (r * (keyOf (P τ) (u τ) (ty τ) (fl τ) l).1.2.1)
      (r * (keyOf (P τ) (u τ) (ty τ) (fl τ) l).1.2.2) η
      (t (keyOf (P τ) (u τ) (ty τ) (fl τ) l).1) := by
    refine ⟨fun k ↦ if h : ∃ t, Par N (r * k.2.1) (r * k.2.2) η t then h.choose else 0,
      fun τ l ↦ ?_⟩
    have h1 := small _ _ (k1 (τ, l)) (M3 (τ, l)) (min_le_left _ _)
    have h2 := small _ _ (k2 (τ, l)) (M4 (τ, l)) (min_le_right _ _)
    have h : ∃ t, Par N (r * (keyOf (P τ) (u τ) (ty τ) (fl τ) l).1.2.1)
        (r * (keyOf (P τ) (u τ) (ty τ) (fl τ) l).1.2.2) η t := by
      have p1 := mul_pos hr0 (k1 (τ, l))
      have p2 := mul_pos hr0 (k2 (τ, l))
      dsimp only [keyOf] at p1 p2 h1 h2 ⊢
      split_ifs
      exacts [exists_par (by omega) p2 p1 (by linarith) hNη,
        exists_par (by omega) p1 p2 (by linarith) hNη]
    dsimp only
    rw [dite_eq_left h]
    exact h.choose_spec
  have hN1 : 1 ≤ N := by omega
  have hpar : ∀ τ l, Par N (r * (u τ (l + 1) / ‖P τ (l + 2) - P τ (l + 1)‖))
      (r * (u τ (l + 2) / ‖P τ (l + 2) - P τ (l + 1)‖)) η
      (pr N (fun v ↦ t v.1 v.2) (keyOf (P τ) (u τ) (ty τ) (fl τ) l)) := fun τ l ↦ by
    have h1 := (ht τ l).pr
    rw [keyOf] at h1 ⊢
    cases hf : fl τ l <;> rw [hf] at h1
    · exact h1
    · exact h1.flip hN1
  -- the generic positions
  obtain ⟨x, hx⟩ := exists_sites_generic (P := P) hne
    (key := fun τ ↦ keyOf (P τ) (u τ) (ty τ) (fl τ)) (fun τ l m h ↦ hty τ (congrArg Prod.fst h))
    (b := fun v ↦ t v.1 v.2) (N := N) (fun τ l m i j hf ↦
      disk_of_par hc0 (hne τ) hN1 (fun l ↦ ⟨hang τ l, (hang τ l).symm⟩) (hpar τ)
        (fun l ↦ ⟨mul_pos hr0 (k1 (τ, l)), small _ _ (k1 (τ, l)) (M3 (τ, l)) (min_le_left _ _),
          big _ ((min_le_left _ _).trans (M1 (τ, l)))⟩)
        (fun l ↦ ⟨mul_pos hr0 (k2 (τ, l)), small _ _ (k2 (τ, l)) (M4 (τ, l)) (min_le_right _ _),
          big _ ((min_le_right _ _).trans (M2 (τ, l)))⟩)
        (fun l ↦ by
          obtain ⟨f1, f2, -, -, -⟩ := fin3 l
          have h1 := hn τ (l + 1)
          rw [f1, f2] at h1
          simp only [f1, f2]
          rw [mul_assoc, mul_assoc, div_mul_cancel₀ _ (hn τ l).ne', div_mul_cancel₀ _ h1.ne'])
        (by omega) (by omega) hf)
    (fun τ l i ↦ (hpar τ l).lt i (by omega))
  -- the margin
  choose e he hev using fun τ ↦ exists_margin (hx τ).1 (hx τ).2.1
  choose η' hη' hball using fun τ ↦ Metric.eventually_nhds_iff.1 (hev τ)
  obtain ⟨e₀, he₀, E⟩ := exists_le_finite he
  obtain ⟨η₀, hη₀, E'⟩ := exists_le_finite hη'
  refine ⟨N, x, e₀, η₀, hN1, he₀, hη₀, fun τ ↦ ⟨(hx τ).2.2, fun P' hP' ↦ ?_⟩⟩
  have h1 := hball τ (y := P') ((dist_pi_lt_iff (hη' τ)).2 fun i ↦ (hP' i).trans_le (E' τ))
  exact ⟨fun l m i j hf ↦ (E τ).trans (h1.disk l m i j hf), fun j hj z hz ↦ by
    obtain ⟨a, ha⟩ := h1.four j hj z hz
    exact ⟨a, (E τ).trans ha⟩⟩

end Confinement
