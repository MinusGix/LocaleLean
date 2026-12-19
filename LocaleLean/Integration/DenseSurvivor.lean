/-
Copyright (c) 2026 LocaleLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LocaleLean contributors
-/

import LocaleLean.Integration.NullPieces

/-! # A dense open with positive closed complement preserving countably many densities

In random Cantor space, given countably many dense opens, there is a
dense open V of arbitrarily small mass such that each of them is still
dense relative to the closed complement of V. Reserve part of every
required intersection at a finite stage of the construction.
-/

open scoped ENNReal
namespace CantorSpace.NullPieces
open LocaleLean.Integration SigmaCompleteLattice SigmaValuation SigmaSublocale
noncomputable section
local notation "X" => RandomOpens
local notation "μ" => randomValuation

/-- A countable family of clopens witnessing all failures of inclusion. -/
theorem prefix_basis :
    ∃ B : ℕ → Clopen X, ∀ U V : X, ¬ U ≤ V → ∃ i, (B i).elt ≤ U ∧ ¬ (B i).elt ≤ V := by
  obtain ⟨e, he⟩ := exists_surjective_nat (Σ n, Fin n → Bool)
  refine ⟨fun i => (prefixCylinder (e i).2).map randomMap, fun U V h => ?_⟩
  obtain ⟨C, rfl, hc⟩ := random_prefix_cover U
  rw [σSup_le_iff] at h
  obtain ⟨n, ne⟩ := not_forall.mp h
  have le := le_σSup (fun j => (C j).elt) n
  rcases hc n with eq | ⟨k, w, eq⟩
  · exact (ne (eq.symm ▸ (bot_le : (⊥ : X) ≤ V))).elim
  obtain ⟨i, hi⟩ := he ⟨k, w⟩
  refine ⟨i, ?_⟩
  dsimp only
  rw [hi]
  exact ⟨by rw [eq] at le; exact le, by rw [eq] at ne; exact ne⟩

private def mass (A : X) := (μ A).toReal

private theorem mono : Monotone mass :=
  fun _ _ h => ENNReal.toReal_mono ((μ).measure_ne_top _) ((μ).mono h)

private theorem small_clopen (B : X) {r : ℝ} (hr : 0 < r) :
    ∃ C : Clopen X, mass C.elt < r ∧ (B ≠ ⊥ → B ⊓ C.elt ≠ ⊥) := by
  obtain ⟨U, hu, hit⟩ := CountablePrices.small_hit SigmaFrameHom.id B r hr
  by_cases h : B = ⊥
  · exact ⟨⊥, by simpa [mass] using hr, fun ne => (ne h).elim⟩
  obtain ⟨D, basis⟩ := prefix_basis
  obtain ⟨i, le, ne⟩ := basis (B ⊓ U) ⊥ (mt bot_unique (hit h))
  refine ⟨D i, (mono (le.trans inf_le_right)).trans_lt hu, fun _ e => ne ?_⟩
  exact (le_inf (le.trans inf_le_left) le_rfl).trans e.le

private structure Stage where
  removed : Clopen X
  limit : ℝ
  room : mass removed.elt < limit

/-- Extend the removed set to meet B. Keep a strict cost margin to
avoid swallowing all of A unless A is already gone. -/
private theorem advance (A B : X) (s : Stage) :
    ∃ t : Stage, s.removed.elt ≤ t.removed.elt ∧ t.limit < s.limit ∧
      (B ≠ ⊥ → B ⊓ t.removed.elt ≠ ⊥) ∧
      (¬ A ≤ s.removed.elt → t.limit < mass (s.removed.elt ⊔ A)) := by
  let W := s.removed.elt
  have margin : ∃ r, mass W < r ∧ r < s.limit ∧ (¬ A ≤ W → r < mass (W ⊔ A)) := by
    by_cases le : A ≤ W
    · obtain ⟨r, a, b⟩ := exists_between s.room
      exact ⟨r, a, b, fun h => (h le).elim⟩
    have lt : mass W < mass (W ⊔ A) := by
      apply (ENNReal.toReal_lt_toReal ((μ).measure_ne_top _) ((μ).measure_ne_top _)).mpr
      refine lt_of_le_of_ne ((μ).mono le_sup_left) fun eq => le ?_
      exact sup_eq_left.mp (randomValuation_faithful _ _ le_sup_left eq).symm
    obtain ⟨r, a, b⟩ := exists_between (lt_min s.room lt)
    exact ⟨r, a, (lt_min_iff.mp b).1, fun _ => (lt_min_iff.mp b).2⟩
  obtain ⟨r, a, b, safe⟩ := margin
  obtain ⟨C, cheap, hit⟩ := small_clopen B (sub_pos.mpr a)
  have bound : mass (W ⊔ C.elt) < r := by
    have add : mass (W ⊔ C.elt) ≤ mass W + mass C.elt := by
      unfold mass
      rw [← ENNReal.toReal_add ((μ).measure_ne_top _) ((μ).measure_ne_top _)]
      exact ENNReal.toReal_mono (ENNReal.add_ne_top.mpr
        ⟨(μ).measure_ne_top _, (μ).measure_ne_top _⟩) ((μ).map_sup _ _)
    exact add.trans_lt (by linarith)
  exact ⟨⟨s.removed ⊔ C, r, bound⟩, le_sup_left, b,
    fun ne e => hit ne (bot_unique ((inf_le_inf_left _ le_sup_right).trans e.le)), safe⟩

/-- Membership of a listed test below V must already hold at a clopen
stage. This gives density on the residual closed part for free. -/
private theorem stages (A B : ℕ → X) {r : ℝ} (hr : 0 < r) :
    ∃ V : X, mass V < r ∧ (∀ i, B i ≠ ⊥ → B i ⊓ V ≠ ⊥) ∧
      ∀ i, A i ≤ V → ∃ W : Clopen X, A i ≤ W.elt ∧ W.elt ≤ V := by
  choose next h using fun i s => advance (A i) (B i) s
  let q : ℕ → Stage := Nat.rec ⟨⊥, r, by simpa [mass] using hr⟩ next
  let W := fun i => (q i).removed.elt
  let V := σSup W
  have m : Monotone W := monotone_nat_of_le_succ fun n => (h n (q n)).1
  have a : Antitone (fun i => (q i).limit) :=
    antitone_nat_of_succ_le fun n => (h n (q n)).2.1.le
  have upper (n : ℕ) : mass V ≤ (q n).limit := by
    have e : μ V ≤ ENNReal.ofReal (q n).limit := by
      rw [show V = σSup W from rfl, (μ).σcontinuous m]
      apply _root_.iSup_le
      intro i
      apply le_trans ((μ).mono (m (le_max_left i n)))
      apply (ENNReal.lt_ofReal_iff_toReal_lt ((μ).measure_ne_top _)).mpr
        ((q (max i n)).room.trans_le (a (le_max_right i n))) |>.le
    exact ENNReal.toReal_le_of_le_ofReal (ENNReal.toReal_nonneg.trans (q n).room.le) e
  refine ⟨V, (upper 1).trans_lt (h 0 (q 0)).2.1, fun i ne e => ?_, fun i le => ?_⟩
  · exact (h i (q i)).2.2.1 ne (bot_unique
      ((inf_le_inf_left _ (le_σSup W (i+1))).trans e.le))
  refine ⟨(q i).removed, ?_, le_σSup W i⟩
  by_contra bad
  exact ((upper (i+1)).trans_lt ((h i (q i)).2.2.2 bad)).not_ge
    (mono (sup_le (le_σSup W i) le))

/-- V meets every nonzero report. On the closed survivor every prescribed
dense open remains dense. -/
theorem dense_survivor (U : ℕ → X) (d : ∀ k, IsDense (openSub (U k)))
    {r : ℝ} (hr : 0 < r) :
    ∃ V : X, (μ V).toReal < r ∧ IsDense (openSub V) ∧
      ∀ k, part (closedSub V) ≤ openSub (U k) := by
  obtain ⟨B, basis⟩ := prefix_basis
  let D := fun i => (B (Nat.pairEquiv.symm i).1).elt
  let A := fun i => D i ⊓ U (Nat.pairEquiv.symm i).2
  obtain ⟨V, small, hits, safe⟩ := stages A D hr
  have old (i k) (h : (B i).elt ⊓ U k ≤ V) : (B i).elt ≤ V := by
    have test : A (Nat.pairEquiv (i,k)) ≤ V := by simpa [A, D]
    obtain ⟨W, sub, le⟩ := safe _ test
    have t : (B i).elt ⊓ U k ≤ W.elt := by simpa [A, D] using sub
    apply le_trans _ le
    apply W.isCompl'.le_left_iff.mpr
    rw [disjoint_iff]
    apply d k
    change ⊥ ⊓ U k = (B i).elt ⊓ W.compl ⊓ U k
    rw [bot_inf_eq, inf_right_comm]
    exact (bot_unique ((inf_le_inf_right _ t).trans W.isCompl'.inf_eq_bot.le)).symm
  have cancel (k) (W : X) (sub : W ⊓ U k ≤ V) : W ≤ V := by
    by_contra bad
    obtain ⟨i, hi, ne⟩ := basis _ _ bad
    exact ne (old i k ((inf_le_inf_right _ hi).trans sub))
  refine ⟨V, small, ?_, fun k => ?_⟩
  · intro T e
    change ⊥ ⊓ V = T ⊓ V at e
    rw [bot_inf_eq] at e
    by_contra ne
    obtain ⟨i, le, n⟩ := basis T ⊥ (mt bot_unique ne)
    have hit := hits (Nat.pairEquiv (i,0))
    simp only [D, Equiv.symm_apply_apply] at hit
    exact hit (mt Eq.le n) (bot_unique ((inf_le_inf_right _ le).trans e.ge))
  let π := SigmaSublocale.Quotient.mkHom (closedSub V)
  have dense : IsDense (openSub (π (U k))) := by
    intro T
    induction T using SigmaSublocale.Quotient.inductionOn
    rename_i W
    change ⊥ ⊓ π (U k) = π W ⊓ π (U k) → π W = ⊥
    rw [bot_inf_eq, ← π.map_inf, ← π.map_bot]
    intro eq
    have q := SigmaSublocale.Quotient.mk_eq_mk.mp eq
    change ⊥ ⊔ V = W ⊓ U k ⊔ V at q
    rw [bot_sup_eq] at q
    apply SigmaSublocale.Quotient.mk_eq_mk.mpr
    change W ⊔ V = ⊥ ⊔ V
    rw [bot_sup_eq, sup_eq_right.mpr (cancel k W (sup_eq_right.mp q.symm))]
  intro a b e
  refine le_densestSub dense (π a) (π b) ?_
  change π a ⊓ π (U k) = π b ⊓ π (U k)
  rw [← π.map_inf, ← π.map_inf]
  exact congrArg π e

end
end CantorSpace.NullPieces
