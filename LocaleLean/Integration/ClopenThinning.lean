/-
Copyright (c) 2026 LocaleLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LocaleLean contributors
-/
import LocaleLean.Integration.IntrinsicGDelta
import LocaleLean.Integration.MeasuredSelection

/-! # A nonempty Gδ region can avoid a subsequence of cheap clopens

On a countably based σ-frame with a faithful finite valuation, no
nonempty Gδ can force every infinite subsequence of clopens tending
to zero in price to have a hit. The retained witness can itself be
chosen to be Gδ on a fitted base.
-/

namespace SigmaValuation.Thinning
open SigmaCompleteLattice SigmaSublocale
variable {X : Type*} [SigmaFrame X] (μ : SigmaValuation X) [IsFiniteValuation μ]
  (faith : Random.IsFaithful μ) (U E : ℕ → X)

/-- Each listed test is dense on the closed complement of v. -/
def Good (v : X) : Prop := ∀ n a, a ⊓ U n ≤ v → a ≤ v

theorem Good.extend {v w : X} (g : Good U v) (c : IsComplemented w) :
    Good U (v ⊔ w) := by
  obtain ⟨z, comp⟩ := c
  intro n a h
  apply comp.symm.le_sup_right_iff_inf_left_le.mpr
  apply g n
  rw [inf_right_comm]
  exact comp.symm.le_sup_right_iff_inf_left_le.mp h

private structure Stage where
  v : X
  good : Good U v
  budget : ℝ
  room : (μ v).toReal < budget

variable (P : ℕ → X → Prop)
  (dense : ∀ n v, Good U v → ∀ r : ℝ, (μ v).toReal < r →
    ∃ w, v ≤ w ∧ Good U w ∧ (μ w).toReal < r ∧ P n w)
  (up : ∀ n, IsUpperSet {v | P n v})
include faith dense

/-- Leave enough space that an unmet demand cannot be swallowed later. -/
private theorem step (a : X) (n : ℕ) (s : Stage μ U) :
    ∃ t : Stage μ U, s.v ≤ t.v ∧ t.budget < s.budget ∧
      P n t.v ∧ (¬ a ≤ s.v → t.budget < (μ (s.v ⊔ a)).toReal) := by
  have gap : ∃ r, (μ s.v).toReal < r ∧ r < s.budget ∧
      (¬ a ≤ s.v → r < (μ (s.v ⊔ a)).toReal) := by
    by_cases le : a ≤ s.v
    · obtain ⟨r, lo, hi⟩ := exists_between s.room
      exact ⟨r, lo, hi, fun bad => (bad le).elim⟩
    have lt : (μ s.v).toReal < (μ (s.v ⊔ a)).toReal := by
      apply (ENNReal.toReal_lt_toReal (μ.measure_ne_top _) (μ.measure_ne_top _)).mpr
      refine lt_of_le_of_ne (μ.mono le_sup_left) fun eq => le ?_
      exact sup_eq_left.mp (faith _ _ le_sup_left eq).symm
    obtain ⟨r, lo, hi⟩ := exists_between (lt_min s.room lt)
    exact ⟨r, lo, (lt_min_iff.mp hi).1, fun _ => (lt_min_iff.mp hi).2⟩
  obtain ⟨r, lo, hi, safe⟩ := gap
  obtain ⟨w,l,g,k,t⟩ := dense n s.v s.good r lo
  exact ⟨⟨w,g,r,k⟩,l,hi,t,safe⟩

include up

theorem build (basis : SigmaFrame.HasCountableBasis X)
    (u : X) (proper : u ≠ ⊤) (g : Good U u) :
    ∃ v, v ≠ ⊤ ∧ Good U v ∧ ∀ n, P n v := by
  obtain ⟨b, hb⟩ := basis
  let a (n : ℕ) := b n.unpair.1 ⊓ U n.unpair.2
  choose next h using fun n s => step μ faith U P dense (a n) n s
  have lt : (μ u).toReal < (μ ⊤).toReal :=
    (ENNReal.toReal_lt_toReal (μ.measure_ne_top _) (μ.measure_ne_top _)).mpr
      (lt_of_le_of_ne (μ.mono le_top) fun eq => proper (faith _ _ le_top eq))
  let q : ℕ → Stage μ U := Nat.rec ⟨u,g,_,lt⟩ next
  let f (i : ℕ) := (q i).v
  let v := σSup f
  have mono : Monotone f := monotone_nat_of_le_succ fun n => (h n (q n)).1
  have anti : Antitone (fun i => (q i).budget) :=
    antitone_nat_of_succ_le fun n => (h n (q n)).2.1.le
  have bound (n) : (μ v).toReal ≤ (q n).budget := by
    have cost : μ v ≤ ENNReal.ofReal (q n).budget := by
      rw [show v = σSup f from rfl, μ.σcontinuous mono]
      apply _root_.iSup_le
      intro i
      apply le_trans (μ.mono (mono (le_max_left i n)))
      exact ((ENNReal.lt_ofReal_iff_toReal_lt (μ.measure_ne_top _)).mpr
        ((q (max i n)).room.trans_le (anti (le_max_right i n)))).le
    exact ENNReal.toReal_le_of_le_ofReal (ENNReal.toReal_nonneg.trans (q n).room.le) cost
  have safe (n) (sub : a n ≤ v) : a n ≤ f n := by
    by_contra bad
    exact ((bound (n+1)).trans_lt ((h n (q n)).2.2.2 bad)).not_ge
      (ENNReal.toReal_mono (μ.measure_ne_top _) (μ.mono (sup_le (le_σSup f n) sub)))
  have small : (μ v).toReal < (μ ⊤).toReal := (bound 1).trans_lt (h 0 (q 0)).2.1
  refine ⟨v, fun eq => lt_irrefl _ (by rwa [eq] at small), ?_, ?_⟩
  · intro k w le
    apply hb w v
    intro i wi
    have sub : a (Nat.pair i k) ≤ v := by
      simp only [a, Nat.unpair_pair]
      exact (inf_le_inf_right _ wi).trans le
    have stage := safe _ sub
    simp only [a, Nat.unpair_pair] at stage
    exact ((q _).good k _ stage).trans (le_σSup f _)
  intro n
  exact up n (le_σSup f (n+1)) (h n (q n)).2.2.1

omit faith dense up in
theorem Good.clear_le {v : X} (good : Good U v) :
    clearCongr (SigmaIdeal.principal v) ≤ SigmaSublocale.iInf (fun i => openSub (U i)) := by
  apply SigmaSublocale.le_iInf
  intro k
  apply (clear_principal_le_iff v _).mpr
  intro a h
  change v ⊓ U k = (v ⊔ a) ⊓ U k at h
  exact good k a ((inf_le_inf_right _ le_sup_right).trans (h.ge.trans inf_le_left))

omit faith dense up in
theorem good_of_zero {Y : SigmaSublocale X} {u : X}
    (le : ∀ i, Y ≤ openSub (U i)) (zero : ∀ a, Y.rel ⊥ a ↔ a ≤ u) : Good U u := by
  intro k a sub
  have same : Y.rel (a ⊓ U k) a := le k _ _ (show (a ⊓ U k) ⊓ U k = a ⊓ U k by simp)
  exact (zero _).mp (Y.trans ((zero _).mpr sub) same)

/-- Countably many upward demands on an open can be met while
preserving a nonempty part of the prescribed Gδ. -/
theorem meet_demands (basis : SigmaFrame.HasCountableBasis X) {Y : SigmaSublocale X}
    (ne : Y ≠ ⊥) (eq : Y = SigmaSublocale.iInf fun i => openSub (U i)) :
    ∃ v : X, (∀ n, P n v) ∧ ¬ Y ≤ openSub v := by
  obtain ⟨u, zero⟩ := greatest_zero basis.principalIdeals Y
  have proper : u ≠ ⊤ := by
    intro e
    have kill := (zero ⊤).mpr e.ge
    exact ne (bot_unique fun a b _ => Y.rel_of_rel_bot_top kill a b)
  have good := good_of_zero U (fun k => eq.le.trans (SigmaSublocale.iInf_le _ k)) zero
  obtain ⟨v, prop, live, hits⟩ := build μ faith U P dense up basis u proper good
  let Z := clearCongr (SigmaIdeal.principal v)
  have sub : Z ≤ Y := (live.clear_le U).trans eq.ge
  refine ⟨v, hits, fun le => prop ?_⟩
  have h : Z.rel ⊥ v := (clearCongr_rel_bot _ _).mpr (le_refl v)
  have killed := Z.trans h (Z.symm ((le_open_iff_top_rel Z v).mp (sub.trans le)))
  exact top_unique ((clearCongr_rel_bot _ _).mp killed)

omit faith dense up
variable (cl : ∀ i, IsComplemented (E i))
  (cheap : ∀ n, ∀ ε : ℝ, 0 < ε → ∃ j ≥ n, (μ (E j)).toReal < ε)
include faith cl cheap

/-- One proper open contains arbitrarily late events, yet fails to
contain the prescribed nonempty Gδ region. -/
theorem avoidance (basis : SigmaFrame.HasCountableBasis X) {Y : SigmaSublocale X}
    (ne : Y ≠ ⊥) (g : Y.IsGDelta) :
    ∃ v : X, (∀ n, ∃ j ≥ n, E j ≤ v) ∧ ¬ Y ≤ openSub v := by
  obtain ⟨U,eq⟩ := g
  apply meet_demands μ faith U (fun n v => ∃ j ≥ n, E j ≤ v) _ _ basis ne eq
  · intro n v good r lo
    obtain ⟨j, late, cost⟩ := cheap n _ (sub_pos.mpr lo)
    have room : (μ (v ⊔ E j)).toReal < r := by
      have le := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr
        ⟨μ.measure_ne_top _, μ.measure_ne_top _⟩) (μ.map_sup v (E j))
      rw [ENNReal.toReal_add (μ.measure_ne_top _) (μ.measure_ne_top _)] at le
      linarith
    exact ⟨_,le_sup_left,Good.extend U good (cl j),room,⟨j,late,le_sup_right⟩⟩
  intro n _ _ e g
  obtain ⟨j,k,t⟩ := g
  exact ⟨j,k,t.trans e⟩

/-- On a fitted base the surviving part can still be taken Gδ. -/
theorem exact_avoidance (basis : SigmaFrame.HasCountableBasis X) (fit : IsFitted X)
    {Y : SigmaSublocale X} (ne : Y ≠ ⊥) (g : Y.IsGDelta) :
    ∃ Z ≤ Y, Z ≠ ⊥ ∧ Z.IsGDelta ∧ ∀ n, ∃ j ≥ n, Disjoint Z (openSub (E j)) := by
  obtain ⟨v, hits, miss⟩ := avoidance μ faith E cl cheap basis ne g
  have l := Frame.IsLindelofElem.of_isCompl_of_isLindelof
    (closedSub_isCompl_openSub v).dual isLindelof_sigmaSublocale_dual
  refine ⟨Y ⊓ closedSub v, inf_le_left, fun e => miss
    ((openSub_isCompl_closedSub v).le_left_iff.mpr (disjoint_iff.mpr e)),
    (gdelta_iff_dual_lindelof fit _).mpr (g.dual_lindelof.sup l), fun n => ?_⟩
  obtain ⟨j, late, sub⟩ := hits n
  exact ⟨j, late, (closedSub_isCompl_openSub v).disjoint.mono inf_le_right (openSub_mono sub)⟩

end SigmaValuation.Thinning
