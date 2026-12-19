/-
Copyright (c) 2026 LocaleLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LocaleLean contributors
-/

import LocaleLean.Integration.ExactRemoval
import LocaleLean.Integration.BorelCantelli

/-! # Exact exceptions for summably rare clopen tests

On a clopen-generated σ-frame with finite valuation the null Gδ
sublocales are exactly the regions of infinitely many successes of
a sequence of clopens with arbitrarily small total cost. The proof
does not distribute an arbitrary sublocale meet over arbitrary joins.
-/

open scoped ENNReal
namespace LocaleLean.Integration.TailLaw
open SigmaCompleteLattice SigmaValuation Conditioning
open SigmaSublocale (openSub openSub_mono)
noncomputable section
variable {X : Type*} [SigmaFrame X]

/-- Flatten a table, starting with row k. -/
private def rows (C : ℕ → ℕ → X) (k i : ℕ) : X :=
  if k ≤ (Nat.unpair i).1 then C (Nat.unpair i).1 (Nat.unpair i).2 else ⊥

private theorem after_le {A : ℕ → X} {N i : ℕ} (le : N ≤ i) : A i ≤ after A N := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le le
  rw [add_comm]
  exact le_σSup (fun n => A (n+N)) m

/-- Once a particular entry of row k succeeds, late hits in that row
are impossible by disjointness. -/
private theorem skip_row (C : ℕ → ℕ → X)
    (d : ∀ k, Pairwise (fun i j => Disjoint (C k i) (C k j))) (k j N : ℕ) :
    after (rows C k) (max N (Nat.pair k j + 1)) ⊓ C k j ≤ after (rows C (k+1)) N := by
  rw [after, SigmaFrame.σSup_inf_eq]
  apply σSup_le
  intro i
  let m := i + max N (Nat.pair k j + 1)
  change rows C k m ⊓ C k j ≤ _
  by_cases a : k+1 ≤ (Nat.unpair m).1
  · have e : rows C k m = rows C (k+1) m := by
      rw [rows, rows, ite_eq_left a, ite_eq_left (Nat.le_of_succ_le a)]
    rw [e]
    exact inf_le_left.trans (after_le (by unfold m; omega))
  rw [rows]
  split
  next b =>
    have e : (Nat.unpair m).1 = k := by omega
    have ne : (Nat.unpair m).2 ≠ j := by
      intro h
      have q := Nat.pair_unpair m
      rw [e, h] at q
      unfold m at q
      omega
    rw [e]
    exact (d k ne).le_bot.trans bot_le
  · simp

/-- A decreasing family of opens written as disjoint rows has exactly
the same persistent region as the flattened table. -/
theorem flatten (C : ℕ → ℕ → X) {U : ℕ → X} (anti : Antitone U)
    (cover : ∀ k, σSup (C k) = U k)
    (d : ∀ k, Pairwise (fun i j => Disjoint (C k i) (C k j))) :
    infinitelyOften (fun i => C (Nat.unpair i).1 (Nat.unpair i).2) =
      SigmaSublocale.iInf (fun k => openSub (U k)) := by
  let F := fun i => C (Nat.unpair i).1 (Nat.unpair i).2
  let Z := infinitelyOften F
  have row_le (k) : infinitelyOften (rows C k) ≤ openSub (U k) := by
    refine (SigmaSublocale.iInf_le _ 0).trans (openSub_mono ?_)
    apply σSup_le
    intro i
    rw [rows]
    split
    next h => exact ((le_σSup _ _).trans_eq (cover _)).trans (anti h)
    · exact bot_le
  have keep (k) : Z ≤ infinitelyOften (rows C k) := by
    induction k with
    | zero =>
      have eq : rows C 0 = F := by funext i; simp [rows, F]
      rw [eq]
    | succ k ih =>
      have le : Z ≤ openSub (σSup (C k)) := by rw [cover]; exact ih.trans (row_le k)
      apply SigmaSublocale.le_iInf
      intro N
      conv_lhs => rw [← inf_eq_left.mpr le, SigmaSublocale.inf_openSub_σSup]
      apply SigmaSublocale.iSup_le
      intro j
      have r := ih.trans (SigmaSublocale.iInf_le _ (max N (Nat.pair k j + 1)))
      apply (inf_le_inf_right _ r).trans
      rw [← SigmaSublocale.openSub_inf]
      exact openSub_mono (skip_row C d k j N)
  refine le_antisymm (SigmaSublocale.le_iInf _ _ fun k => (keep k).trans (row_le k)) ?_
  apply SigmaSublocale.le_iInf
  intro N
  refine (SigmaSublocale.iInf_le _ N).trans (openSub_mono ?_)
  rw [← cover]
  apply σSup_le
  intro j
  have h := after_le (A := F) (Nat.left_le_pair N j)
  simpa only [F, Nat.unpair_pair] using h

variable (μ : SigmaValuation X) [IsFiniteValuation μ]

/-- Choose a clopen experiment with the exact prescribed exceptional
sublocale, at any positive total budget. -/
theorem clopen_errors (gen : ClopenGenerated X) {Z : SigmaSublocale X}
    (hz : μ.outerSub Z = 0) (g : Z.IsGDelta) {ε : ℝ} (he : 0 < ε) :
    ∃ A : ℕ → Clopen X, (∑' n, μ (A n).elt) < ENNReal.ofReal ε ∧
      infinitelyOften (fun i => (A i).elt) = Z := by
  obtain ⟨U, eq⟩ := g
  obtain ⟨E, anti, total, _, le, sub⟩ := nested_cover μ hz he U fun i =>
    eq.le.trans (SigmaSublocale.iInf_le _ i)
  have e : Z = SigmaSublocale.iInf fun i => openSub (E i) :=
    le_antisymm le (le_trans (SigmaSublocale.le_iInf _ _ fun i =>
      (SigmaSublocale.iInf_le _ i).trans (SigmaSublocale.openSub_mono (sub i))) eq.ge)
  choose B h using fun k => gen (E k)
  let C := fun k j => B k j ⊓ (Search.seen (B k) j)ᶜ
  have cov (k) : σSup (fun j => (C k j).elt) = E k := (Search.first_union _).trans (h k)
  have dis (k) : Pairwise (fun i j => Disjoint (C k i).elt (C k j).elt) :=
    Search.first_disjoint (B k)
  let A (i) := C (Nat.unpair i).1 (Nat.unpair i).2
  refine ⟨A, ?_, (flatten (fun k i => (C k i).elt) anti cov dis).trans e.symm⟩
  rw [← Nat.pairEquiv.tsum_eq, tsum_prod']
  refine lt_of_eq_of_lt (tsum_congr fun k => ?_) total
  rw [← cov, μ.countably_additive (fun i j hij => dis k hij)]
  exact tsum_congr fun j => by simp [A, Nat.pairEquiv_apply]

theorem clopen_errors_iff (gen : ClopenGenerated X) (Z : SigmaSublocale X) :
    (∃ A : ℕ → Clopen X, (∑' n, μ (A n).elt) ≠ ⊤ ∧
      infinitelyOften (fun i => (A i).elt) = Z) ↔ μ.outerSub Z = 0 ∧ Z.IsGDelta := by
  constructor
  · rintro ⟨A, h, rfl⟩
    exact ⟨borel_cantelli h, ⟨_, rfl⟩⟩
  rintro ⟨hz, g⟩
  obtain ⟨A, h, eq⟩ := clopen_errors μ gen hz g zero_lt_one
  exact ⟨A, ne_top_of_le_ne_top ENNReal.ofReal_ne_top h.le, eq⟩

end
end LocaleLean.Integration.TailLaw
