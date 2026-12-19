/-
Copyright (c) 2026 LocaleLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LocaleLean contributors
-/
import LocaleLean.Integration.SubEvent

/-! # Almost sure implications and countable searches

An open implication holds exactly on Ran iff the region where it fails
has outer mass zero. An almost surely unique countable open search thus
becomes an actual map to the discrete naturals, with clopen answers to
arbitrary predicates about its output.
-/

open scoped ENNReal
open SigmaCompleteLattice SigmaValuation
namespace SigmaSublocale
variable {X Y : Type*} [SigmaFrame X] [SigmaFrame Y]

theorem pullback_inf (b : X →σ Y) (A B : SigmaSublocale X) :
    pullback b (A ⊓ B) = pullback b A ⊓ pullback b B := by
  rw [← sInf_pair]
  change pullback b (InfSet.sInf {A, B}) = _
  rw [pullback_sInf, Set.image_insert_eq, Set.image_singleton]
  exact sInf_pair _ _

end SigmaSublocale

namespace Random
open SigmaSublocale LocaleLean.Integration
noncomputable section
variable {X : Type*} [SigmaFrame X] (μ : SigmaValuation X) [IsFiniteValuation μ]
  (fit : IsFitted X)

local notation "π" => SigmaSublocale.Quotient.mkHom (ran μ)

include fit in
theorem report_le_iff (U V : X) : π U ≤ π V ↔ μ U = μ (U ⊓ V) := by
  change SigmaSublocale.Quotient.mk (ran μ) U ≤ SigmaSublocale.Quotient.mk (ran μ) V ↔ _
  rw [SigmaSublocale.Quotient.mk_le_mk, ran_rel_iff μ fit]
  simp

include fit in
theorem report_top_iff (U : X) : π U = ⊤ ↔ μ U = μ ⊤ := by
  rw [← top_le_iff, ← (π).map_top, report_le_iff μ fit, top_inf_eq, eq_comm]

include fit in
theorem report_bot_iff (U : X) : π U = ⊥ ↔ μ U = 0 :=
  (quotientValuation_eq_zero_iff μ fit _).symm

include fit in
theorem implication_iff_null (U V : X) :
    π U ≤ π V ↔ μ.outerSub (openSub U ⊓ closedSub V) = 0 := by
  rw [report_le_iff μ fit, ← ENNReal.toReal_eq_toReal_iff' (μ.measure_ne_top _)
    (μ.measure_ne_top _), ← sub_eq_zero, ← subMass.difference μ fit, subMass,
    ENNReal.toReal_eq_zero_iff]
  simp only [subMass.finite μ _, or_false]

omit [IsFiniteValuation μ] in
/-- For a violation of an open implication, Ran actually removes the
exception. Arbitrary null sublocales need not have this property. -/
theorem implication_iff_empty (U V : X) :
    π U ≤ π V ↔ SigmaSublocale.pullback π (openSub U ⊓ closedSub V) = ⊥ := by
  rw [pullback_inf, pullback_openSub, Conditioning.pullback_closed,
    ← disjoint_iff, (openSub_isCompl_closedSub _).disjoint_right_iff, openSub_le_openSub_iff]

include fit in
/-- A cover conditional on an open report. The index of the required
witness can vary locally. -/
theorem cover_iff_null (U : X) (V : ℕ → X) :
    π U ≤ σSup (fun i => π (V i)) ↔ μ.outerSub (openSub U ⊓ closedSub (σSup V)) = 0 := by
  rw [← (π).map_σSup, implication_iff_null μ fit]

end
end Random

namespace LocaleLean.Integration.Search
open scoped Function
open SigmaSublocale
noncomputable section
variable {X : Type*} [SigmaFrame X]

open Classical in
def result (U : ℕ → X) (S : Set ℕ) := σSup fun n => if n ∈ S then U n else ⊥

theorem result_le {U : ℕ → X} {S : Set ℕ} {V : X} :
    result U S ≤ V ↔ ∀ i ∈ S, U i ≤ V := by
  classical
  unfold result
  rw [σSup_le_iff]
  refine forall_congr' fun i => ?_
  by_cases h : i ∈ S <;> simp [h]

theorem le_result {U : ℕ → X} {S : Set ℕ} {i} (h : i ∈ S) : U i ≤ result U S :=
  result_le.mp le_rfl i h

theorem result_singleton (U : ℕ → X) (i : ℕ) : result U {i} = U i := by
  exact le_antisymm (result_le.mpr (by simp)) (le_result (Set.mem_singleton _))

private theorem result_inf_le {U : ℕ → X} {S : Set ℕ} {B V : X}
    (h : ∀ i ∈ S, U i ⊓ B ≤ V) : result U S ⊓ B ≤ V := by
  classical
  rw [result, SigmaFrame.σSup_inf_eq]
  apply σSup_le
  intro n
  split
  · exact h _ ‹_›
  · simp

/-- An actual discrete-valued map from the locale, by inverse image. -/
def discrete (U : ℕ → X) (cover : σSup U = ⊤) (d : Pairwise (Disjoint on U)) :
    Set ℕ →σ X where
  toFun := result U
  map_inf' S T := by
    refine le_antisymm (result_le.mpr fun i hi =>
      le_inf (le_result hi.1) (le_result hi.2)) ?_
    apply result_inf_le
    intro i hi
    rw [inf_comm]
    apply result_inf_le
    intro j hj
    by_cases e : j = i
    · subst j
      exact inf_le_left.trans (le_result ⟨hi, hj⟩)
    exact (d e).le_bot.trans bot_le
  map_top' := by
    apply top_unique
    rw [← cover]
    exact σSup_le _ _ fun i => le_result (Set.mem_univ i)
  map_bot' := bot_unique (result_le.mpr fun i h => (Set.notMem_empty i h).elim)
  map_σSup' S := by
    apply le_antisymm
    · apply result_le.mpr
      intro i hi
      change i ∈ ⋃ n, S n at hi
      obtain ⟨n, hn⟩ := Set.mem_iUnion.mp hi
      exact (le_result hn).trans (le_σSup (fun j => result U (S j)) n)
    · apply σSup_le
      intro n
      apply result_le.mpr
      exact fun i hi => le_result (Set.mem_iUnion.mpr ⟨n, hi⟩)

variable (μ : SigmaValuation X) [IsFiniteValuation μ] (fit : IsFitted X)
  (U : ℕ → X) (cover : μ (σSup U) = μ ⊤) (unique : ∀ i j, i ≠ j → μ (U i ⊓ U j) = 0)
local notation "π" => SigmaSublocale.Quotient.mkHom (Random.ran μ)

/-- Almost sure existence and uniqueness turn into an exact total search. -/
def answer (cover : μ (σSup U) = μ ⊤) (unique : ∀ i j, i ≠ j → μ (U i ⊓ U j) = 0) :
    Set ℕ →σ (Random.ran μ).Quotient :=
  discrete (fun i => π (U i))
    (by rw [← (π).map_σSup, Random.report_top_iff μ fit]; exact cover)
    (by
      intro i j h
      change Disjoint (π (U i)) (π (U j))
      rw [disjoint_iff, ← (π).map_inf, Random.report_bot_iff μ fit]
      exact unique i j h)

theorem answer_singleton (i : ℕ) : answer μ fit U cover unique {i} = π (U i) :=
  result_singleton _ _

theorem answer_decides (S : Set ℕ) : IsCompl (answer μ fit U cover unique S)
    (answer μ fit U cover unique Sᶜ) := by
  apply IsCompl.of_eq
  · rw [← SigmaFrameHom.map_inf, inf_compl_eq_bot, SigmaFrameHom.map_bot]
  · rw [← SigmaFrameHom.map_sup, sup_compl_eq_top, SigmaFrameHom.map_top]

section First
variable (C : ℕ → Clopen X)

/-- Has a witness been found in the first n tests? -/
def seen : ℕ → Clopen X := Nat.rec ⊥ fun n A => C n ⊔ A

theorem seen_step (n : ℕ) : seen C (n + 1) = C n ⊔ seen C n := rfl

theorem seen_eq (n : ℕ) : (seen C n).elt = partialSup (fun i => (C i).elt) n := by
  induction n with
  | zero => rw [partialSup_zero]; rfl
  | succ n ih => rw [partialSup_succ, ← ih]; rfl

def first (n : ℕ) : X := (C n).elt ⊓ (seen C n).compl

theorem first_disjoint : Pairwise (Disjoint on first C) := by
  have step {i j} (h : i < j) : Disjoint (first C i) (first C j) := by
    have le : (C i).elt ≤ (seen C j).elt := by
      rw [seen_eq]
      exact le_partialSup (fun k => (C k).elt) h
    exact (seen C j).isCompl'.disjoint.mono (inf_le_left.trans le) inf_le_right
  intro i j e
  rcases lt_or_gt_of_ne e with h|h
  · exact step h
  · exact (step h).symm

theorem first_union : σSup (first C) = σSup (fun n => (C n).elt) := by
  have le (n) : (seen C n).elt ≤ σSup (first C) := by
    induction n with
    | zero => exact bot_le
    | succ n ih =>
      change (C n).elt ⊔ (seen C n).elt ≤ _
      exact sup_le (((seen C n).isCompl'.symm.le_sup_right_iff_inf_left_le.mpr
        (le_σSup (first C) n)).trans (sup_le le_rfl ih)) ih
  apply le_antisymm (σSup_le _ _ fun i =>
    inf_le_left.trans (le_σSup (fun n => (C n).elt) i))
  rw [σSup_eq_σSup_partialSup]
  exact σSup_le _ _ fun n => (seen_eq C n).ge.trans (le n)

theorem first_cover (h : σSup (fun n => (C n).elt) = ⊤) : σSup (first C) = ⊤ :=
  (first_union C).trans h

/-- The first successful test is a discrete natural number on the whole locale. -/
def firstAnswer (h : σSup (fun n => (C n).elt) = ⊤) : Set ℕ →σ X :=
  discrete _ (first_cover C h) (first_disjoint C)

theorem firstAnswer_eq (h : σSup (fun n => (C n).elt) = ⊤) (i : ℕ) :
    firstAnswer C h {i} = first C i := result_singleton _ _

end First
end
end LocaleLean.Integration.Search
