/-
Copyright (c) 2026 LocaleLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LocaleLean contributors
-/
import LocaleLean.Integration.ProbabilityClasses

/-! # What does a partition of the probabilities determine?

Knowing which pairs of probabilities agree about observable zeros
determines nullity exactly on opens enlarged by a rare part. Among
complemented regions those are precisely the opens. Each proper open
also occurs as the greatest common complemented zero of one class.
-/

open scoped ENNReal
open SigmaValuation SigmaCompleteLattice Order
noncomputable section
namespace Observable
variable {L : Type*} [Order.Coframe L] {S : Set L} {A B : L}

def ProbabilityDetermines (S : Set L) (A : L) :=
  ∀ ρ : SigmaValuation L, ρ.IsProbabilityValuation → ∀ τ ∈ probabilityClass S ρ,
    (ρ A = 0 ↔ τ A = 0)

def NullEnlargement (S : Set L) (A : L) :=
  ∃ U ∈ S, ∃ N : L, IsRare N ∧ A = U ⊔ N

namespace KernelFamily
variable {X : Type*} [SigmaFrame X]
  {S : Set (SigmaSublocale X)} {A B : SigmaSublocale X}
  (μ : SigmaValuation X) [μ.IsFiniteValuation]
  (fit : SigmaSublocale.IsFitted X) (faith : Random.IsFaithful μ) (h : KernelFamily S)
  (ρ : SigmaValuation (SigmaSublocale X))
include fit faith h

theorem all_proper_opens :
    A ∈ S ∧ A ≠ ⊤ ↔
    ∃ ν : SigmaValuation (SigmaSublocale X), ν.IsProbabilityValuation ∧
      commonPart (probabilityClass S ν) = A := by
  constructor
  · rintro ⟨m,n⟩
    refine ⟨_,μ.offRegion_probability fit faith n,?_⟩
    rw [h.commonPart_eq μ fit faith,h.zeroOpen_off μ fit faith]
    exact le_antisymm (innerJoin_le _ _) ((le_innerJoin m).mpr le_rfl)
  rintro ⟨ν,c,rfl⟩
  rw [h.commonPart_eq μ fit faith]
  have k : ν (zeroOpen S ν) = 0 := (h.greatest_zero μ fit faith ν).1.2
  refine ⟨h.zero_open_mem μ fit faith _,fun e => ?_⟩
  rw [e,c.measure_top] at k
  exact one_ne_zero k

theorem off_common_iff :
    commonZero (probabilityClass S (μ.offRegion fit A)) A ↔ NullEnlargement S A := by
  rw [h.common_zero_iff μ fit faith,h.zeroOpen_off μ fit faith]
  constructor
  · rintro ⟨N,n,l⟩
    refine ⟨_,h.inner_mem μ fit faith A,A ⊓ N,
      fun C e => n C (e.trans (sup_le_sup_right inf_le_right _)),?_⟩
    rw [sup_inf_left,sup_eq_right.mpr (innerJoin_le _ _),inf_eq_left.mpr l]
  rintro ⟨U,m,N,n,rfl⟩
  exact ⟨N,n,sup_le_sup_right ((le_innerJoin m).mpr le_sup_left) _⟩

theorem probability_iff : ProbabilityDetermines S A ↔ NullEnlargement S A := by
  constructor
  · intro d
    by_cases a : A = ⊤
    · exact ⟨⊤,h.top,⊥,(Random.null_iff_rare μ fit faith _).mp μ.outerSub_bot,
        by rw [a,top_sup_eq]⟩
    apply (h.off_common_iff μ fit faith).mp
    exact fun τ m => (d _ (μ.offRegion_probability fit faith a) τ m).mp (μ.offRegion_self fit A)
  rintro ⟨U,m,N,n,rfl⟩ ρ c τ ⟨t,g⟩
  have k (ν : SigmaValuation (SigmaSublocale X)) [ν.IsProbabilityValuation] :
      ν (U ⊔ N) = 0 ↔ ν U = 0 := by
    refine ⟨fun z => ν.zeros_lower le_sup_left z,fun z => ?_⟩
    have q := zero_of_finite_charge μ fit faith ((Random.null_iff_rare μ fit faith _).mpr n)
      ν (ν.measure_ne_top _)
    exact bot_unique ((ν.map_sup U N).trans (by rw [z,q,zero_add]; exact le_rfl))
  rw [k ρ,k τ]
  exact g U m

theorem probability_iff_price :
    ProbabilityDetermines S A ↔ μ.outerSub (innerJoin S A) = μ.outerSub A := by
  rw [h.probability_iff μ fit faith,← h.off_common_iff μ fit faith]
  constructor
  · intro k
    have e := (h.common_zero_iff μ fit faith _).mp k
    rw [h.zeroOpen_off μ fit faith] at e
    obtain ⟨N,n,l⟩ := e
    have z := (Random.null_iff_rare μ fit faith _).mpr n
    refine le_antisymm (μ.outerSub_mono (innerJoin_le _ _)) ((μ.outerSub_mono l).trans ?_)
    exact ((μ.outerSubValuation fit).map_sup _ _).trans
      (show μ.outerSub (innerJoin S A) + μ.outerSub N ≤ _ from by rw [z,add_zero])
  intro e
  rw [h.common_zero_iff μ fit faith,h.zeroOpen_off μ fit faith]
  have l := innerJoin_le S A
  obtain ⟨C,c⟩ := h.complemented _ (h.inner_mem μ fit faith A)
  have f : μ.outerSub (A ⊓ C) = 0 := by
    change (μ.outerSubValuation fit).cut c.symm A = 0
    rw [← abovePrice_cut _ c,abovePrice_zero,sup_eq_right.mpr l]
    exact e.symm
  refine ⟨_,(Random.null_iff_rare μ fit faith _).mp f,?_⟩
  rw [sup_inf_left,c.sup_eq_top,inf_top_eq]
  exact le_sup_right

theorem observable_iff_probability (c : IsComplemented A) :
    A ∈ S ↔ ProbabilityDetermines S A := by
  rw [h.probability_iff_price μ fit faith]
  refine ⟨fun m => by rw [le_antisymm (innerJoin_le S A) ((le_innerJoin m).mpr le_rfl)],?_⟩
  intro e
  have l := innerJoin_le S A
  have d := (μ.outer_eq_iff_complemented fit faith l).mp e.symm _ c le_rfl
  exact le_antisymm l d ▸ h.inner_mem μ fit faith A

theorem observable_one_class (c : IsComplemented A) :
    A ∈ S ↔ commonZero (probabilityClass S (μ.offRegion fit A)) A := by
  rw [h.observable_iff_probability μ fit faith c,h.probability_iff μ fit faith,
    h.off_common_iff μ fit faith]

end KernelFamily

end Observable
end
