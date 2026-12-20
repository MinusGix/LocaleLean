/-
Copyright (c) 2026 LocaleLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LocaleLean contributors
-/
import LocaleLean.Integration.ProbabilityLogic
import LocaleLean.Integration.QuestionCount
import LocaleLean.Integration.CoinQuestions

/-! # The exact number of yes/no questions using probability laws

Compare two probabilities for agreement just on which observations
have price zero. Among complemented cuts it suffices to compare the
reference conditioned off a proper cut to the same law conditioned
off a smaller cut. On the random coin lattice continuum many such
questions suffice. Even asking for whole classes costs as many.
-/

open SigmaValuation SigmaCompleteLattice
noncomputable section
namespace Observable
variable {L : Type*} [Order.Coframe L]
  {X : Type*} [SigmaFrame X] {S T : Set (SigmaSublocale X)}
  (μ : SigmaValuation X) [μ.IsFiniteValuation] (fit : SigmaSublocale.IsFitted X)
  (faith : Random.IsFaithful μ)

def ReadsPairs {ι : Type*} (p q : ι → ProbabilityLaw L) :=
  ∀ S T : Set L, KernelFamily S → KernelFamily T →
    (∀ i, NullAgreement S (p i).val (q i).val ↔ NullAgreement T (p i).val (q i).val) → S = T

def ReadsClasses {ι : Type*} (p : ι → ProbabilityLaw L) :=
  ∀ S T : Set L, KernelFamily S → KernelFamily T →
    (∀ i, probabilityClass S (p i).val = probabilityClass T (p i).val) → S = T

theorem ReadsPairs.classes {ι : Type*} {p q : ι → ProbabilityLaw L} (d : ReadsPairs p q) :
    ReadsClasses p := by
  intro U V u v k
  apply d U V u v
  intro i
  exact ⟨fun h => (show (q i).val ∈ probabilityClass V (p i).val from
      k i ▸ (show (q i).val ∈ probabilityClass U (p i).val from ⟨(q i).prob,h⟩)).2,
    fun h => (show (q i).val ∈ probabilityClass U (p i).val from
      (k i).symm ▸ (show (q i).val ∈ probabilityClass V (p i).val from ⟨(q i).prob,h⟩)).2⟩

abbrev PairTests (L : Type*) [Order.Coframe L] :=
  {z : Complemented L × Complemented L // z.2.val < z.1.val ∧ z.1.val ≠ ⊤}

namespace KernelFamily
variable (h : KernelFamily S) {A : SigmaSublocale X}
include fit faith h

theorem observable_pair (c : IsComplemented A) :
    A ∈ S ↔ ∀ B < A, IsComplemented B →
      ¬ NullAgreement S (μ.offRegion fit A) (μ.offRegion fit B) := by
  constructor
  · intro m B l _ k
    exact l.not_ge ((μ.offRegion_complemented fit faith c).mp ((k _ m).mp
      ((μ.offRegion_complemented fit faith c).mpr le_rfl)))
  intro tests
  have m := h.inner_mem μ fit faith A
  rcases (innerJoin_le S A).eq_or_lt with e|l
  · exact e ▸ m
  have k := h.representative μ fit faith (μ.offRegion fit A)
  rw [h.zeroOpen_off μ fit faith] at k
  exact (tests _ l (h.complemented _ m) k).elim

/-- Refinement of the observable family is equivalent to refinement
of the partition, already on these pairs. -/
theorem subset_iff_pairs (g : KernelFamily T) :
    S ⊆ T ↔ ∀ z : PairTests (SigmaSublocale X),
      NullAgreement T (μ.offRegion fit z.val.1.val) (μ.offRegion fit z.val.2.val) →
      NullAgreement S (μ.offRegion fit z.val.1.val) (μ.offRegion fit z.val.2.val) := by
  refine ⟨fun sub _ d x m => d x (sub m),fun d A m => ?_⟩
  by_cases t : A = ⊤
  · exact t.symm ▸ g.top
  have c := h.complemented _ m
  refine (g.observable_pair μ fit faith c).mpr fun B l k r =>
    (h.observable_pair μ fit faith c).mp m B l k ?_
  exact d ⟨(⟨A,c⟩,⟨B,k⟩),l,t⟩ r

end KernelFamily

def firstLaw (z : PairTests (SigmaSublocale X)) : ProbabilityLaw (SigmaSublocale X) :=
  ⟨_,μ.offRegion_probability fit faith z.property.2⟩

def secondLaw (z : PairTests (SigmaSublocale X)) : ProbabilityLaw (SigmaSublocale X) :=
  ⟨_,μ.offRegion_probability fit faith (ne_top_of_lt z.property.1)⟩

include fit faith in
theorem pair_tests : ReadsPairs (firstLaw μ fit faith) (secondLaw μ fit faith) :=
  fun _ _ h g k => Set.Subset.antisymm
    ((h.subset_iff_pairs μ fit faith g).mpr fun i => (k i).mpr)
    ((g.subset_iff_pairs μ fit faith h).mpr fun i => (k i).mp)

end Observable
end

namespace CantorSpace.LimitCoin
open Cardinal Filter LimitOpens LimitOpens.Independent NullPieces Observable
open SigmaSublocale (openSub)
noncomputable section
local notation "X" => RandomOpens
local notation "L" => SigmaSublocale RandomOpens
variable {ι : Type}


open NoAlarm

theorem probability_lower (p : ι → ProbabilityLaw L) (d : ReadsClasses p) : 𝔠 ≤ #ι :=
  null_lower (fun i => (p i).val) fun S T s t k => d S T s t fun i => probabilityClass_eq (k i)

theorem pair_lower (p q : ι → ProbabilityLaw L) (d : ReadsPairs p q) : 𝔠 ≤ #ι :=
  probability_lower _ d.classes

theorem probability_count : #(PairTests L) = 𝔠 ∧
    ReadsPairs (firstLaw randomValuation random_fitted randomValuation_faithful)
      (secondLaw randomValuation random_fitted randomValuation_faithful) := by
  have h := pair_tests randomValuation random_fitted randomValuation_faithful
  refine ⟨le_antisymm ?_ (pair_lower _ _ h),h⟩
  apply (Cardinal.mk_le_of_injective (Subtype.val_injective (p := fun z :
    Complemented L × Complemented L => z.2.val < z.1.val ∧ z.1.val ≠ ⊤))).trans
  simp only [Cardinal.mk_prod,question_count.1,Cardinal.lift_id,Cardinal.continuum_mul_self,
    le_refl]


end
end CantorSpace.LimitCoin
