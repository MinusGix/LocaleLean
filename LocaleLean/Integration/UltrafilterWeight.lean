/-
Copyright (c) 2026 LocaleLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LocaleLean contributors
-/
import LocaleLean.Integration.PartitionBounds
import LocaleLean.Integration.UltrafilterLogic

/-! # The basis size of a logic built from a free ultrafilter

The σ-basis size is the character of the ultrafilter. Adjoining
one old point to a member of the ultrafilter base converts a local
base at the extra point into a basis for the observable opens.
-/

open Cardinal Set Filter
noncomputable section
namespace PartitionCardinal

def WeightLE (κ : Cardinal.{0}) (X : Type*) [SigmaFrame X] : Prop :=
  ∃ (ι : Type) (b : ι → X), SigmaFrame.IsSigmaBasis b ∧ #ι ≤ κ

end PartitionCardinal
end

open PartitionCardinal Cardinal
open TopologicalSpace SigmaValuation SigmaValuation.FiniteLaw SigmaCompleteLattice
open LocaleLean.Integration Order SpatialRegions SpatialRegions.FilterOpens
open scoped ENNReal
noncomputable section
namespace FreeUltrafilterLogic
variable (u : Free)

theorem atomic : IsAtomic (Region u) := by
  let : TopologicalSpace ℕ := space u
  let := t1 u
  exact FilterOpens.atomic (spec u)

theorem probability : ∃ p : ProbabilityLaw (Logic u), Random.IsFaithful p.val := by
  let : TopologicalSpace ℕ := space u
  exact ⟨SpatialRegions.law id,SpatialRegions.strict Function.surjective_id⟩

theorem weight (κ : Cardinal.{0}) :
    WeightLE κ (Logic u) ↔ ∃ F, Base u.val F ∧ #F ≤ κ := by
  let : TopologicalSpace ℕ := space u
  have h : Presents (base u) := spec u
  constructor
  · rintro ⟨ι,b,k,e⟩
    let g : {i // (b i : Set ℕ) ∈ u.val} → Set ℕ := fun i => b i
    refine ⟨Set.range g,fun S => ⟨fun m => ?_,?_⟩,
      mk_range_le.trans ((mk_subtype_le _).trans e)⟩
    · let W : Opens ℕ := ⟨S,(h _).mpr (Or.inr m)⟩
      have a : ¬ W ≤ ⊥ := by
        obtain ⟨x,t⟩ := Filter.nonempty_of_mem (show S ∈ base u from m)
        exact fun r => r (show x ∈ W from t)
      by_contra r
      apply a
      apply k.order
      intro i l
      rcases (h _).mp (b i).isOpen with z|z
      · exact le_of_eq (Opens.ext z)
      exact (r ⟨_,Set.mem_range_self (⟨i,z⟩ : {i // (b i : Set ℕ) ∈ u.val}),l⟩).elim
    rintro ⟨_,⟨i,rfl⟩,l⟩
    exact Filter.mem_of_superset (show g i ∈ base u from i.property) l
  rintro ⟨F,k,e⟩
  have m (s : F) : s.val ∈ base u := (k _).mpr ⟨_,s.property,Set.Subset.rfl⟩
  let b : F × ℕ → Opens ℕ := fun i => ⟨insert i.2 i.1.val,
    (h _).mpr (Or.inr (Filter.mem_of_superset (m _) (Set.subset_insert _ _)))⟩
  refine ⟨F × ℕ,b,SigmaFrame.IsSigmaBasis.of_principal (strict u).choose_spec.principalIdeals ?_,?_⟩
  · intro U V a x p
    rcases (h _).mp U.isOpen with z|z
    · exact (Set.notMem_empty x (z ▸ (show x ∈ (U : Set ℕ) from p))).elim
    obtain ⟨s,g,l⟩ := (k _).mp z
    exact a (⟨s,g⟩,x) (Set.insert_subset p l) (Set.mem_insert x s)
  have z := (FreeBase.monochrome (F := F) ⟨u.val,u.property,k⟩).uncountable
  simpa only [mk_prod,lift_id,mk_nat,mul_aleph0_eq z.le] using e

end FreeUltrafilterLogic
end
