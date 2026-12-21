/-
Copyright (c) 2026 LocaleLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LocaleLean contributors
-/
import LocaleLean.Integration.CaseClosure
import LocaleLean.Integration.MarkingPasting

/-! # Restriction and finite dependence of Boolean expressions -/

open Order LocaleLean.Integration
noncomputable section
namespace Order
variable {L M : Type*} [Coframe L] [Coframe M] {A B : L} {F : L → M}
namespace IntervalWitness
variable {D E : Set (Clopen M)} {x y : Clopen M} {ι : Type*}

theorem ClosedUnderCases.restrict (v : ClosedUnderCases E) (d : Clopen M) :
    ClosedUnderCases {x | x ⊓ d ∈ E} := by
  intro c a x p y q
  have h := v _ a _ p _ q
  change (x ⊓ c ⊔ y ⊓ cᶜ) ⊓ d ∈ E
  rw [inf_sup_right,inf_right_comm x,inf_right_comm y]
  change x ⊓ d ⊓ (c ⊓ d) ⊔ y ⊓ d ⊓ (c ⊓ d)ᶜ ∈ E at h
  rwa [compl_inf,inf_sup_left,inf_assoc y d dᶜ,inf_compl_eq_bot,inf_bot_eq,sup_bot_eq,
    ← inf_assoc,inf_right_comm (x ⊓ d) c d,inf_assoc x d d,inf_idem] at h

theorem restrict_closure (v : ClosedUnderCases E) (d : Clopen M)
    (l : ∀ x ∈ D, x ⊓ d ∈ E) (t : y ∈ caseClosure D) : y ⊓ d ∈ E :=
  t _ (v.restrict d) (fun _ h => l _ h)

theorem finite_expression {f : ι → Clopen M} {S : Set ι}
    (t : x ∈ caseClosure (f '' S ∪ D)) :
    ∃ K ⊆ S, K.Finite ∧ x ∈ caseClosure (f '' K ∪ D) := by
  let H := {y | ∃ K ⊆ S, K.Finite ∧ y ∈ caseClosure (f '' K ∪ D)}
  have a : ClosedUnderCases H := by
    rintro c ⟨I,i,m,l⟩ u ⟨J,j,n,k⟩ v ⟨A,o,w,y⟩
    refine ⟨_,Set.union_subset (Set.union_subset i j) o,(m.union n).union w,
      (closure_generates _).2.1 _ ?_ _ ?_ _ ?_⟩
    · exact caseClosure_mono (Set.union_subset_union_left _
        (Set.image_mono (Set.subset_union_left.trans Set.subset_union_left))) l
    · exact caseClosure_mono (Set.union_subset_union_left _
        (Set.image_mono (Set.subset_union_right.trans Set.subset_union_left))) k
    exact caseClosure_mono (Set.union_subset_union_left _
      (Set.image_mono Set.subset_union_right)) y
  apply t _ a
  rintro _ (⟨i,h,rfl⟩|h)
  · exact ⟨_,Set.singleton_subset_iff.mpr h,Set.finite_singleton _,
      (closure_generates _).1 (.inl ⟨i,Set.mem_singleton _,rfl⟩)⟩
  exact ⟨_,Set.empty_subset _,Set.finite_empty,(closure_generates _).1 (.inr h)⟩

theorem compl_of_marking (u : D ∈ Markings L M) (m : x ∈ D) : xᶜ ∈ D := by
  obtain ⟨g,-,rfl⟩ := Markings.copy u
  obtain ⟨v,rfl⟩ := m
  exact ⟨_,map_compl' g v⟩

theorem cases_of_marking (u : D ∈ Markings L M) : ClosedUnderCases D := by
  obtain ⟨A,-,e,rfl⟩ := u
  exact cases_closed e

end IntervalWitness
end Order
end
