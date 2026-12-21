/-
Copyright (c) 2026 LocaleLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LocaleLean contributors
-/
import LocaleLean.Integration.GeneratedDecisions

/-! # Boolean generation over a family already containing zero and one -/

open Order LocaleLean.Integration
noncomputable section
namespace Order
variable {L M : Type*} [Coframe L] [Coframe M] {A B : L} {F : L → M}
namespace IntervalWitness
variable {D E G H : Set (Clopen M)}

def caseClosure (D : Set (Clopen M)) : Set (Clopen M) :=
  {x | ∀ E, ClosedUnderCases E → D ⊆ E → x ∈ E}

theorem closure_generates (D : Set (Clopen M)) : Generates D (caseClosure D) := by
  refine ⟨fun _ d _ _ l => l d,?_,fun E e t _ m => m _ e t⟩
  intro c k x u y v E e l
  exact e c (k E e l) x (u E e l) y (v E e l)

theorem Generates.eq (g : Generates D E) : E = caseClosure D :=
  g.unique (closure_generates _)

theorem caseClosure_mono (k : D ⊆ E) : caseClosure D ⊆ caseClosure E :=
  fun _ t U c l => t U c (k.trans l)

theorem caseClosure_le (c : ClosedUnderCases E) : caseClosure D ⊆ E ↔ D ⊆ E :=
  ⟨fun l => (closure_generates _).1.trans l,fun l => (closure_generates _).2.2 _ c l⟩

theorem caseClosure_reduces (h : G ⊆ H) (l : H ⊆ caseClosure (G ∪ D)) :
    caseClosure (H ∪ D) = caseClosure (G ∪ D) := by
  exact Set.Subset.antisymm
    ((caseClosure_le (closure_generates _).2.1).mpr
      (Set.union_subset l (Set.subset_union_right.trans (closure_generates _).1)))
    (caseClosure_mono (Set.union_subset_union_left _ h))

theorem ClosedUnderCases.union {U : ℕ → Set (Clopen M)} (c : ∀ n, ClosedUnderCases (U n))
    (k : Monotone U) : ClosedUnderCases (⋃ n, U n) := by
  intro d l x m y p
  obtain ⟨i,t⟩ := Set.mem_iUnion.mp l
  obtain ⟨j,r⟩ := Set.mem_iUnion.mp m
  obtain ⟨a,s⟩ := Set.mem_iUnion.mp p
  apply Set.mem_iUnion.mpr
  refine ⟨max i (max j a),c _ d (k ?_ t) x (k ?_ r) y (k ?_ s)⟩ <;> omega

def casePrefix (u : ℕ → Clopen M) (i : ℕ) := u '' Set.Iic i

theorem casePrefix_fin (u : ℕ → Clopen M) (i : ℕ) : (casePrefix u i).Finite :=
  (Set.finite_Iic _).image _

theorem casePrefix_closed (u : ℕ → Clopen M) (D : Set (Clopen M)) :
    Monotone (fun i => caseClosure (casePrefix u i ∪ D)) :=
  fun _ _ l => caseClosure_mono (Set.union_subset_union_left _
    (Set.image_mono (Set.Iic_subset_Iic.mpr l)))

theorem caseClosure_range (u : ℕ → Clopen M) (D : Set (Clopen M)) :
    caseClosure (Set.range u ∪ D) = ⋃ i, caseClosure (casePrefix u i ∪ D) := by
  apply Set.Subset.antisymm
  · apply (caseClosure_le (ClosedUnderCases.union (fun i => (closure_generates _).2.1)
      (casePrefix_closed u D))).mpr
    rintro _ (⟨i,rfl⟩|h)
    · exact Set.mem_iUnion.mpr ⟨i,(closure_generates _).1 (.inl ⟨i,Set.mem_Iic.mpr le_rfl,rfl⟩)⟩
    exact Set.mem_iUnion.mpr ⟨0,(closure_generates _).1 (.inr h)⟩
  exact Set.iUnion_subset fun i => caseClosure_mono
    (Set.union_subset_union_left _ (Set.image_subset_range _ _))

end IntervalWitness
end Order
end
