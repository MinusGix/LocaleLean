/-
Copyright (c) 2026 LocaleLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LocaleLean contributors
-/
import LocaleLean.Integration.PartitionEvents

/-! # Exact realization of every countable partition

Even empty blocks are allowed. Their added points are complemented
atoms. The zeros are canonically all the countable sets of old points.
-/

open LocaleLean.Integration SigmaValuation SigmaCompleteLattice
open Order AtomFamily
open SigmaSublocale (openSub kernel)
open scoped ENNReal
noncomputable section
namespace CountableRemainder.PartitionEvents
variable {α ι : Type*} (u : α → ι)
variable {A B : Region u} {S : Small α}

theorem dot_le {x : α} : openSub (dot u x) ≤ openSub (test u S) ↔ x ∈ S.val := by
  rw [dot,SigmaSublocale.openSub_le_openSub_iff,test_le]
  exact Set.singleton_subset_iff

theorem covered (h : A ≤ openSub (test u S))
    (t : ∀ x, openSub (dot u x) ≤ A → openSub (dot u x) ≤ B) : A ≤ B := by
  rcases S.val.eq_empty_or_nonempty with m|m
  · have e : test u S = ⊥ := Subtype.ext (by
      change Sum.inl '' S.val = (∅ : Set (α ⊕ ι)); rw [m,Set.image_empty])
    rw [e,SigmaSublocale.openSub_bot] at h
    exact h.trans bot_le
  obtain ⟨f,w⟩ := S.property.exists_eq_range m
  have e : test u S = σSup (dot u ∘ f) := by
    apply Subtype.ext
    change Sum.inl '' S.val = ⋃ i, (Sum.inl '' {f i} : Set (α ⊕ ι))
    ext y
    simp [w,Set.mem_image,Set.mem_range]
  rw [e] at h
  rw [← inf_eq_left.mpr h,SigmaSublocale.inf_openSub_σSup]
  apply SigmaSublocale.iSup_le
  intro i
  change A ⊓ openSub (dot u (f i)) ≤ B
  have a : IsAtom (openSub (dot u (f i))) := by rw [dot_region]; exact Point.kernel_atom _
  rcases a.le_iff.mp (inf_le_right : A ⊓ openSub (dot u (f i)) ≤ _) with k|k
  · exact k.le.trans bot_le
  exact inf_le_right.trans (t _ (k.ge.trans inf_le_left))

variable [Countable ι]

theorem zero_iff : A ∈ zeros (point u) ↔ ∃ S, openSub (test u S) = A := by
  refine ⟨fun z => ?_,?_⟩
  · obtain ⟨U,l,k⟩ := (envelope (p := added u) (boolean u)).mp z
    obtain ⟨T,rfl⟩ := small_open u k
    let S : Small α := ⟨{x | openSub (dot u x) ≤ A},
      T.property.mono (fun _ h => (dot_le u).mp (le_trans h l))⟩
    exact ⟨S,le_antisymm (covered u le_rfl fun _ h => (dot_le u).mp h) (covered u l
      fun _ h => (dot_le u).mpr h)⟩
  rintro ⟨S,rfl⟩
  exact test_zero u _

def pieces : Small α ≃o Pieces u :=
  OrderIso.ofSurjective (f := {
    toFun S := ⟨openSub (test u S),test_zero u S⟩
    inj' := fun _ _ e => le_antisymm ((test_le u).mp
      (SigmaSublocale.openSub_le_openSub_iff.mp e.le)) ((test_le u).mp
      (SigmaSublocale.openSub_le_openSub_iff.mp e.ge))
    map_rel_iff' := SigmaSublocale.openSub_le_openSub_iff.trans (test_le u) }) (fun p => by
      obtain ⟨S,e⟩ := (zero_iff u).mp p.property
      exact ⟨S,Subtype.ext e⟩)

theorem assigned : cells (pieces u) (cut u) = fibers u := by
  funext i
  apply Set.ext
  intro x
  rw [cells,old_mem]
  change openSub (dot u x) ≤ openSub (block u i) ↔ u x = i
  rw [dot_region,Point.kernel_le_open_iff]
  rfl

omit [Countable ι] in
theorem atoms (i) : IsAtom (point u i) := Point.kernel_atom _

def regions : Region u ≃o ClosedPairs (fibers u) :=
  (closed (basis_regions _) (atoms u) (independent (boolean u) (injective u))
    (single u) (pieces u)).trans
      (Set.orderIsoOfEq _ _ (congrArg (fun C =>
        {z : Set α × Set ι | ∀ i ∉ z.2, (z.1 ∩ C i).Countable}) (assigned u)))

theorem read_region (A : Region u) :
    (regions u A).val = coordinates (pieces u) A := rfl

theorem small (S : Small α) :
    (regions u (openSub (test u S))).val = (S.val,∅) := by
  rw [read_region]
  exact Prod.ext (old_piece (pieces u) S) (Set.eq_empty_of_forall_notMem (test_zero u S))

theorem points (i) : (regions u (point u i)).val = (∅,{i}) := by
  rw [read_region]
  refine Prod.ext ?_ (present_self (atoms u) (fun _ _ k => injective u
    (kernel_injective k)) i)
  change (sets (pieces u)).symm (BoundedJoinIdeal.trace (lower (point u)) (point u i)) = _
  rw [trace_empty (atoms u),(sets _).symm.map_bot]
  rfl

end CountableRemainder.PartitionEvents
end
