/-
Copyright (c) 2026 LocaleLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LocaleLean contributors
-/
import LocaleLean.Integration.CountableRemainder
import LocaleLean.Integration.LabelSymmetries

/-! # Ideal labels on the order of all countable subsets

Each ideal is specified by a single subset. Bounded differences of
ideals are precisely countable differences of the corresponding sets.
-/

noncomputable section
namespace CountableRemainder
open Order BoundedJoinIdeal AtomFamily
variable {α P : Type*} [PartialOrder P] {S T : Set α}

def one (x : α) : Small α := ⟨{x},Set.countable_singleton _⟩

theorem small_lower (α : Type*) : IsLowerSet {s : Set α | s.Countable} :=
  fun _ _ h k => Set.Countable.mono h k

def ideals (α : Type*) : Set α ≃o BoundedJoinIdeal (Small α) where
  toFun := trace (small_lower α)
  invFun := realize (P := {s : Set α | s.Countable})
  left_inv S := by
    refine le_antisymm ((gc_realize_trace (small_lower α)).l_u_le S) (fun x k => ?_)
    exact le_realize (I := trace (small_lower α) S) (show one x ∈ (trace (small_lower α) S).val from
      Set.singleton_subset_iff.mpr k) rfl
  right_inv I := by
    refine le_antisymm (fun z h => ?_) ((gc_realize_trace (small_lower α)).le_u_l I)
    apply I.property.2 (one '' z.val)
    · rintro _ ⟨x,k,rfl⟩
      obtain ⟨_,⟨p,l,rfl⟩,m⟩ := Set.mem_sUnion.mp
        (show x ∈ ⋃₀ (Subtype.val '' I.val) from h k)
      exact I.property.1 (show one x ≤ p from Set.singleton_subset_iff.mpr m) l
    exact ⟨by rintro _ ⟨x,k,rfl⟩; exact Set.singleton_subset_iff.mpr k,
      fun _ t x k => t (Set.mem_image_of_mem one k) rfl⟩
  map_rel_iff' := by
    intro S T
    exact ⟨fun h x t => h (show one x ∈ (trace (small_lower α) S).val from
      Set.singleton_subset_iff.mpr t) rfl,fun l => (trace_coframe (small_lower α)).mono l⟩

def sets (e : Small α ≃o P) : Set α ≃o BoundedJoinIdeal P :=
  (ideals α).trans (congr e)

theorem small_principal (e : Small α ≃o P) (p : Small α) :
    sets e p.val = principal (e p) := congr_principal e p

theorem small_iff (e : Small α ≃o P) :
    (∃ p, principal p = sets e S) ↔ S.Countable := by
  refine ⟨?_,fun c => ⟨_,(small_principal e ⟨S,c⟩).symm⟩⟩
  rintro ⟨p,k⟩
  obtain ⟨z,rfl⟩ := e.surjective p
  exact ((sets e).injective ((small_principal e z).trans k)) ▸ z.property

theorem diff_iff (e : Small α ≃o P) :
    (∃ p, sets e S ≤ sets e T ⊔ principal p) ↔ (S \ T).Countable := by
  constructor
  · rintro ⟨p,l⟩
    obtain ⟨z,rfl⟩ := e.surjective p
    rw [← small_principal,← (sets e).map_sup,(sets e).le_iff_le] at l
    exact z.property.mono fun _ h => (Set.mem_union _ _ _ |>.mp (l h.1)).resolve_left h.2
  intro c
  refine ⟨e ⟨S \ T,c⟩,?_⟩
  rw [← small_principal,← (sets e).map_sup,(sets e).le_iff_le]
  exact fun x k => or_iff_not_imp_left.mpr fun n => ⟨k,n⟩

theorem mod_iff (e : Small α ≃o P) :
    ModBound (sets e S) (sets e T) ↔ (S \ T).Countable ∧ (T \ S).Countable :=
  and_congr (diff_iff e) (diff_iff e)

end CountableRemainder
end
