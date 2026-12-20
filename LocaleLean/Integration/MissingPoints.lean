/-
Copyright (c) 2026 LocaleLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LocaleLean contributors
-/
import LocaleLean.Integration.RestoreSymmetries
import LocaleLean.Integration.AtomicProbability

/-! # Arbitrary sets of missing points

The ideal trace together with the incidence of the missing atoms is
always an order embedding. Marking just the complemented pairs in
the two coordinates determines its image by arbitrary meets.
-/

open SigmaValuation
noncomputable section
namespace Order.AtomFamily
open BoundedJoinIdeal
variable {ι L : Type*} [Coframe L] {r : ι → L} {A B : L}
  (b : ComplementedBasis L) (a : ∀ i, IsAtom (r i))

def zeros (r : ι → L) := {A : L | ∀ i, ¬ r i ≤ A}

theorem lower (r : ι → L) : IsLowerSet (zeros r) := fun _ _ l t i h => t i (h.trans l)

def present (r : ι → L) (A : L) := {i | r i ≤ A}

def read (r : ι → L) (A : L) := (trace (lower r) A,present r A)

theorem mem_present {i : ι} : i ∈ present r A ↔ r i ≤ A := Iff.rfl

include b a in
theorem read_le : read r A ≤ read r B ↔ A ≤ B := by
  refine ⟨fun h => b _ _ ?_,fun l => ⟨(trace_coframe (lower r)).mono l,
    fun _ k => le_trans k l⟩⟩
  rintro V ⟨W,c⟩ l
  have t : A ⊓ W ∈ zeros r := by
    intro i k
    have u : r i ≤ B := h.2 (show i ∈ present r A from k.trans inf_le_left)
    have j : r i ≤ ⊥ := c.disjoint (u.trans l) (k.trans inf_le_right)
    exact (a i).ne_bot (bot_unique j)
  have u : A ⊓ W ≤ B := h.1 (show (⟨A ⊓ W,t⟩ : zeros r) ∈ (trace (lower r) A).val from
    inf_le_left)
  exact c.le_left_iff.mpr (disjoint_iff.mpr (bot_unique (c.disjoint (u.trans l) inf_le_right)))

include a

theorem present_coframe : IsCoframeMap (present r) where
  map_bot := Set.eq_empty_of_forall_notMem fun i l => (a i).ne_bot (bot_unique l)
  map_sup _ _ := Set.ext fun i => atom_or (a i)
  map_sInf S := Set.ext fun i => by
    simp only [mem_present,le_sInf_iff,Set.sInf_eq_sInter,Set.mem_sInter,Set.forall_mem_image]

theorem read_coframe : IsCoframeMap (read r) where
  map_bot := Prod.ext (trace_coframe (lower r)).map_bot (present_coframe a).map_bot
  map_sup _ _ := Prod.ext (trace_sup (lower r) _ _) ((present_coframe a).map_sup _ _)
  map_sInf S := by
    have e (S : Set (BoundedJoinIdeal (zeros r) × Set ι)) :
        sInf S = (sInf (Prod.fst '' S),sInf (Prod.snd '' S)) := by
      apply le_antisymm
      · exact ⟨le_sInf (by rintro _ ⟨x,k,rfl⟩; exact (sInf_le k).1),
          le_sInf (by rintro _ ⟨x,k,rfl⟩; exact (sInf_le k).2)⟩
      exact le_sInf (fun _ t => ⟨sInf_le (Set.mem_image_of_mem _ t),
        sInf_le (Set.mem_image_of_mem _ t)⟩)
    rw [e,Set.image_image,Set.image_image]
    exact Prod.ext ((trace_coframe (lower r)).map_sInf S) ((present_coframe a).map_sInf S)

def marks (r : ι → L) := read r '' {V | IsComplemented V}

include b

theorem read_range : Set.range (read r) =
    {z | ∃ S ⊆ marks r, sInf S = z} := by
  ext z
  constructor
  · rintro ⟨A,rfl⟩
    let D := {V | IsComplemented V ∧ A ≤ V}
    have e : sInf D = A := le_antisymm
      (b _ _ fun V c l => sInf_le ⟨c,l⟩) (le_sInf fun _ k => k.2)
    exact ⟨_,Set.image_mono (show D ⊆ {V | IsComplemented V} from fun _ k => k.1),
      ((read_coframe a).map_sInf D).symm.trans (congrArg _ e)⟩
  rintro ⟨S,s,rfl⟩
  exact ⟨sInf (read r ⁻¹' S),by
    rw [(read_coframe a).map_sInf,Set.image_preimage_eq_of_subset
      (s.trans (Set.image_subset_range _ _))]⟩

def recover : L ≃o {z | ∃ S ⊆ marks r, sInf S = z} :=
  (OrderIso.ofSurjective
    (OrderEmbedding.ofMapLEIff (Set.rangeFactorization (read r)) (fun _ _ => read_le b a))
    Set.rangeFactorization_surjective).trans (Set.orderIsoOfEq _ _ (read_range b a))

end Order.AtomFamily
end
