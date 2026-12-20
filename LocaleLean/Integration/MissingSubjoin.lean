/-
Copyright (c) 2026 LocaleLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LocaleLean contributors
-/
import LocaleLean.Integration.PartitionMaps
import LocaleLean.Integration.RegularKernel

/-! # Nonempty rare regions force a missing Boolean subjoin

Under countable selection on complemented elements and partition soundness,
the complemented algebra is countably complete only when every region is
complemented. The obstruction is witnessed by a single disjoint sequence.
-/

open SigmaCompleteLattice
open LocaleLean.Integration

namespace Order
variable {L : Type*} [Coframe L]

/-- A disjoint sequence whose Boolean supremum is top can miss any rare part. -/
theorem sequence_missing (basis : ComplementedBasis L) (cc : ComplementedCCC L)
    {A : L} (r : IsRare A) :
    ∃ w : ℕ → Clopen L, Pairwise (fun i j => Disjoint (w i) (w j)) ∧
      IsLUB (Set.range w) ⊤ ∧ ∀ i, A ≤ (w i).compl := by
  obtain ⟨f,c,d,e⟩ := (cc.rare_iff basis).mp r
  choose g k using c
  let v (i : ℕ) : Clopen L := ⟨_,_,k i⟩
  let w := PartitionSum.refineSeq v ⊤
  have l : IsLUB (Set.range w) ⊤ := by
    refine ⟨fun _ _ => le_top,fun b h => ?_⟩
    have q := (PartitionSum.refine_miss v ⊤ b.compl).mp fun i =>
      (show bᶜ ≤ (w i)ᶜ from compl_le_compl_iff_le.mpr (h (Set.mem_range_self i)))
    change (⊤ : L) ≤ b.elt
    rw [← e]
    apply σSup_le
    intro i
    have u : b.compl ≤ (v i).compl := by simpa only [Clopen.coe_top,inf_top_eq] using q i
    exact (show v i ≤ b from compl_le_compl_iff_le.mp u)
  have z : ∀ i, A ≤ (w i).compl :=
    (PartitionSum.refine_miss v ⊤ A).mpr fun i =>
      inf_le_left.trans ((v i).isCompl'.le_right_iff.mpr (d i).symm)
  exact ⟨w,PartitionSum.refine_pair _ _,l,z⟩

/-- A disjoint sequence can have top as supremum while leaving a specified
nonempty part untouched. There must then be a missing subjoin. -/
theorem missing_of_rare (basis : ComplementedBasis L) (cc : ComplementedCCC L)
    (t : PartitionSound L) {A : L} (r : IsRare A) (n : A ≠ ⊥) :
    ∃ w : ℕ → Clopen L, Pairwise (fun i j => Disjoint (w i) (w j)) ∧
      IsLUB (Set.range w) ⊤ ∧ (∀ i, A ≤ (w i).compl) ∧
      ∃ S : Set ℕ, ¬ ∃ v, IsLUB (w '' S) v := by
  obtain ⟨w,p,l,z⟩ := sequence_missing basis cc r
  refine ⟨w,p,l,z,?_⟩
  by_contra m
  have h : PartitionSum w ⊤ := ⟨p,l,fun S =>
    Classical.byContradiction fun u => m ⟨S,u⟩⟩
  exact n (bot_unique ((t h A).mpr z))

/-- Under these assumptions even countable completeness of the Boolean
part forces the whole coframe to be Boolean. -/
theorem all_complemented_iff (basis : ComplementedBasis L) (cc : ComplementedCCC L)
    (t : PartitionSound L) :
    (∀ A : L, IsComplemented A) ↔
      ∀ w : ℕ → Clopen L, Pairwise (fun i j => Disjoint (w i) (w j)) →
        ∀ S : Set ℕ, ∃ v, IsLUB (w '' S) v := by
  constructor
  · intro k w _ S
    obtain ⟨v,e⟩ := k (⨆ i ∈ S, (w i).elt)
    refine ⟨⟨_,v,e⟩,?_,fun b h => iSup₂_le fun i hi => h ⟨i,hi,rfl⟩⟩
    rintro _ ⟨i,hi,rfl⟩
    exact le_iSup₂_of_le i hi le_rfl
  intro h A
  refine ⟨￢A, IsCompl.of_eq ?_ (codisjoint_iff.mp codisjoint_hnot_right)⟩
  by_contra m
  obtain ⟨w,p,_,_,S,b⟩ := missing_of_rare basis cc t (rare_boundary A) m
  exact b (h w p S)

end Order
