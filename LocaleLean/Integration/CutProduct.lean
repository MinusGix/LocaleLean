/-
Copyright (c) 2026 LocaleLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LocaleLean contributors
-/
import LocaleLean.Integration.PastingDecisions

/-! # An arbitrary product interval from disjoint relative cuts

All index sizes are allowed. The lower endpoint retains the part
missed by the components. There is no infinite distributivity assumption
on intersections with a general region.
-/

open Order LocaleLean.Integration
noncomputable section
namespace Order
variable {L M : Type*} [Coframe L] [Coframe M] {A B : L} {F : L → M}
variable {ι τ : Type*} {Y : L}

structure CutFamily (Y : L) (ι : Type*) where
  test : ι → Clopen L
  nonzero : ∀ i, Y ⊓ (test i).elt ≠ ⊥
  pair : Pairwise (fun i j => Disjoint (Y ⊓ (test i).elt) (Y ⊓ (test j).elt))

namespace CutFamily
variable (f : CutFamily Y ι)

def piece (i : ι) := Y ⊓ (f.test i).elt

def rest := Y ⊓ ⨅ i, (f.test i).compl

theorem rest_le : f.rest ≤ Y := inf_le_left

theorem misses (i) : f.rest ≤ (f.test i).compl := inf_le_right.trans (iInf_le _ i)

theorem pieces (i j) (n : j ≠ i) : f.piece j ≤ (f.test i).compl := by
  apply (f.test i).isCompl'.le_right_iff.mpr
  exact fun _ v w => f.pair n v (le_inf (v.trans inf_le_left) w)

def reindex (k : τ ↪ ι) : CutFamily Y τ where
  test i := f.test (k i)
  nonzero i := f.nonzero (k i)
  pair := fun _ _ n => f.pair (k.injective.ne n)

def project (x : Set.Icc f.rest Y) (i : ι) : Set.Iic (f.piece i) :=
  ⟨x.val ⊓ (f.test i).elt,inf_le_inf_right _ x.property.2⟩

theorem compare (x y : Set.Icc f.rest Y) :
    f.project x ≤ f.project y ↔ x ≤ y := by
  refine ⟨fun h => ?_,fun k _ => inf_le_inf_right _ (show x.val ≤ y.val from k)⟩
  have l : x.val ≤ y.val ⊔ ⨅ i, (f.test i).compl := by
    rw [sup_iInf_eq]
    exact le_iInf fun i => (f.test i).isCompl'.le_sup_right_iff_inf_left_le.mpr
      ((show x.val ⊓ (f.test i).elt ≤ y.val ⊓ (f.test i).elt from h i).trans inf_le_left)
  have e := le_inf x.property.2 l
  rw [inf_sup_left,inf_eq_right.mpr y.property.2] at e
  exact e.trans (sup_le le_rfl y.property.1)

def assemble (u : ∀ i, Set.Iic (f.piece i)) : Set.Icc f.rest Y :=
  ⟨f.rest ⊔ ⨆ i, (u i).val,le_sup_left,
    sup_le f.rest_le (iSup_le fun i => (u i).property.trans inf_le_left)⟩

theorem select (u : ∀ i, Set.Iic (f.piece i)) : f.project (f.assemble u) = u := by
  funext i
  apply Subtype.ext
  refine le_antisymm ((f.test i).isCompl'.inf_left_le_of_le_sup_right ?_)
    (le_inf ((le_iSup (fun j => (u j).val) i).trans le_sup_right)
      ((u i).property.trans inf_le_right))
  refine sup_le ((f.misses i).trans le_sup_right) (iSup_le fun j => ?_)
  by_cases h : j = i
  · subst j
    exact le_sup_left
  exact (u j).property.trans ((f.pieces _ _ h).trans le_sup_right)

def product : Set.Icc f.rest Y ≃o (∀ i, Set.Iic (f.piece i)) :=
  OrderIso.ofSurjective (OrderEmbedding.ofMapLEIff f.project f.compare)
    (fun u => ⟨_,f.select u⟩)

end CutFamily
end Order
end
