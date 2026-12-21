/-
Copyright (c) 2026 LocaleLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LocaleLean contributors
-/
import LocaleLean.Integration.CutExtensions

/-! # The intrinsic family of local cuts

Call a complemented cut small when its complement admits countable
meet witnesses. This construction works in a coframe without a
countable selection property at bottom.
-/

open Order LocaleLean.Integration
noncomputable section
namespace Order
variable {L M : Type*} [Coframe L] [Coframe M] {A B : L} {F : L → M}

def smallCuts (L : Type*) [Coframe L] : Set (Clopen L) :=
  {a | HasCountableMeetWitness a.compl}

theorem smallCuts_bot : (⊥ : Clopen L) ∈ smallCuts L := by
  change HasCountableMeetWitness (⊤ : L)
  rintro S ⟨x,h⟩ _
  exact ⟨{x},Set.singleton_subset_iff.mpr h,Set.singleton_nonempty _,Set.countable_singleton _,
    fun _ _ => le_top⟩

theorem smallCuts_lower : IsLowerSet (smallCuts L) := by
  intro d a l t S n k
  let u := fun x : L => x ⊓ a.elt
  obtain ⟨T,h,v,c,q⟩ := t _ (n.image u) (by
    intro y m
    have r : y ≤ a.compl := k y fun _ j =>
      (show y ≤ u _ from m (Set.mem_image_of_mem _ j)).trans inf_le_left
    obtain ⟨x,j⟩ := n
    exact (a.isCompl'.disjoint ((m (Set.mem_image_of_mem u j)).trans inf_le_right) r).trans
      bot_le)
  obtain ⟨w,e⟩ := c.exists_eq_range v
  subst T
  choose f i r using fun j => show ∃ x ∈ S, u x = w j from h (Set.mem_range_self j)
  refine ⟨Set.range f,Set.range_subset_iff.mpr i,Set.range_nonempty _,Set.countable_range _,
    fun y m => a.isCompl'.le_right_iff.mpr ?_⟩
  apply disjoint_iff.mpr
  apply bot_unique
  refine d.isCompl'.disjoint (inf_le_right.trans l) (q (y ⊓ a.elt) ?_)
  rintro _ ⟨j,rfl⟩
  rw [← r]
  exact inf_le_inf (m (Set.mem_range_self j)) le_rfl

theorem smallCuts_partition (s : PartitionSound L) : IsPartitionIdeal (smallCuts L) := by
  refine ⟨smallCuts_lower,smallCuts_bot,fun f a k m => ?_⟩
  change HasCountableMeetWitness a.compl
  rw [← RegionsCover.iff_meet.mp (s k)]
  exact HasCountableMeetWitness.of_dual (Frame.IsLindelofElem.σSup
    (fun n => OrderDual.toDual (f n).compl) fun n => HasCountableMeetWitness.dual (m n))

def DecisionBasis.cuts {D : Set (Clopen L)} (p : DecisionBasis D) (m : ⊥ ∈ D) :
    CutBasis L where
  carrier := {a | a ∈ smallCuts L ∧ Set.Iic a ⊆ D}
  empty := ⟨smallCuts_bot,fun x h => (show x = ⊥ from bot_unique h).symm ▸ m⟩
  lower := fun _ _ l h => ⟨smallCuts_lower l h.1,(Set.Iic_subset_Iic.mpr l).trans h.2⟩
  small := fun _ h => h.1
  test := fun x y t => p x y fun a c k => t a ⟨c,k⟩

abbrev LocalSeparation (L : Type*) [Coframe L] := DecisionBasis (Set.univ : Set (Clopen L))

def localCuts (p : LocalSeparation L) : CutBasis L where
  carrier := smallCuts L
  empty := smallCuts_bot
  lower := smallCuts_lower
  small := fun _ t => t
  test := fun x y h => p x y fun c t _ => h c t

theorem smallCuts_map (e : L ≃o M) {c : Clopen L} (h : c ∈ smallCuts L) :
    (IsCoframeMap.of_iso e).clopens c ∈ smallCuts M :=
  HasCountableMeetWitness.map e h

def smallCutsIso (e : L ≃o M) : ↥(smallCuts L) ≃o ↥(smallCuts M) where
  toFun x := ⟨_,smallCuts_map e x.property⟩
  invFun x := ⟨_,smallCuts_map e.symm x.property⟩
  left_inv x := Subtype.ext (Clopen.ext (e.symm_apply_apply _))
  right_inv x := Subtype.ext (Clopen.ext (e.apply_symm_apply _))
  map_rel_iff' := by
    intro x y
    change e x.val.elt ≤ e y.val.elt ↔ x.val.elt ≤ y.val.elt
    exact e.le_iff_le

/-- Every isomorphism of the small cuts comes from a unique isomorphism. -/
def localEquiv (p : LocalSeparation L) (q : LocalSeparation M)
    (s : PartitionSound L) (t : PartitionSound M) :
    (L ≃o M) ≃ (↥(smallCuts L) ≃o ↥(smallCuts M)) where
  toFun := smallCutsIso
  invFun e := (localCuts p).extend (localCuts q) s t e
  left_inv f := by
    apply OrderIso.ext
    apply (localCuts p).determines s (IsCoframeMap.of_iso _) (IsCoframeMap.of_iso _)
    exact (localCuts p).extend_elt (localCuts q) s t (smallCutsIso f)
  right_inv e := by
    apply OrderIso.ext
    funext c
    exact Subtype.ext (Clopen.ext ((localCuts p).extend_elt (localCuts q) s t e c))

end Order
end
