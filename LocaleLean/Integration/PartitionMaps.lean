/-
Copyright (c) 2026 LocaleLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LocaleLean contributors
-/
import LocaleLean.Integration.ComplementedMaps
import LocaleLean.Integration.PartitionCompletion

/-! # Extending maps on the Boolean algebra of complemented regions

On partition-sound coframes the criterion only uses the two Boolean
algebras. In particular every order isomorphism lifts.
-/

open LocaleLean.Integration
noncomputable section
namespace Order
variable {L : Type*} [Coframe L] {K : Type*} [Coframe K]
  {g : BoundedLatticeHom (Clopen L) (Clopen K)}
  {C D : Type*} [BooleanAlgebra C] [BooleanAlgebra D]

/-- Carry the distinguished Boolean partition sums to partition sums. -/
def PreservesPartitions (g : BoundedLatticeHom C D) : Prop :=
  ∀ ⦃f : ℕ → C⦄ ⦃a⦄, PartitionSum f a → PartitionSum (g ∘ f) (g a)

def isoBoolean (e : C ≃o D) : BoundedLatticeHom C D := e

theorem PreservesPartitions.iso (e : C ≃o D) : PreservesPartitions (isoBoolean e) := by
  intro f a h
  exact h.mapIso e

theorem PreservesPartitions.covers (t : PartitionSound K)
    (h : PreservesPartitions g) : RespectsCovers g :=
  fun _ _ p k => t (h (k.partition p))

theorem RespectsCovers.partitions (s : PartitionSound L)
    (h : RespectsCovers g) : PreservesPartitions g :=
  fun _ _ k => (h _ _ k.pair (s k)).partition (fun _ _ n => (k.pair n).map g)

/-- General extension criterion in terms of genuine covers. -/
theorem respects_iff_extends (b : ComplementedBasis L) (m : CountableMeetsAt (⊥ : L)) :
    RespectsCovers g ↔ ∃! F, IsCoframeMap F ∧ ∀ a, F a.elt = (g a).elt := by
  constructor
  · intro h
    exact ⟨_,⟨h.coframe b m,onCoframe_elt g⟩,fun F k =>
      IsCoframeMap.clopen_ext b k.1 (h.coframe b m) (fun a =>
        (k.2 a).trans (onCoframe_elt g a).symm)⟩
  rintro ⟨_,⟨h,e⟩,_⟩
  exact h.respects e

/-- For sound source and target this uses only the complemented orders. -/
theorem partitions_iff_extends (b : ComplementedBasis L) (m : CountableMeetsAt (⊥ : L))
    (s : PartitionSound L) (t : PartitionSound K) :
    PreservesPartitions g ↔ ∃! F, IsCoframeMap F ∧ ∀ a, F a.elt = (g a).elt :=
  (Iff.intro (PreservesPartitions.covers t) (RespectsCovers.partitions s)).trans
    (respects_iff_extends b m)

theorem partitions_iff_regions {X Y : Type*} [SigmaFrame X] [SigmaFrame Y]
    (s : SigmaFrame.HasCountableBasis X) (t : SigmaFrame.HasCountableBasis Y)
    (k : BoundedLatticeHom (Clopen (SigmaSublocale X)) (Clopen (SigmaSublocale Y))) :
    PreservesPartitions k ↔ ∃! F, IsCoframeMap F ∧ ∀ a, F a.elt = (k a).elt :=
  partitions_iff_extends (basis_regions X) SigmaSublocale.countableMeets_bot
    (hitTests_regions s).sound (hitTests_regions t).sound

private theorem inverse_onCoframe (b : ComplementedBasis L) (m : CountableMeetsAt (⊥ : L))
    (d : ComplementedBasis K) (n : CountableMeetsAt (⊥ : K))
    (s : PartitionSound L) (t : PartitionSound K) (e : Clopen L ≃o Clopen K) :
    Function.LeftInverse (onCoframe (isoBoolean e.symm)) (onCoframe (isoBoolean e)) := by
  have u := ((PreservesPartitions.iso e).covers t).coframe b m
  have v := ((PreservesPartitions.iso e.symm).covers s).coframe d n
  have q := IsCoframeMap.clopen_ext b (u.comp v) (IsCoframeMap.of_iso (OrderIso.refl L))
    (fun a => by
      rw [Function.comp_apply,onCoframe_elt,onCoframe_elt]
      exact congrArg Clopen.elt (e.symm_apply_apply a))
  exact fun x => congrFun q x

/-- The isomorphism of the whole coframes with specified Boolean restriction. -/
def complementedIso (b : ComplementedBasis L) (m : CountableMeetsAt (⊥ : L))
    (d : ComplementedBasis K) (n : CountableMeetsAt (⊥ : K))
    (s : PartitionSound L) (t : PartitionSound K) (e : Clopen L ≃o Clopen K) : L ≃o K where
  toFun := onCoframe (isoBoolean e)
  invFun := onCoframe (isoBoolean e.symm)
  left_inv := inverse_onCoframe b m d n s t e
  right_inv := inverse_onCoframe d n b m t s e.symm
  map_rel_iff' := by
    intro x y
    have h := inverse_onCoframe b m d n s t e
    exact ⟨fun k => (h x).ge.trans
      ((onCoframe_mono (isoBoolean e.symm) k).trans (h y).le),fun k =>
      onCoframe_mono (isoBoolean e) k⟩

theorem complementedIso_elt (b : ComplementedBasis L) (m : CountableMeetsAt (⊥ : L))
    (d : ComplementedBasis K) (n : CountableMeetsAt (⊥ : K))
    (s : PartitionSound L) (t : PartitionSound K) (e : Clopen L ≃o Clopen K) (a : Clopen L) :
    complementedIso b m d n s t e a.elt = (e a).elt :=
  onCoframe_elt (isoBoolean e) a

end Order
end
