/-
Copyright (c) 2026 LocaleLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LocaleLean contributors
-/
import LocaleLean.Integration.LiftCoframeMaps
import LocaleLean.Integration.UpperIsomorphisms

/-! # Isomorphisms of upper intervals admitting a coframe lift

The marked complemented elements in each interval are the images
of the ambient complemented elements. An isomorphism lifts to a
coframe map precisely when it takes marked elements to marked
elements. No condition on the inverse is needed for this.
-/

open Order LocaleLean.Integration
noncomputable section
namespace Order.IntervalWitness
variable {L M : Type*} [Coframe L] [Coframe M] {A : L} {B : M}
  (e : Set.Icc A ⊤ ≃o Set.Icc B ⊤)
  (r : IsRare B) (k : NoBoundary B) (b : ComplementedBasis L)
  (a : CountableMeetsAt (⊥ : L)) (s : PartitionSound M)

def Lifts (F : L → M) : Prop :=
  IsCoframeMap F ∧ ∀ x,
    intervalProjection (le_top (a := B)) (F x) = e (intervalProjection (le_top (a := A)) x)

def marked (A : L) : Set (Set.Icc A ⊤) :=
  Set.range (fun c : Clopen L => intervalProjection (le_top (a := A)) c.elt)

include r b in
theorem unique_map {F G : L → M} (h : Lifts e F) (i : Lifts e G) : F = G := by
  let z := OrderIso.refl (Set.Icc B ⊤)
  let : Fact (B ≤ ⊤) := ⟨le_top⟩
  let := (coframe le_top z).quotientCoframe (onto le_top z)
  exact (coframe le_top z).lift_unique (upper_support z r) b h.1 i.1
    (funext fun x => (h.2 x).trans (i.2 x).symm)

include r b a s in
theorem lift_iff_marked :
    (∃! F, Lifts e F) ↔ Set.MapsTo e (marked A) (marked B) := by
  let z := OrderIso.refl (Set.Icc B ⊤)
  let : Fact (B ≤ ⊤) := ⟨le_top⟩
  let := (coframe le_top z).quotientCoframe (onto le_top z)
  have j := (coframe le_top e).through_iff (coframe le_top z) (upper_support z r) b a s
  constructor
  · rintro ⟨F,h,_⟩ _ ⟨c,rfl⟩
    exact ⟨h.1.clopens c,h.2 c.elt⟩
  intro m
  obtain ⟨F,⟨u,y⟩,_⟩ := j.mpr fun c => m (Set.mem_range_self c)
  exact ⟨F,⟨u,fun x => congrFun y x⟩,fun _ h => unique_map e r b h ⟨u,fun x => congrFun y x⟩⟩

include r k b a s in
theorem lift_incoming : ∃! F, Lifts e F := by
  let z := OrderIso.refl (Set.Icc B ⊤)
  let : Fact (B ≤ ⊤) := ⟨le_top⟩
  let := (coframe le_top z).quotientCoframe (onto le_top z)
  obtain ⟨F,⟨u,y⟩,_⟩ := (coframe le_top e).through (coframe le_top z)
    (upper_support z r) b a s (onto le_top z) (upper_boundaries z k)
  exact ⟨F,⟨u,fun x => congrFun y x⟩,fun _ h => unique_map e r b h ⟨u,fun x => congrFun y x⟩⟩

theorem Lifts.trans {N : Type*} [Coframe N] {C : N}
    {e : Set.Icc A ⊤ ≃o Set.Icc B ⊤} {d : Set.Icc B ⊤ ≃o Set.Icc C ⊤}
    {F : L → M} {G : M → N} (h : Lifts e F) (i : Lifts d G) : Lifts (e.trans d) (G ∘ F) :=
  ⟨h.1.comp i.1,fun x => (i.2 _).trans (congrArg d (h.2 x))⟩

theorem Lifts.left_inverse {e : Set.Icc A ⊤ ≃o Set.Icc B ⊤} {F : L → M} {G : M → L}
    (h : Lifts e F) (i : Lifts e.symm G) (v : IsRare A) (d : ComplementedBasis L) :
    Function.LeftInverse G F := by
  have q : Lifts (e.trans e.symm) (fun x => x) :=
    ⟨IsCoframeMap.of_iso (OrderIso.refl L),fun _ => (e.symm_apply_apply _).symm⟩
  exact fun x => congrFun (unique_map _ v d (h.trans i) q) x

end Order.IntervalWitness
end
