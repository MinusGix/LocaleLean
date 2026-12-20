/-
Copyright (c) 2026 LocaleLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LocaleLean contributors
-/
import LocaleLean.SigmaSublocale.ClearIsomorphisms

/-! # Recovering the observable logic from the order of Boolean sublocales

The elements of the reconstructed logic are sets of Boolean pieces,
ordered by reverse inclusion. No marking or ambient lattice is needed
when σ-ideals are principal and the σ-frame is fitted.
-/

namespace Order
variable {P : Type*} [PartialOrder P]

def closureProfile (y : P) : Set P := {x | ClosureBelow x y}

abbrev ClosureOpens (S : Set P) := (↥(closureProfile '' S))ᵒᵈ

end Order

open Order
noncomputable section
namespace SigmaSublocale
variable {X Y : Type*} [SigmaFrame X] [SigmaFrame Y]
  (p : SigmaFrame.HasPrincipalIdeals X) (q : SigmaFrame.HasPrincipalIdeals Y)
  (f : IsFitted X) (g : IsFitted Y)

namespace ClearOrder

def openOrder :
    X ≃o ClosureOpens (Set.range (principal (X := X))) := by
  let t (u : X) : ClosureOpens (Set.range (principal (X := X))) :=
    OrderDual.toDual ⟨_,principal u,Set.mem_range_self u,rfl⟩
  have r (u v : X) : t u ≤ t v ↔ u ≤ v := by
    refine ⟨fun l => (compare f v u).mp (l ((compare f v v).mpr le_rfl)),?_⟩
    intro h a b
    exact (closure f a u).mpr (((closure f a v).mp b).trans (closedSub_anti h))
  apply OrderIso.ofSurjective (OrderEmbedding.ofMapLEIff t r)
  intro y
  obtain ⟨_,⟨u,rfl⟩,z⟩ := (OrderDual.ofDual y).property
  exact ⟨u,Subtype.ext z⟩

include p in
theorem principal_onto : Function.Surjective (principal (X := X)) := by
  intro a
  obtain ⟨_,I,rfl⟩ := a
  obtain ⟨u,k,h⟩ := p I
  have r : SigmaIdeal.principal u = I :=
    SetLike.ext fun _ => ⟨fun l => I.down_closed l k,h _⟩
  exact ⟨u,congrArg entry r⟩

end ClearOrder

/-- Booleanity refers to the quotient σ-frame. -/
abbrev BooleanOrder (X : Type*) [SigmaFrame X] := {z : SigmaSublocale X // IsBoolean z}

namespace BooleanOrder
open ClearOrder

def clears : BooleanOrder X ≃o ClearOrder X where
  toFun z := ⟨z.val,by
    obtain ⟨u,l⟩ := (isBoolean_iff_clear p z.val).mp z.property
    exact ⟨_,l.symm⟩⟩
  invFun a := ⟨a.val,by
    obtain ⟨u,rfl⟩ := principal_onto p a
    exact isBoolean_clear p u⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_rel_iff' := Iff.rfl

def piece (u : X) : BooleanOrder X := ⟨_,isBoolean_clear p u⟩

theorem piece_onto : Function.Surjective (piece p) := by
  intro a
  obtain ⟨u,l⟩ := (isBoolean_iff_clear p _).mp a.property
  exact ⟨u,Subtype.ext l.symm⟩

include f in
theorem hull (a : BooleanOrder X) (u : X) :
    ClosureBelow a (piece p u) ↔ a.val ≤ closedSub u :=
  (ClosureBelow.map_iff (clears p) _ _).symm.trans (closure f _ _)

include f in
theorem test (u v : X) : ClosureBelow (piece p u) (piece p v) ↔ v ≤ u :=
  (hull p f _ _).trans (zero _ _)

def logic : X ≃o ClosureOpens (Set.univ : Set (BooleanOrder X)) := by
  let t (u : X) : ClosureOpens (Set.univ : Set (BooleanOrder X)) :=
    OrderDual.toDual ⟨_,piece p u,Set.mem_univ _,rfl⟩
  have r (u v : X) : t u ≤ t v ↔ u ≤ v := by
    refine ⟨fun l => (test p f v u).mp (l ((test p f v v).mpr le_rfl)),?_⟩
    intro h a b
    exact (hull p f a u).mpr (((hull p f a v).mp b).trans (closedSub_anti h))
  apply OrderIso.ofSurjective (OrderEmbedding.ofMapLEIff t r)
  intro y
  obtain ⟨a,_,z⟩ := (OrderDual.ofDual y).property
  obtain ⟨u,rfl⟩ := piece_onto p a
  exact ⟨u,Subtype.ext z⟩

theorem logic_apply (u : X) :
    (OrderDual.ofDual (logic p f u)).val = closureProfile (piece p u) := rfl

def toClears (e : BooleanOrder X ≃o BooleanOrder Y) :
    {j : ClearOrder X ≃o ClearOrder Y // Marked j} :=
  ⟨(clears p).symm.trans (e.trans (clears q)),fun _ =>
    ⟨fun _ => principal_onto q _,fun _ => principal_onto p _⟩⟩

def isoEquiv : (BooleanOrder X ≃o BooleanOrder Y) ≃ (X ≃o Y) :=
  Equiv.trans
    { toFun := toClears p q
      invFun := fun j => (clears p).trans (j.val.trans (clears q).symm)
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
    (ClearOrder.isoEquiv f g)

theorem isoEquiv_apply (e : BooleanOrder X ≃o BooleanOrder Y) (a : BooleanOrder X) :
    (isoEquiv p q f g e).sublocales a.val = (e a).val :=
  isomorphism_apply f g (toClears p q e).val (toClears p q e).property (clears p a)

theorem extend_unique (e : BooleanOrder X ≃o BooleanOrder Y)
    (t : SigmaSublocale X ≃o SigmaSublocale Y) (h : ∀ a : BooleanOrder X, t a.val = (e a).val) :
    t = (isoEquiv p q f g e).sublocales :=
  sublocales_unique (fun a =>
    (h ((clears p).symm a)).trans (isoEquiv_apply p q f g e _).symm)

end BooleanOrder
end SigmaSublocale
end
