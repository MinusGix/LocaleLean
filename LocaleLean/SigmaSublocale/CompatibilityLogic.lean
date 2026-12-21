/-
Copyright (c) 2026 LocaleLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LocaleLean contributors
-/
import LocaleLean.SigmaSublocale.BooleanCompatibility

/-! # The observable σ-frame from a symmetric relation

The vertices are Boolean sublocales. Two vertices are related if
they admit a common Boolean extension. All vertices are related
to themselves, so the loop data may equally well be omitted.
-/

namespace Order
variable {T U : Type*} {R : T → T → Prop} {S : U → U → Prop}

def reverseNeighbors (R : T → T → Prop) (x y : T) : Prop :=
  ∀ z, R y z → R x z

def relationProfile (R : T → T → Prop) (y : T) : Set T :=
  {x | ∀ a, reverseNeighbors R a x → R y a → reverseNeighbors R a y}

/-- This type uses only the relation, with no order on T supplied. -/
abbrev RelationOpens (R : T → T → Prop) := (↥(Set.range (relationProfile R)))ᵒᵈ

theorem reverseNeighbors_iff (e : R ≃r S) (x y : T) :
    reverseNeighbors S (e x) (e y) ↔ reverseNeighbors R x y := by
  constructor
  · intro h z k
    exact e.map_rel_iff.mp (h _ (e.map_rel_iff.mpr k))
  intro h z k
  obtain ⟨w,rfl⟩ := e.surjective z
  exact e.map_rel_iff.mpr (h _ (e.map_rel_iff.mp k))

end Order

open Order
noncomputable section
namespace SigmaSublocale.BooleanOrder
variable {X Y : Type*} [SigmaFrame X] [SigmaFrame Y]
  (p : SigmaFrame.HasPrincipalIdeals X) (f : IsFitted X)
  (n : ∀ v : X, IsBoolean (closedSub v) → v = ⊤)
local notation "B" => BooleanOrder X

include p f n in
theorem profile (b : B) : relationProfile compatible b = closureProfile b := by
  ext a
  change (∀ t : B, reverseNeighbors compatible t a → compatible b t →
    reverseNeighbors compatible t b) ↔ ClosureBelow a b
  simp only [reverseNeighbors,← inclusion p f n]
  constructor
  · exact fun h t l z k m => h t l ((compatible_iff _ _).mpr ⟨z,k,m⟩)
  intro h t l c
  obtain ⟨y,r,s⟩ := (compatible_iff _ _).mp c
  exact h t l y r s

def fromRelation : X ≃o RelationOpens (compatible (X := X)) :=
  (logic p f).trans (Set.orderIsoOfEq _ _ (by
    rw [Set.image_univ]
    exact congrArg Set.range (funext (profile p f n)).symm)).dual

theorem fromRelation_apply (u : X) :
    (OrderDual.ofDual (fromRelation p f n u)).val = relationProfile compatible (piece p u) :=
  (profile p f n _).symm

variable (q : SigmaFrame.HasPrincipalIdeals Y) (g : IsFitted Y)
  (m : ∀ v : Y, IsBoolean (closedSub v) → v = ⊤)
local notation "C" => BooleanOrder Y
local notation "R" => (compatible (X := X))
local notation "S" => (compatible (X := Y))

def relationIsoEquiv : (R ≃r S) ≃ (X ≃o Y) :=
  Equiv.trans (β := B ≃o C)
    { toFun := fun e => ⟨e.toEquiv,fun {x y} => (inclusion q g m _ _).trans
        ((reverseNeighbors_iff e x y).trans (inclusion p f n _ _).symm)⟩
      invFun := fun e => ⟨e.toEquiv,by
        intro a b
        rw [compatible_iff,compatible_iff]
        exact ⟨by
          rintro ⟨z,l,k⟩
          exact ⟨e.symm z,e.le_symm_apply.mpr l,e.le_symm_apply.mpr k⟩,by
          rintro ⟨z,l,k⟩
          exact ⟨e z,e.monotone l,e.monotone k⟩⟩⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
    (isoEquiv p q f g)

theorem relationIso_apply (e : R ≃r S) (a : B) :
    (relationIsoEquiv p f n q g m e).sublocales a.val = (e a).val :=
  isoEquiv_apply p q f g
    ⟨e.toEquiv,fun {x y} => (inclusion q g m _ _).trans
      ((reverseNeighbors_iff e x y).trans (inclusion p f n _ _).symm)⟩ a

end SigmaSublocale.BooleanOrder
end
