/-
Copyright (c) 2026 LocaleLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LocaleLean contributors
-/
import LocaleLean.SigmaSublocale.IdealLattice

/-! # Bounded-join completion preserves binary products with bottom -/

namespace Order.BoundedJoinIdeal
variable {P Q : Type*} [PartialOrder P] [PartialOrder Q]

/-- The rectangle cut out by two ideals. -/
def rectangle (I : BoundedJoinIdeal P) (J : BoundedJoinIdeal Q) :
    BoundedJoinIdeal (P × Q) := by
  refine ⟨I.val ×ˢ J.val, fun _ _ le h =>
    ⟨I.property.1 le.1 h.1, J.property.1 le.2 h.2⟩, ?_⟩
  intro S sub p lub
  constructor
  · apply I.property.2 (Prod.fst '' S) (by rintro _ ⟨y,hy,rfl⟩; exact (sub hy).1)
    refine ⟨by rintro _ ⟨y,hy,rfl⟩; exact (lub.1 hy).1, fun x h => ?_⟩
    have le : p ≤ (x,p.2) := lub.2 fun _ hy =>
      ⟨h (Set.mem_image_of_mem _ hy),(lub.1 hy).2⟩
    exact le.1
  apply J.property.2 (Prod.snd '' S) (by rintro _ ⟨y,hy,rfl⟩; exact (sub hy).2)
  refine ⟨by rintro _ ⟨y,hy,rfl⟩; exact (lub.1 hy).2, fun x h => ?_⟩
  have le : p ≤ (p.1,x) := lub.2 fun _ hy =>
    ⟨(lub.1 hy).1,h (Set.mem_image_of_mem _ hy)⟩
  exact le.2

variable [OrderBot P] [OrderBot Q]

theorem contains_bot (I : BoundedJoinIdeal P) : ⊥ ∈ I.val :=
  I.property.2 ∅ (Set.empty_subset _) ⊥ isLUB_empty

/-- Restriction to the first axis. -/
def first (I : BoundedJoinIdeal (P × Q)) : BoundedJoinIdeal P := by
  refine ⟨{p | (p,⊥) ∈ I.val}, fun _ _ le h => I.property.1
    (Prod.mk_le_mk.mpr ⟨le,le_rfl⟩) h, ?_⟩
  intro S sub p lub
  let f (x : P) : P × Q := (x,⊥)
  apply I.property.2 (f '' S) (by rintro _ ⟨y,hy,rfl⟩; exact sub hy)
  exact ⟨by rintro _ ⟨y,hy,rfl⟩; exact ⟨lub.1 hy,le_rfl⟩,
    fun x h => ⟨lub.2 fun _ hy => (h (Set.mem_image_of_mem f hy)).1,bot_le⟩⟩

/-- Restriction to the second axis. -/
def second (I : BoundedJoinIdeal (P × Q)) : BoundedJoinIdeal Q := by
  refine ⟨{q | (⊥,q) ∈ I.val}, fun _ _ le h => I.property.1
    (Prod.mk_le_mk.mpr ⟨le_rfl,le⟩) h, ?_⟩
  intro S sub p lub
  let f (y : Q) : P × Q := (⊥,y)
  apply I.property.2 (f '' S) (by rintro _ ⟨y,hy,rfl⟩; exact sub hy)
  exact ⟨by rintro _ ⟨y,hy,rfl⟩; exact ⟨le_rfl,lub.1 hy⟩,
    fun x h => ⟨bot_le,lub.2 fun _ hy => (h (Set.mem_image_of_mem f hy)).2⟩⟩

theorem rectangle_axes (I : BoundedJoinIdeal (P × Q)) : rectangle (first I) (second I) = I := by
  apply Subtype.ext
  ext p
  constructor
  · rintro ⟨h,k⟩
    let a := (p.1,(⊥ : Q))
    let b := ((⊥ : P),p.2)
    apply I.property.2 {a,b}
    · exact Set.pair_subset h k
    refine ⟨?_,fun x m => ⟨(m (Set.mem_insert a _)).1,(m (Set.mem_insert_of_mem a rfl)).2⟩⟩
    rintro _ (rfl | rfl)
    · exact ⟨le_rfl,bot_le⟩
    exact ⟨bot_le,le_rfl⟩
  intro hp
  exact ⟨I.property.1 (show (p.1,⊥) ≤ p from ⟨le_rfl,bot_le⟩) hp,
    I.property.1 (show (⊥,p.2) ≤ p from ⟨bot_le,le_rfl⟩) hp⟩

/-- Every ideal of a product is a unique rectangle. -/
def prodIso : BoundedJoinIdeal P × BoundedJoinIdeal Q ≃o BoundedJoinIdeal (P × Q) where
  toFun s := rectangle s.1 s.2
  invFun I := (first I,second I)
  left_inv s := by
    apply Prod.ext <;> apply Subtype.ext <;> ext p
    · exact ⟨fun h => h.1,fun h => ⟨h,contains_bot _⟩⟩
    exact ⟨fun h => h.2,fun h => ⟨contains_bot _,h⟩⟩
  right_inv := rectangle_axes
  map_rel_iff' := by
    intro s t
    refine ⟨fun h => ⟨fun p hp => ?_,fun q hq => ?_⟩,
      fun h _ hp => ⟨h.1 hp.1,h.2 hp.2⟩⟩
    · exact (h (show (p,⊥) ∈ (rectangle s.1 s.2).val from ⟨hp,contains_bot _⟩)).1
    exact (h (show (⊥,q) ∈ (rectangle s.1 s.2).val from ⟨contains_bot _,hq⟩)).2

end Order.BoundedJoinIdeal
