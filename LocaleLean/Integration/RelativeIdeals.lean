/-
Copyright (c) 2026 LocaleLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LocaleLean contributors
-/
import LocaleLean.Integration.WitnessRestriction

/-! # Bounded-join reconstruction passes to every interval

Start with a lower set P representing the entire lattice by
bounded-join ideals. In [A,B] use those Z for which Z minus A
belongs to P. Neither endpoint needs any compactness property.
-/

open Order
noncomputable section
namespace Order
variable {L : Type*} [Coframe L] {P : Set L} {A B : L}

def RelativeParts (P : Set L) (A B : L) : Set L :=
  {Z | Z ∈ Set.Icc A B ∧ Z \ A ∈ P}

namespace RelativeParts
open BoundedJoinIdeal
variable (l : IsLowerSet P) (ab : A ≤ B)
local notation "R" => (RelativeParts P A B)

theorem down (l : IsLowerSet P) {x y : L}
    (a : A ≤ x) (h : x ≤ y) (z : y ∈ RelativeParts P A B) :
    x ∈ RelativeParts P A B :=
  ⟨⟨a,h.trans z.1.2⟩,l (sdiff_le_iff.mpr (h.trans (sdiff_le_iff.mp le_rfl))) z.2⟩

def ideals (l : IsLowerSet P) (Z : Set.Icc A B) : BoundedJoinIdeal R := by
  refine ⟨{x | x.val ≤ Z.val},fun _ _ h m => le_trans h m,?_⟩
  intro S s x k
  let y : R := ⟨x.val ⊓ Z.val,down l (le_inf x.property.1.1 Z.property.1)
    inf_le_left x.property⟩
  have h : x ≤ y := k.2 fun _ t => le_inf (k.1 t) (s t)
  exact (show x.val ≤ x.val ⊓ Z.val from h).trans inf_le_right

theorem raised (l : IsLowerSet P) (ab : A ≤ B) (p : P) (h : p.val ≤ B) :
    A ⊔ p.val ∈ R :=
  ⟨⟨le_sup_left,sup_le ab h⟩,l (sdiff_le_iff.mpr le_rfl) p.property⟩

def below (I : BoundedJoinIdeal R) : Set P :=
  {p | ∃ x ∈ I.val, p.val ≤ x.val}

include l ab in
theorem below_iff (I : BoundedJoinIdeal R) (p : P) (h : p.val ≤ B) :
    p ∈ below I ↔ (⟨_,raised l ab p h⟩ : R) ∈ I.val := by
  refine ⟨?_,fun m => ⟨_,m,le_sup_right⟩⟩
  rintro ⟨x,m,k⟩
  exact I.property.1 (show A ⊔ p.val ≤ x.val from sup_le x.property.1.1 k) m

include l ab in
theorem complete (I : BoundedJoinIdeal R) (S : Set P) (g : S ⊆ below I)
    (p : P) (k : IsLUB S p) : p ∈ below I := by
  have u : ∀ y ∈ S, y.val ≤ B := by
    intro y m
    obtain ⟨x,_,t⟩ := g m
    exact t.trans x.property.1.2
  obtain ⟨z,t,e⟩ := lub_of_bound l S p.property (fun _ i => k.1 i)
  have w : p.val = sSup (Subtype.val '' S) := by rw [k.unique t,e]
  have b : p.val ≤ B := w.le.trans (sSup_le (by rintro _ ⟨q,v,rfl⟩; exact u _ v))
  let f (x : S) : R := ⟨_,raised l ab x.val (u _ x.property)⟩
  apply (below_iff l ab I p b).mpr
  refine I.property.2 (Set.range f) (Set.range_subset_iff.mpr fun x =>
    (below_iff l ab I x.val (u _ x.property)).mp (g x.property)) _ ⟨?_,?_⟩
  · rintro _ ⟨q,rfl⟩
    exact sup_le_sup le_rfl (show q.val.val ≤ p.val from k.1 q.property)
  intro y d
  change A ⊔ p.val ≤ y.val
  rw [w]
  refine sup_le y.property.1.1 (sSup_le ?_)
  rintro _ ⟨q,v,rfl⟩
  exact le_sup_right.trans (show (f ⟨q,v⟩).val ≤ y.val from d (Set.mem_range_self _))

def extend (l : IsLowerSet P) (ab : A ≤ B) (I : BoundedJoinIdeal R) : BoundedJoinIdeal P :=
  ⟨below I,fun _ _ h ⟨x,m,k⟩ => ⟨x,m,le_trans h k⟩,complete l ab I⟩


variable (e : L ≃o BoundedJoinIdeal P) (g : ∀ z p, p ∈ (e z).val ↔ p.val ≤ z)
include ab e g l

theorem compare (U V : Set.Icc A B) :
    ideals l U ≤ ideals l V ↔ U ≤ V := by
  refine ⟨fun h => ?_,fun k _ m => le_trans m k⟩
  apply e.le_iff_le.mp
  intro p m
  have t := (g _ _).mp m
  let x : R := ⟨_,raised l ab p (t.trans U.property.2)⟩
  exact (g _ _).mpr (le_sup_right.trans
    (show x.val ≤ V.val from h (show x ∈ (ideals l U).val from sup_le U.property.1 t)))

theorem onto (I : BoundedJoinIdeal R) : ∃ z : Set.Icc A B, ideals l z = I := by
  let J := extend l ab I
  let u := e.symm J
  have m (p : P) : p ∈ below I ↔ p.val ≤ u := by
    change p ∈ J.val ↔ _
    rw [← g,e.apply_symm_apply]
  have y : u ≤ B := by
    apply e.symm_apply_le.mpr
    intro p h
    obtain ⟨x,_,k⟩ := h
    exact (g _ _).mpr (k.trans x.property.1.2)
  refine ⟨⟨A ⊔ u,le_sup_left,sup_le ab y⟩,Subtype.ext (Set.ext fun z => ?_)⟩
  let p : P := ⟨z.val \ A,z.property.2⟩
  change z.val ≤ A ⊔ u ↔ _
  rw [← sdiff_le_iff]
  have v : p ∈ below I ↔ z ∈ I.val := by
    rw [below_iff l ab _ _ (show p.val ≤ B from sdiff_le.trans z.property.1.2)]
    have a : A ⊔ p.val = z.val :=
      (sup_comm _ _).trans (sdiff_sup_cancel z.property.1.1)
    exact iff_of_eq (congrArg (· ∈ I.val) (Subtype.ext a))
  exact (m p).symm.trans v

def intervalIso (l : IsLowerSet P) (ab : A ≤ B) (e : L ≃o BoundedJoinIdeal P)
    (g : ∀ z p, p ∈ (e z).val ↔ p.val ≤ z) : Set.Icc A B ≃o BoundedJoinIdeal R :=
  OrderIso.ofSurjective (OrderEmbedding.ofMapLEIff (ideals l) (compare l ab e g))
    (onto l ab e g)

end RelativeParts
end Order
end
