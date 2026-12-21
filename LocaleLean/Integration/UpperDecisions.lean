/-
Copyright (c) 2026 LocaleLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LocaleLean contributors
-/
import LocaleLean.Integration.DecisionProjection
import LocaleLean.Integration.IntervalHitTests

/-! # Full local decisions away from the base

A complemented region missing the base projects to a cut under which
all decisions lift. The complements of these cuts separate and have
countable meet witnesses.
-/

open Order LocaleLean.Integration
noncomputable section
namespace Order
variable {L M : Type*} [Coframe L] [Coframe M] {A B : L} {F : L → M}

def IsCoframeMap.clopenHom (m : IsCoframeMap F) :
    BoundedLatticeHom (Clopen L) (Clopen M) where
  toFun := m.clopens
  map_inf' x y := Clopen.ext (m.map_inf x.elt y.elt)
  map_sup' x y := Clopen.ext (m.map_sup x.elt y.elt)
  map_bot' := Clopen.ext m.map_bot
  map_top' := Clopen.ext m.map_top

namespace IntervalWitness
variable (e : Set.Icc A ⊤ ≃o M) (b : ComplementedBasis L)
  (j : Frame.IsLindelof Lᵒᵈ) (r : IsRare A)
local notation "q" => quotient (le_top (a := A)) e
local notation "h" => coframe (le_top (a := A)) e

/-- The marking in the given copy of the upper interval. -/
def decisions : Set (Clopen M) := Set.range (h).clopens

theorem subcuts {c : Clopen L} (m : A ≤ c.compl) :
    Set.Iic ((h).clopens c) ⊆ decisions e := by
  intro d w
  obtain ⟨x,s⟩ := onto le_top e d.elt
  obtain ⟨y,t⟩ := onto le_top e d.compl
  have u : q (x ⊓ c.elt) = d.elt := by
    rw [(h).map_inf,s,inf_eq_left.mpr (show d.elt ≤ q c.elt from w)]
  have v : x ⊓ c.elt ⊓ y ≤ A :=
    (upper_kill e _).mp (by rw [(h).map_inf,u,t,d.isCompl'.inf_eq_bot])
  have z : x ⊓ c.elt ⊓ y ≤ ⊥ := c.isCompl'.disjoint
    (inf_le_left.trans inf_le_right) (v.trans m)
  have l := (comparison le_top e ⊤ (x ⊓ c.elt ⊔ y)).mp
    (by rw [(h).map_sup,u,t,d.isCompl'.sup_eq_top]; exact le_top)
  rw [inf_top_eq] at l
  have k : IsCompl (x ⊓ c.elt) (y ⊔ c.compl) := by
    apply IsCompl.of_eq
    · rw [inf_sup_left]
      exact bot_unique (sup_le z
        (c.isCompl'.disjoint (inf_le_left.trans inf_le_right) inf_le_right))
    exact top_unique (l.trans (sup_le (m.trans (le_sup_of_le_right le_sup_right))
      (sup_le le_sup_left (le_sup_of_le_right le_sup_left))))
  exact ⟨⟨_,_,k⟩,Clopen.ext u⟩

include b j in
theorem witness {c : Clopen L} (m : A ≤ c.compl) :
    HasCountableMeetWitness ((h).clopens c).compl := by
  have l := (tests_icc (⟨c.compl,m,le_top⟩ : Set.Icc A ⊤) b j).mp
    ⟨fun _ => c.compl,fun _ => ⟨_,c.isCompl'.symm⟩,by simp⟩
  have w : q c.compl = e ⟨c.compl,m,le_top⟩ :=
    congrArg e (intervalProjection_fixed le_top ⟨c.compl,m,le_top⟩)
  change HasCountableMeetWitness (q c.compl)
  rw [w]
  exact l.map e

include b j in
theorem decision_basis : DecisionBasis (decisions e) := by
  intro y z l
  obtain ⟨u,rfl⟩ := e.surjective y
  obtain ⟨v,rfl⟩ := e.surjective z
  apply e.monotone
  change u.val ≤ v.val
  apply b
  rintro x ⟨t,k⟩ a
  let c : Clopen L := ⟨t,x,k.symm⟩
  have i : A ≤ c.compl := v.property.1.trans a
  have f : q c.compl = e ⟨c.compl,i,le_top⟩ :=
    congrArg e (intervalProjection_fixed le_top ⟨c.compl,i,le_top⟩)
  have r := l _ (witness e b j i) (subcuts e i)
    (show e v ≤ q c.compl from (e.monotone (show v ≤ ⟨c.compl,i,le_top⟩ from a)).trans f.ge)
  exact e.le_iff_le.mp ((show e u ≤ q c.compl from r).trans f.le)

include e b in
theorem sound (v : CountableHitTests L) : PartitionSound M :=
  ((comparison le_top e).hits (h) (onto le_top e) b v).sound

end IntervalWitness
end Order
end
