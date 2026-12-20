/-
Copyright (c) 2026 LocaleLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LocaleLean contributors
-/
import LocaleLean.Integration.UpperDecisions

/-! # Classification of marked upper intervals

A marking on a coframe is realizable by a rare base if and only if the
coframe has countable hit tests, the marking passes local separation,
and it is a Boolean copy of the ambient complemented order.
-/

open Order LocaleLean.Integration
noncomputable section
namespace Order
variable {L M : Type*} [Coframe L] [Coframe M] {A B : L} {F : L → M}
open IntervalWitness
variable {D E : Set (Clopen M)} (b : ComplementedBasis L)
  (j : Frame.IsLindelof Lᵒᵈ) (v : CountableHitTests L)

include j in
theorem countableMeets_of_dual : CountableMeetsAt (⊥ : L) := by
  intro S l
  obtain ⟨T,d,c,k⟩ := j (show Set Lᵒᵈ from S) (l.2 (isGLB_sInf S).1)
  exact ⟨T,d,c,fun _ _ => bot_le,fun _ h => (le_sInf h).trans k⟩

def Markings (L M : Type*) [Coframe L] [Coframe M] : Set (Set (Clopen M)) :=
  {D | ∃ A : L, IsRare A ∧ ∃ e : Set.Icc A ⊤ ≃o M, decisions e = D}

def BooleanCopy (L : Type*) [Coframe L] (D : Set (Clopen M)) : Prop :=
  ∃ g : BoundedLatticeHom (Clopen L) (Clopen M), Function.Injective g ∧ Set.range g = D

namespace Markings

theorem copy (m : D ∈ Markings L M) : BooleanCopy L D := by
  obtain ⟨A,r,e,rfl⟩ := m
  exact ⟨(coframe le_top e).clopenHom,(coframe le_top e).clopens_injective
    (upper_support e r),rfl⟩

include b j in
theorem local_basis (m : D ∈ Markings L M) : DecisionBasis D := by
  obtain ⟨A,_,e,rfl⟩ := m
  exact decision_basis e b j

include b v in
theorem hits (m : D ∈ Markings L M) : CountableHitTests M := by
  obtain ⟨A,_,e,_⟩ := m
  exact (comparison le_top e).hits (coframe le_top e) (onto le_top e) b v

include b j v

theorem classify :
    D ∈ Markings L M ↔ CountableHitTests M ∧ DecisionBasis D ∧ BooleanCopy L D := by
  refine ⟨fun m => ⟨hits b v m,local_basis b j m,copy m⟩,?_⟩
  rintro ⟨t,p,g,i,rfl⟩
  have a := countableMeets_of_dual j
  let e := p.realize i b a v.sound t.sound
  refine ⟨_,p.rare i b a v.sound t.sound,e,?_⟩
  have w : (coframe le_top e).clopens = g :=
    funext fun c => Clopen.ext (p.marking i b a v.sound t.sound c)
  exact congrArg Set.range w

theorem enlarge (m : D ∈ Markings L M) (l : D ⊆ E) (k : BooleanCopy L E) :
    E ∈ Markings L M :=
  (classify b j v).mpr ⟨hits b v m,(local_basis b j m).mono l,k⟩

end Markings

end Order
end
