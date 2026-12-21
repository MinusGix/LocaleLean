/-
Copyright (c) 2026 LocaleLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LocaleLean contributors
-/
import LocaleLean.Integration.ContinuityDomain

/-! # Recognizing observables from a single order action

Look for algebras of complemented tests whose countable joins in the
ambient order are still complemented. Require also that every test
in the algebra have a predecessor in the algebra.
-/

namespace Order
variable {D E : Type*} [CompleteLattice D] [CompleteLattice E]
  {S : Set D} {F : D → D} {G : E → E}

/-- A Boolean family with complemented *ambient* countable joins.
The joins need not be members of the family. -/
structure TestAlgebra (S : Set D) : Prop where
  bot : ⊥ ∈ S
  inf : ∀ ⦃x y⦄, x ∈ S → y ∈ S → x ⊓ y ∈ S
  sup : ∀ ⦃x y⦄, x ∈ S → y ∈ S → x ⊔ y ∈ S
  compl : ∀ x ∈ S, ∃ y ∈ S, IsCompl x y
  countable : ∀ v : ℕ → D, (∀ n, v n ∈ S) → IsComplemented (⨆ n, v n)

def HasPredecessors (F : D → D) (S : Set D) := ∀ x ∈ S, ∃ y ∈ S, F y = x

def InvariantTests (F : D → D) : Set D :=
  {x | ∃ S, TestAlgebra S ∧ HasPredecessors F S ∧ x ∈ S}

def InvariantOpens (F : D → D) : Set D :=
  {x | ∃ v : ℕ → D, (∀ n, v n ∈ InvariantTests F) ∧ (⨆ n, v n) = x}

theorem TestAlgebra.map (t : TestAlgebra S) (e : D ≃o E) : TestAlgebra (e '' S) where
  bot := ⟨_,t.bot,e.map_bot⟩
  inf := by
    rintro _ _ ⟨x,m,rfl⟩ ⟨y,k,rfl⟩
    exact ⟨_,t.inf m k,e.map_inf x y⟩
  sup := by
    rintro _ _ ⟨x,m,rfl⟩ ⟨y,k,rfl⟩
    exact ⟨_,t.sup m k,e.map_sup x y⟩
  compl := by
    rintro _ ⟨x,m,rfl⟩
    obtain ⟨y,k,c⟩ := t.compl _ m
    exact ⟨_,Set.mem_image_of_mem e k,e.isCompl_iff.mp c⟩
  countable v m := by
    choose x a b using m
    obtain ⟨y,c⟩ := t.countable x a
    have r := e.isCompl_iff.mp c
    rw [e.map_iSup,show (fun i => e (x i)) = v from funext b] at r
    exact ⟨_,r⟩

theorem invariant_map {x : D} (e : D ≃o E) (h : ∀ y, G (e y) = e (F y))
    (m : x ∈ InvariantTests F) : e x ∈ InvariantTests G := by
  obtain ⟨S,t,a,k⟩ := m
  refine ⟨_,t.map e,?_,Set.mem_image_of_mem _ k⟩
  rintro _ ⟨y,l,rfl⟩
  obtain ⟨z,n,rfl⟩ := a y l
  exact ⟨_,Set.mem_image_of_mem _ n,h z⟩

theorem invariant_opens_map {x : D} (e : D ≃o E) (h : ∀ y, G (e y) = e (F y))
    (m : x ∈ InvariantOpens F) : e x ∈ InvariantOpens G := by
  obtain ⟨v,k,rfl⟩ := m
  exact ⟨_,fun n => invariant_map e h (k n),(e.map_iSup v).symm⟩

theorem invariant_opens_iff (e : D ≃o E) (h : ∀ y, G (e y) = e (F y)) (x : D) :
    e x ∈ InvariantOpens G ↔ x ∈ InvariantOpens F := by
  refine ⟨fun m => ?_,invariant_opens_map e h⟩
  have b (z : E) : F (e.symm z) = e.symm (G z) := by
    obtain ⟨y,rfl⟩ := e.surjective z
    rw [h,e.symm_apply_apply,e.symm_apply_apply]
  simpa only [e.symm_apply_apply] using invariant_opens_map e.symm b m

end Order
