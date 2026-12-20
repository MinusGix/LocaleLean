/-
Copyright (c) 2026 LocaleLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LocaleLean contributors
-/
module

public import LocaleLean.Integration.CrowdedBits

/-! # Decisions that survive later changes of binary tests

A decision about a subset either fixes a finite pattern meeting it
only finitely, or fixes countably many tests contained in it that
cover it. Decisions in a chain agree on previously fixed coordinates.
-/

@[expose] public section

noncomputable section
namespace CrowdedBits
open Cardinal LimitOpens.Independent

def Settled (A : Family) (S : Set ℕ) : Prop :=
  Large A S → ∀ n ∈ S, ∃ i, n ∈ A i ∧ A i ⊆ S

structure Decision where
  task : Index
  tests : Family
  used : Set Index
  small : used.Countable
  valid : ∀ B, Set.EqOn B tests used → Settled B task

theorem decide_set {A : Family} (a : Large A Set.univ) (S : Index) (e : ℕ ↪ Index) :
    ∃ d : Decision, d.task = S ∧ Large d.tests Set.univ ∧
      (∀ i ∉ d.used, d.tests i = A i) ∧ (∀ i ∉ Set.range e, d.tests i = A i) := by
  by_cases k : Large A S
  · refine ⟨⟨S,refineBits A S e,Set.range e,Set.countable_range _,?_⟩,rfl,
      still_large k _,fun _ => unchanged _ _ _,fun _ => unchanged _ _ _⟩
    intro B h _ n u
    refine ⟨e n,?_⟩
    rw [h (Set.mem_range_self _),refined]
    exact ⟨⟨.inr rfl,u⟩,Set.inter_subset_right⟩
  unfold Large at k
  push Not at k
  obtain ⟨F,f,p,b⟩ := k
  refine ⟨⟨S,A,F,f.countable,?_⟩,rfl,a,fun _ _ => rfl,fun _ _ => rfl⟩
  intro B h t
  have l := t _ f p
  rw [cell_eq (fun _ u => h u)] at l
  exact (l b).elim

variable {D E : Set Decision} {i : Index}

def fixed (D : Set Decision) := {i | ∃ d ∈ D, i ∈ d.used}

def Agree (D : Set Decision) : Prop :=
  ∀ d ∈ D, ∀ e ∈ D, ∀ i ∈ d.used, i ∈ e.used → d.tests i = e.tests i

open Classical in
def current (D : Set Decision) : Family := fun i =>
  if h : ∃ d ∈ D, i ∈ d.used then h.choose.tests i else initial i

theorem free (h : i ∉ fixed D) : current D i = initial i := by
  unfold current
  exact dite_eq_right h

theorem recorded (g : Agree D) {d : Decision} (h : d ∈ D) :
    Set.EqOn (current D) d.tests d.used := by
  intro i a
  have k : ∃ e ∈ D, i ∈ e.used := ⟨_,h,a⟩
  unfold current
  rw [dite_eq_left k]
  exact g _ k.choose_spec.1 _ h _ k.choose_spec.2 a

theorem persistent (g : Agree D) (h : Agree E) (l : D ⊆ E) :
    Set.EqOn (current D) (current E) (fixed D) := by
  rintro i ⟨d,k,m⟩
  exact (recorded g k m).trans (recorded h (l k) m).symm

theorem after_insert (g : Agree D) {d : Decision}
    (h : Set.EqOn d.tests (current D) (fixed D))
    (k : ∀ i ∉ d.used, d.tests i = current D i) :
    Agree (insert d D) ∧ current (insert d D) = d.tests := by
  have common (e : Decision) (m : e ∈ insert d D) : Set.EqOn d.tests e.tests e.used := by
    rcases m with rfl|l
    · exact Set.eqOn_refl _ _
    exact fun i u => (h (show i ∈ fixed D from ⟨e,l,u⟩)).trans (recorded g l u)
  have t : Agree (insert d D) := fun e u f v _ a b =>
    (common e u a).symm.trans (common f v b)
  refine ⟨t,funext fun i => ?_⟩
  by_cases a : i ∈ fixed D
  · exact (persistent g t (Set.subset_insert _ _) a).symm.trans (h a).symm
  by_cases b : i ∈ d.used
  · exact recorded t (Set.mem_insert _ _) b
  have m : i ∉ fixed (insert d D) := by
    rintro ⟨e,rfl|v,w⟩
    · exact b w
    exact a ⟨e,v,w⟩
  rw [free m,k i b,free a]

/-- A finite pattern in a union is already fixed, or still at its
initial value, on some member of the chain. -/
theorem finite_stage {c : Set (Set Decision)} (n : c.Nonempty)
    (q : IsChain (· ⊆ ·) c) {F : Set Index} (f : F.Finite) :
    ∃ D ∈ c, ∀ i ∈ F, i ∈ fixed (⋃₀ c) → i ∈ fixed D := by
  induction F, f using Set.Finite.induction_on with
  | empty => exact n.imp fun D m => ⟨m,by simp⟩
  | @insert i F _ _ ih =>
    obtain ⟨D,d,a⟩ := ih
    by_cases z : i ∈ fixed (⋃₀ c)
    · obtain ⟨u,⟨E,e,k⟩,w⟩ := z
      obtain ⟨T,t,l,r⟩ := q.directedOn _ d _ e
      refine ⟨T,t,?_⟩
      rintro j (rfl|m) h
      · exact ⟨u,r k,w⟩
      obtain ⟨v,p,x⟩ := a j m h
      exact ⟨v,l p,x⟩
    exact ⟨D,d,fun j m h => a j (m.resolve_left (fun e => z (e ▸ h))) h⟩

end CrowdedBits
end
