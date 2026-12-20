/-
Copyright (c) 2026 LocaleLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LocaleLean contributors
-/
import LocaleLean.Integration.LowerRays
import LocaleLean.Integration.AtomicIdeals

/-! # A countably based chain has a countable presentation of each region

For a chain of observables, the threshold x below the top gives the
point affirming exactly the opens strictly above x. The closure induced
by joins is the right half-open interval topology on these thresholds.
A single countable join basis suffices to choose countably many points
from an arbitrary set with the same join.
-/

open scoped ENNReal
open SigmaValuation SigmaCompleteLattice
namespace ChainCuts
noncomputable section
open SigmaSublocale (kernel openSub)
variable {X : Type*} [SigmaFrame X] (total : ∀ a b : X, a ≤ b ∨ b ≤ a)

abbrev Cut (X : Type*) [SigmaFrame X] := {x : X // x ≠ ⊤}

def atom (x : Cut X) := kernel (SigmaSublocale.cutPoint total x.val x.property)

theorem isAtom (x : Cut X) : IsAtom (atom total x) := Point.kernel_atom _

theorem hit (x : Cut X) (a : X) : atom total x ≤ openSub a ↔ x.val < a := by
  rw [atom,Point.kernel_le_open_iff]
  exact ⟨fun h => lt_of_le_not_ge ((total a x.val).resolve_left h) h,fun l => l.not_ge⟩

theorem injective : Function.Injective (atom total) := by
  intro x y e
  have step (a b : Cut X) (k : atom total a = atom total b) : a.val ≤ b.val := by
    by_contra bad
    have h := lt_of_le_not_ge ((total a.val b.val).resolve_left bad) bad
    exact lt_irrefl _ ((hit total a a).mp (k.le.trans ((hit total b a).mpr h)))
  exact Subtype.ext (le_antisymm (step x y e) (step y x e.symm))

theorem atom_le (x : Cut X) (A : SigmaSublocale X) :
    atom total x ≤ A ↔ ∀ a, A.rel x.val (x.val ⊔ a) → a ≤ x.val := by
  constructor
  · intro h a r
    have e : (¬ x.val ≤ x.val) = (¬ x.val ⊔ a ≤ x.val) := h _ _ r
    exact le_sup_right.trans (not_not.mp fun n => (e.mpr n) le_rfl)
  intro h
  have step {a b} (r : A.rel a b) (l : a ≤ x.val) : b ≤ x.val := by
    apply h
    simpa only [sup_eq_left.mpr l] using A.sup_congr (A.refl x.val) r
  exact fun _ _ e => propext ⟨mt (step (A.symm e)),mt (step e)⟩

theorem clear_eq (x : Cut X) :
    clearCongr (SigmaIdeal.principal x.val) = atom total x :=
  le_antisymm ((SigmaSublocale.clear_principal_le_iff _ _).mpr
    ((atom_le total x _).mp le_rfl)) ((atom_le total x _).mpr
      ((SigmaSublocale.clear_principal_le_iff _ _).mp le_rfl))

def hull (s : Set (Cut X)) := ⨆ x ∈ s, atom total x

theorem hull_le {s : Set (Cut X)} {A : SigmaSublocale X} :
    hull total s ≤ A ↔ ∀ x ∈ s, atom total x ≤ A := by simp [hull]

theorem closure (x : Cut X) (s : Set (Cut X)) :
    atom total x ≤ hull total s ↔
      ∀ b : X, x.val < b → ∃ y ∈ s, x.val ≤ y.val ∧ y.val < b := by
  rw [atom_le,hull,← sSup_image]
  constructor
  · intro h b l
    by_contra bad
    apply l.not_ge
    apply h
    rintro _ ⟨y,m,rfl⟩
    change (¬ x.val ≤ y.val) = (¬ x.val ⊔ b ≤ y.val)
    apply propext
    simp only [sup_le_iff]
    exact ⟨fun k p => k p.1,fun k z => k ⟨z,(total b y.val).resolve_right
      fun n => bad ⟨y,m,z,lt_of_le_not_ge n fun e => k ⟨z,e⟩⟩⟩⟩
  intro h b e
  by_contra bad
  obtain ⟨y,m,l,r⟩ := h b (lt_of_le_not_ge ((total b x.val).resolve_left bad) bad)
  have k : (¬ x.val ≤ y.val) = (¬ x.val ⊔ b ≤ y.val) :=
    e _ (Set.mem_image_of_mem _ m)
  exact (k.mpr (fun n => r.not_ge (le_sup_right.trans n))) l

theorem spatial (pr : SigmaFrame.HasPrincipalIdeals X) {A B : SigmaSublocale X}
    (h : ∀ x, atom total x ≤ A → atom total x ≤ B) : A ≤ B := by
  apply SigmaSublocale.le_of_clear_le pr
  intro u
  by_cases e : u = ⊤
  · subst u
    exact fun _ => (SigmaSublocale.clear_principal_le_iff _ _).mpr fun _ _ => le_top
  rw [clear_eq total (⟨u,e⟩ : Cut X)]
  exact h _

variable (basis : SigmaFrame.HasCountableBasis X)
include total basis

theorem cofinal (S : Set (Cut X)) :
    ∃ T ⊆ S, T.Countable ∧ ∀ x ∈ S, ∃ y ∈ T, x.val ≤ y.val := by
  by_cases h : ∃ x, IsGreatest S x
  · obtain ⟨x,m,l⟩ := h
    exact ⟨{x},Set.singleton_subset_iff.mpr m,Set.countable_singleton _,
      fun _ b => ⟨x,rfl,l b⟩⟩
  obtain ⟨R,l,c,u⟩ := basis.principalIdeals.countable_upperBounds (Subtype.val '' S)
  refine ⟨Subtype.val ⁻¹' R,?_,c.preimage Subtype.val_injective,?_⟩
  · intro x m
    obtain ⟨y,k,e⟩ := l m
    exact (Subtype.ext e : y = x) ▸ k
  intro x m
  by_contra bad
  have b : x.val ∈ upperBounds R := by
    intro a t
    obtain ⟨y,_,rfl⟩ := l t
    exact (total y.val x.val).resolve_right fun r => bad ⟨y,t,r⟩
  exact h ⟨x,m,fun _ k => u b (Set.mem_image_of_mem _ k)⟩

theorem reduce (S : Set (Cut X)) :
    ∃ T ⊆ S, T.Countable ∧ hull total T = hull total S := by
  obtain ⟨b,h⟩ := basis
  choose R l c k using fun n =>
    cofinal total (show SigmaFrame.HasCountableBasis X from ⟨b,h⟩) {x ∈ S | x.val < b n}
  let T := ⋃ n, R n
  have sub : T ⊆ S := Set.iUnion_subset fun n _ m => (l n m).1
  have mem {U : Set (Cut X)} {x} (m : x ∈ U) : atom total x ≤ hull total U :=
    (hull_le total).mp le_rfl _ m
  refine ⟨T,sub,Set.countable_iUnion c,le_antisymm
    ((hull_le total).mpr fun _ m => mem (sub m)) ((hull_le total).mpr ?_)⟩
  intro x m
  apply (closure total x T).mpr
  intro a lt
  obtain ⟨n,lo,hi⟩ : ∃ n, x.val < b n ∧ b n ≤ a := by
    by_contra bad
    refine lt.not_ge (h _ _ fun n r => ?_)
    by_contra t
    exact bad ⟨n,lt_of_le_not_ge ((total (b n) x.val).resolve_left t) t,r⟩
  obtain ⟨y,t,j⟩ := k n x ⟨m,lo⟩
  exact ⟨y,Set.mem_iUnion.mpr ⟨n,t⟩,j,lt_of_lt_of_le (l n t).2 hi⟩

def presentation (total : ∀ a b : X, a ≤ b ∨ b ≤ a) (basis : SigmaFrame.HasCountableBasis X) :
    AtomicPresentation (Cut X) (SigmaSublocale X) where
  pt := atom total
  inj := injective total
  atom := isAtom total
  generates A := by
    let S := {x | atom total x ≤ A}
    obtain ⟨T,_,c,e⟩ := reduce total basis S
    exact ⟨T,c,e.trans (le_antisymm ((hull_le total).mpr fun _ m => m)
      (spatial total basis.principalIdeals fun x h => (hull_le total).mp
        (le_refl (hull total S)) x h))⟩

theorem countable_selection (A : SigmaSublocale X) : Order.HasCountableSubcover A := by
  refine (presentation total basis).tight_iff.mp ?_ A
  intro s x l
  obtain ⟨t,k,c,e⟩ := reduce total basis s
  exact ⟨t,k,c,l.trans e.ge⟩

theorem greatest_null (ρ : SigmaValuation (SigmaSublocale X)) :
    ρ (sSup ρ.zeros) = 0 :=
  AtomicPresentation.all_ideals_iff.mpr (countable_selection total basis)
    _ ρ.zeros_lower ρ.zeros_closed

end
end ChainCuts
