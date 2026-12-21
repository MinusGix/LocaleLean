/-
Copyright (c) 2026 LocaleLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LocaleLean contributors
-/
import LocaleLean.Integration.BandMarks
import LocaleLean.Integration.MissingSubjoin

/-! # When is every band represented by a complemented region? -/

open scoped ENNReal
open SigmaCompleteLattice
noncomputable section
namespace SigmaValuation.FiniteLaw
variable {X : Type*} [SigmaFrame X]
  {μ ν ρ τ : FiniteLaw X} {A B : SigmaSublocale X}
open LocaleLean.Integration Order
namespace Band
variable {Y : Type*} [SigmaFrame Y] {a b : Clopen (SigmaSublocale X)}
  {g : CompleteLatticeHom (Band Y) (Band X)}

theorem marks_bot (X : Type*) [SigmaFrame X] : ⊥ ∈ marks X := ⟨⊥,BotHomClass.map_bot _⟩
theorem marks_top (X : Type*) [SigmaFrame X] : ⊤ ∈ marks X := ⟨⊤,map_top _⟩

theorem marks_compl {U : Band X} (h : U ∈ marks X) : Uᶜ ∈ marks X := by
  obtain ⟨a,rfl⟩ := h
  exact ⟨_,map_compl' _ a⟩

theorem marks_sup {U V : Band X} (h : U ∈ marks X) (k : V ∈ marks X) : U ⊔ V ∈ marks X := by
  obtain ⟨a,rfl⟩ := h
  obtain ⟨b,rfl⟩ := k
  exact ⟨_,SupHomClass.map_sup _ a b⟩

theorem marks_inf {U V : Band X} (h : U ∈ marks X) (k : V ∈ marks X) : U ⊓ V ∈ marks X := by
  obtain ⟨a,rfl⟩ := h
  obtain ⟨b,rfl⟩ := k
  exact ⟨_,map_inf _ a b⟩

theorem marks_all (s : ∀ A : SigmaSublocale X, IsComplemented A) (U : Band X) :
    U ∈ marks X := by
  refine generate_complete (· ∈ marks X) (fun x => ⟨_,mark_open x⟩)
    (fun _ => marks_compl) ?_ U
  intro S m
  have r (V : S) : ∃ A, ofRegion A = V.valᶜ := by
    obtain ⟨c,e⟩ := marks_compl (m _ V.property)
    exact ⟨c.elt,e⟩
  choose A e using r
  obtain ⟨b,k⟩ := s (⨅ V : S, A V)
  refine ⟨(⟨_,_,k⟩ : Clopen (SigmaSublocale X))ᶜ,?_⟩
  rw [map_compl']
  apply compl_injective
  rw [compl_compl,mark_apply,region_map.map_iInf,compl_sSup]
  simp only [e,iInf_subtype]

theorem missing_marks (f : Random.IsFaithful μ.val)
    (t : PartitionSound (SigmaSublocale X)) (n : A ≠ ⊥) (r : IsRare A) :
    ∃ w : ℕ → Clopen (SigmaSublocale X), Pairwise (fun i j => Disjoint (w i) (w j)) ∧
      IsLUB (Set.range w) ⊤ ∧ (∀ i, A ≤ (w i).compl) ∧
      ∃ S : Set ℕ, (⨆ i ∈ S, mark X (w i)) ∉ marks X := by
  obtain ⟨w,p,l,z,S,k⟩ := missing_of_rare (basis_regions X) (complemented_ccc f) t r n
  refine ⟨w,p,l,z,S,?_⟩
  rintro ⟨v,e⟩
  exact k ⟨_,mark_lub (Band.separates_of_faithful f) e⟩

theorem marks_iff (f : Random.IsFaithful μ.val) (t : PartitionSound (SigmaSublocale X)) :
    (∀ U : Band X, U ∈ marks X) ↔ ∀ A : SigmaSublocale X, IsComplemented A := by
  refine ⟨fun h => ?_,marks_all⟩
  apply (all_complemented_iff (basis_regions X) (complemented_ccc f) t).mpr
  intro w _ S
  obtain ⟨a,e⟩ := h (⨆ i ∈ S, mark X (w i))
  exact ⟨a,mark_lub (Band.separates_of_faithful f) e⟩

end Band
end SigmaValuation.FiniteLaw
end
