/-
Copyright (c) 2026 LocaleLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LocaleLean contributors
-/
import LocaleLean.Integration.SeparatedDecisions

/-! # A marking inside a Boolean family of separated changes uses finitely many -/

open scoped ENNReal
open Order SigmaValuation SigmaSublocale LocaleLean.Integration
noncomputable section
namespace CantorSpace.NullPieces
open NoAlarm
local notation "X" => RandomOpens
local notation "L" => SigmaSublocale RandomOpens
local notation "μ" => randomValuation
local notation "p" => randomValuation.outerSub
namespace Separation
variable {R S T U V : SigmaSublocale RandomOpens}
open IntervalWitness UpperRecovery
local notation "P" => randomValuation.nullAbove
local notation "Q" => randomValuation.exactAbove
local notation "faith" => randomValuation_faithful
local notation "fit" => random_fitted
local notation "gen" => random_clopen_cover
local notation "basis" => random_basis
open Quotients
variable {M : Type*} [Coframe M] {D E H : Set (Clopen M)}
variable {ι : Type*} {c : Clopen M} {a : ι → Clopen M} {I J : Set ι} {x : Clopen M}
namespace SeparatedDecisions
variable (v : SeparatedDecisions D c a) (w : D ∈ Markings L M)
local notation "u" => (fun i => c ⊓ a i)
local notation "G" => (fun J => caseClosure (Set.union (u '' J) D))

include v w

private theorem on_cut (l : x ∈ G J) (i : ι) : x ⊓ a i ∈ G {i} := by
  have z := (valid v w _).mpr (Set.finite_singleton i)
  refine restrict_closure (cases_of_marking z) _ ?_ l
  rintro _ (⟨j,-,rfl⟩|h)
  · by_cases t : j = i
    · subst j
      rw [inf_assoc,inf_idem]
      exact contains (Set.mem_singleton _)
    exact original _ (v.overlap _ _ t)
  exact original _ (Markings.inf_mem w h (v.old _))

private theorem remove {i : ι} (l : x ∈ G (insert i J)) (t : J.Finite) :
    x ⊓ (a i)ᶜ ∈ G J := by
  have z := (valid v w _).mpr t
  have m := compl_of_marking w (v.old i)
  refine restrict_closure (cases_of_marking z) _ ?_ l
  rintro _ (⟨j,h,rfl⟩|h)
  · rcases h with rfl|h
    · rw [inf_assoc,inf_compl_eq_bot,inf_bot_eq]
      exact Markings.bot_mem z
    exact Markings.inf_mem z (contains h) (original _ m)
  exact original _ (Markings.inf_mem w h m)

private theorem all_cuts (l : x ∈ G J) (t : J.Finite) (k : I.Finite)
    (h : ∀ i, x ⊓ a i ∈ G I) : x ∈ G I := by
  induction J,t using Set.Finite.induction_on generalizing x with
  | empty =>
    apply original
    apply l _ (cases_of_marking w)
    exact Set.union_subset (by simp) Set.Subset.rfl
  | @insert i A _ f ih =>
    have z := (valid v w _).mpr k
    have r := compl_of_marking w (v.old i)
    have m : x ⊓ (a i)ᶜ ∈ G I := ih (remove v w l f) (fun j => by
      rw [inf_right_comm]
      exact Markings.inf_mem z (h _) (original _ r))
    have o := Markings.sup_mem z (h i) m
    rwa [← inf_sup_left,sup_compl_eq_top,inf_top_eq] at o

/-- A valid marking between the base and an arbitrary union of these
finite extensions is bounded by one of the finite extensions. -/
theorem finite_support (z : E ∈ Markings L M) (l : D ⊆ E) (m : E ⊆ G J) :
    ∃ K ⊆ J, K.Finite ∧ E ⊆ G K := by
  let K := {i | ∃ y ∈ E, y ⊓ a i ∉ D}
  have t : K.Finite := uniform v w z l m
  refine ⟨K,?_,t,fun y r => ?_⟩
  · rintro i ⟨x,h,n⟩
    exact Classical.byContradiction fun d => n (outside v w (m h) i d)
  obtain ⟨A,-,o,h⟩ := finite_expression (m r)
  refine all_cuts v w h o t (fun i => ?_)
  by_cases k : i ∈ K
  · exact enlarge (Set.singleton_subset_iff.mpr k) (on_cut v w (m r) i)
  exact original _ (Classical.byContradiction fun d => k ⟨_,r,d⟩)

end SeparatedDecisions
end Separation
end CantorSpace.NullPieces
end
