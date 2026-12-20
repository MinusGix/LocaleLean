/-
Copyright (c) 2026 LocaleLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LocaleLean contributors
-/
import LocaleLean.Integration.CaseClosure
import LocaleLean.Integration.MarkingCompactness
import LocaleLean.Integration.FiniteMarkings

/-! # Finite character of countably generated extensions of a coin marking -/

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

theorem closure_finite (w : D ∈ Markings L M) (a : H.Finite) :
    caseClosure (H ∪ D) ∈ Markings L M := by
  obtain ⟨T,r,e,rfl⟩ := w
  obtain ⟨A,v,-,y,-,k⟩ := adjoin_finite ((Random.null_iff_rare μ fit faith _).mpr r) e a
  exact ⟨A,(Random.null_iff_rare μ fit faith _).mp v,y,k.eq⟩

/-- Any copy above the base contained in the algebra generated with a
countable list already fits inside some finite stage. -/
theorem finite_stage (w : D ∈ Markings L M) (z : E ∈ Markings L M) (l : D ⊆ E)
    (a : H.Countable) (m : E ⊆ caseClosure (H ∪ D)) :
    ∃ K ⊆ H, K.Finite ∧ E ⊆ caseClosure (K ∪ D) := by
  rcases H.eq_empty_or_nonempty with t|t
  · exact ⟨_,Set.Subset.rfl,t.symm ▸ Set.finite_empty,m⟩
  obtain ⟨u,rfl⟩ := a.exists_eq_range t
  rw [caseClosure_range] at m
  have v := vanishing_of_no_atoms fit basis no_atoms
  obtain ⟨i,k⟩ := Markings.compact (basis_regions X) countableMeets_bot
    (hitTests_regions basis).sound v w z l _ (fun j => closure_finite w (casePrefix_fin u j))
    (fun _ => Set.subset_union_right.trans (closure_generates _).1)
    (casePrefix_closed u D).directed_le m
  exact ⟨_,Set.image_subset_range _ _,casePrefix_fin u i,k⟩

theorem countable_iff (w : D ∈ Markings L M) (a : H.Countable) :
    caseClosure (H ∪ D) ∈ Markings L M ↔
      ∃ K ⊆ H, K.Finite ∧ H ⊆ caseClosure (K ∪ D) := by
  constructor
  · intro z
    have t := (closure_generates (H ∪ D)).1
    obtain ⟨K,l,f,k⟩ := finite_stage w z (Set.subset_union_right.trans t) a Set.Subset.rfl
    exact ⟨_,l,f,Set.subset_union_left.trans (t.trans k)⟩
  rintro ⟨K,l,f,k⟩
  rw [caseClosure_reduces l k]
  exact closure_finite w f

theorem maximal_iff (w : D ∈ Markings L M) :
    Maximal (· ∈ Markings L M) D ↔ D = Set.univ := by
  constructor
  · intro t
    apply Set.eq_univ_of_forall
    intro c
    have k := (closure_generates ({c} ∪ D)).1
    exact t.2 (closure_finite w (Set.finite_singleton c)) (Set.subset_union_right.trans k)
      (k (.inl (Set.mem_singleton c)))
  rintro rfl
  exact ⟨w,fun _ _ _ => Set.subset_univ _⟩

end Separation
end CantorSpace.NullPieces
end
