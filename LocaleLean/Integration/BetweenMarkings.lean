/-
Copyright (c) 2026 LocaleLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LocaleLean contributors
-/
import LocaleLean.Integration.SeparatedDecisions
import LocaleLean.Integration.DecisionVariation
import LocaleLean.Integration.RareAntichain

/-! # Every strict marking interval contains a continuum-sized antichain -/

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

theorem separate_decision (w : D ∈ Markings L M) (h : c ∉ D) :
    ∃ a : Set ℕ → Clopen M, SeparatedDecisions D c a := by
  obtain ⟨T,r,e,rfl⟩ := w
  obtain ⟨R,k,-,l⟩ := regular_lift e r c
  have n : R ⊓ ￢R ≠ ⊥ := fun z => h ((old_iff e (basis_regions X) r k l).mpr
    ⟨_,IsCompl.of_eq z (sup_hnot_self _)⟩)
  have t : RegularMeet Bool (R ⊓ ￢R) := regularMeet_pair.mpr ⟨_,_,k,hnot_hnot_hnot _,rfl⟩
  obtain ⟨V,m,d⟩ := RegularAvoidance.antichain gen basis t.sequence (rare_boundary R) n
  let f (i) : Clopen L := ⟨_,_,closedSub_isCompl_openSub (V i)⟩
  let g := (coframe le_top e).clopenHom
  have j := variation e (basis_regions X) r k l
  refine ⟨fun i => g (f i),fun i => Set.mem_range_self _,fun i o =>
    m i ((j (f i)).mp o),fun i b y => ?_⟩
  rw [inf_assoc,← map_inf]
  apply (j (f i ⊓ f b)).mpr
  have z := (d y).eq_bot
  rw [inf_inf_inf_comm,inf_idem] at z
  exact z

namespace SeparatedDecisions
variable (v : SeparatedDecisions D c a) (w : D ∈ Markings L M)
local notation "u" => (fun i => c ⊓ a i)
local notation "G" => (fun J => caseClosure (Set.union (u '' J) D))

include v in
theorem below (z : E ∈ Markings L M) (l : D ⊆ E) (h : c ∈ E) (I : Set ι) :
    G I ⊆ E := by
  apply (caseClosure_le (cases_of_marking z)).mpr
  rintro _ (⟨i,-,rfl⟩|k)
  · exact Markings.inf_mem z h (l (v.old i))
  exact l k

include v w in
theorem strict [Infinite ι] (z : E ∈ Markings L M) (l : D ⊆ E) (h : c ∈ E)
    (i : ι) : D ⊂ G {i} ∧ G {i} ⊂ E := by
  refine ⟨⟨original _,fun k => v.fresh i (k (contains (Set.mem_singleton i)))⟩,
    below v z l h _,fun k => ?_⟩
  obtain ⟨j,m⟩ := exists_ne i
  exact m ((read v w j {i}).mp (k (Markings.inf_mem z h (l (v.old j)))))

end SeparatedDecisions

/-- Every strict interval contains an order-embedded powerset of
Boolean subalgebras. Exactly its finite-index members are markings. -/
theorem between (w : D ∈ Markings L M) (z : E ∈ Markings L M) (l : D ⊂ E) :
    ∃ F : Set (Set ℕ) ↪o Set (Clopen M), (∀ I, D ⊆ F I ∧ F I ⊆ E) ∧
      (∀ I, F I ∈ Markings L M ↔ I.Finite) ∧ (∀ i, D ⊂ F {i} ∧ F {i} ⊂ E) := by
  obtain ⟨c,h,k⟩ := Set.exists_of_ssubset l
  obtain ⟨a,v⟩ := separate_decision w k
  exact ⟨v.families w,fun I => ⟨SeparatedDecisions.original _,v.below z l.1 h I⟩,v.valid w,
    v.strict w z l.1 h⟩

end Separation
end CantorSpace.NullPieces
end
