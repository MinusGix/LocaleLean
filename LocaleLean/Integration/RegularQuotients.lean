/-
Copyright (c) 2026 LocaleLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LocaleLean contributors
-/
import LocaleLean.Integration.QuotientSupport
import LocaleLean.Integration.RegularBands

/-! # Laws and faithful presentations of a coframe quotient

When complemented regions satisfy the countable chain condition,
an extendible law descends exactly when its carrier lies in the
support of the map. If all laws extend and one is faithful, the
target admits a faithful finite law exactly for regular support.
-/

open scoped ENNReal
open Order OrderDual SigmaCompleteLattice
noncomputable section
namespace SigmaValuation.FiniteLaw
open SigmaSublocale (openSub closedSub Constructible)
variable {X Y : Type*} [SigmaFrame X] [SigmaFrame Y]
  {F : SigmaSublocale X → SigmaSublocale Y} (m : IsCoframeMap F)
  (o : Function.Surjective F) {μ : FiniteLaw X}
local notation "L" => SigmaSublocale X
local notation "K" => SigmaSublocale Y

open Order.IsCoframeMap
variable {η : FiniteLaw X} (cc : ComplementedCCC (SigmaSublocale X)) (u : UniversalExtension X)
    (f : Random.IsFaithful η.val)

theorem price_on {A : L} (h : μ.carrier ≤ A) (C : L) :
    μ.price (A ⊓ C) = μ.price C := by
  rw [price,price,part_inter_carrier _ h]

section General
variable {M : Type*} [CompleteLattice M]
  {G : SigmaSublocale X → M} (g : IsCoframeMap G)

include cc g in
theorem VanishesOn.of_support (b : μ.BooleanContinuity) (l : μ.carrier ≤ support G) :
    VanishesOn G μ := by
  intro A e
  rw [← price_on l A]
  exact (boolean_iff_rare cc μ).mp b _ (g.kills_rare e)

end General

include cc m o in
theorem descends_iff_carrier (b : μ.BooleanContinuity) :
    (∃! ν : FiniteLaw Y, ν.transport m = μ) ↔ μ.carrier ≤ support F := by
  refine ⟨fun ⟨ν,e,_⟩ => e ▸ carrier_support m ν,fun l => ?_⟩
  exact (descends_iff m o).mp (.of_support cc m b l)

def supportedLaws : FiniteLaw Y ≃o {μ : FiniteLaw X // μ.carrier ≤ support F} :=
  OrderIso.ofSurjective (OrderEmbedding.ofMapLEIff
    (fun ν => ⟨ν.transport m,carrier_support m ν⟩) fun _ _ => transport_le_iff m o) (by
      intro a
      obtain ⟨ν,e,_⟩ := (descends_iff_carrier m o cc (u _)).mpr a.property
      exact ⟨ν,Subtype.ext e⟩)

include m o f in
theorem supported_faithful (b : η.BooleanContinuity)
    (r : ￢￢(support F) = support F) :
    ∃ ν : FiniteLaw Y, Random.IsFaithful ν.val ∧ ν.transport m = η.part (support F) := by
  have k := complemented_ccc f
  obtain ⟨ν,e,_⟩ := (descends_iff_carrier m o k (b.down (part_le η (support F)))).mpr
    (η.part_carrier _)
  exact ⟨ν,(faithful_support m o).mpr
    (by rw [e,b.carrier_faithful k f,r]),e⟩

include m o u cc in
theorem regular_of_faithful {ν : FiniteLaw Y} (k : Random.IsFaithful ν.val) :
    ￢￢(support F) = support F := by
  rw [← (faithful_support m o).mp k]
  exact (u _).regular_carrier cc

include m o u f in
theorem faithful_iff_regular :
    (∃ ν : FiniteLaw Y, Random.IsFaithful ν.val) ↔ ￢￢(support F) = support F := by
  refine ⟨fun ⟨_,k⟩ => regular_of_faithful m o (complemented_ccc f) u k,fun r => ?_⟩
  obtain ⟨ν,k,_⟩ := supported_faithful m o f (u _) r
  exact ⟨ν,k⟩

include m o f in
theorem faithful_of_support_top (b : η.BooleanContinuity) (t : support F = ⊤) :
    ∃! ν : FiniteLaw Y, ν.transport m = η ∧ Random.IsFaithful ν.val := by
  obtain ⟨ν,g,r⟩ := (descends_iff_carrier m o (complemented_ccc f) b).mpr
    (show η.carrier ≤ support F by rw [t]; exact le_top)
  exact ⟨ν,⟨g,(faithful_support m o).mpr (by rw [g,t,carrier_top]; exact f)⟩,fun _ k => r _ k.1⟩

end SigmaValuation.FiniteLaw
end
