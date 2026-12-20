/-
Copyright (c) 2026 LocaleLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LocaleLean contributors
-/
import LocaleLean.Integration.RegularQuotients
import LocaleLean.Integration.IntervalSlices
import LocaleLean.Integration.IntervalSupport

/-! # Which finite laws live on an interval?

The laws are precisely those carried on the upper endpoint
and giving zero Boolean price to the lower one. A faithful
law exists precisely when the co-Heyting difference of the
endpoints is a carrier, even outside fitted logics.
-/

open Order Order.IsCoframeMap
namespace Order.IntervalComparison
variable {L M : Type*} [Coframe L] [CompleteLattice M] {A B : L} {F : L → M}
  (k : IntervalComparison A B F) (m : IsCoframeMap F)

theorem rareAt_sdiff (A B : L) : RareAt (B \ A) A := by
  intro x h
  exact sdiff_le_iff.mpr ((sdiff_le_iff.mp (le_refl (B \ A))).trans
    (sup_le le_sup_left h))

include k m

theorem support_eq : IsCoframeMap.support F = B \ A := by
  suffices t : ∀ x, IsCoframeMap.support F ≤ x ↔ B \ A ≤ x from
    le_antisymm ((t _).mpr le_rfl) ((t _).mp le_rfl)
  intro x
  rw [m.support_le,← top_le_iff,← m.map_top,k,top_inf_eq,sdiff_le_iff]

theorem kill_iff (x : L) : F x = ⊥ ↔ x ⊓ B ≤ A := by
  rw [← le_bot_iff,← m.map_bot,k,sup_bot_eq]

end Order.IntervalComparison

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

open Order IsCoframeMap
variable {A B : SigmaSublocale X} (l : A ≤ B) (k : IntervalComparison A B F)

include m k in
theorem vanishes_interval :
    VanishesOn F μ ↔ μ.carrier ≤ B ∧ μ.price A = 0 := by
  constructor
  · intro z
    have t : F B = ⊤ := m.support_le.mp (by rw [k.support_eq m]; exact sdiff_le)
    exact ⟨full_iff.mp ((z.agree m (t.trans m.map_top.symm)).trans μ.price_top),
      z A ((k.kill_iff m _).mpr inf_le_left)⟩
  rintro ⟨a,b⟩ x e
  rw [← price_on a x,inf_comm]
  exact bot_unique ((μ.price_mono ((k.kill_iff m _).mp e)).trans b.le)

include m k o in
theorem interval_law_iff :
    (∃! ν : FiniteLaw Y, ν.transport m = μ) ↔ μ.carrier ≤ B ∧ μ.price A = 0 :=
  (descends_iff m o).symm.trans (vanishes_interval m k)

def intervalLaws :
    FiniteLaw Y ≃o {μ : FiniteLaw X // μ.carrier ≤ B ∧ μ.price A = 0} :=
  OrderIso.ofSurjective (OrderEmbedding.ofMapLEIff
    (fun ν => ⟨ν.transport m,(vanishes_interval m k).mp (vanishes_transport m ν)⟩)
    fun _ _ => transport_le_iff m o) (by
      intro a
      obtain ⟨ν,e,_⟩ := (interval_law_iff m o k).mpr a.property
      exact ⟨ν,Subtype.ext e⟩)

include m k o in
theorem faithful_interval_iff_carrier :
    (∃ ν : FiniteLaw Y, Random.IsFaithful ν.val) ↔
      ∃ μ : FiniteLaw X, μ.carrier = B \ A := by
  rw [supports_iff m o,k.support_eq m]
  refine ⟨fun ⟨μ,c,_⟩ => ⟨μ,c⟩,?_⟩
  rintro ⟨μ,c⟩
  have r : RareAt μ.carrier A := by rw [c]; exact IntervalComparison.rareAt_sdiff _ _
  have t := (outside_carrier r).trans c
  exact ⟨μ.outside A,t,(vanishes_interval m k).mpr
    ⟨t.le.trans sdiff_le,μ.price_outside _⟩⟩

variable (e : Set.Icc A B ≃o SigmaSublocale Y)

include e in
theorem faithful_presentation_iff :
    (∃ ν : FiniteLaw Y, Random.IsFaithful ν.val) ↔
      ∃ μ : FiniteLaw X, μ.carrier = B \ A := by
  have r := ((IntervalWitness.of_iso e).tests (basis_regions X)).le
  exact faithful_interval_iff_carrier (IntervalWitness.coframe r e)
    (IntervalWitness.onto r e) (IntervalWitness.comparison r e)

include e in
theorem faithful_presentation_iff_regular {η : FiniteLaw X} (u : UniversalExtension X)
    (f : Random.IsFaithful η.val) :
    (∃ ν : FiniteLaw Y, Random.IsFaithful ν.val) ↔ B ≤ A ⊔ ￢￢B := by
  have r := ((IntervalWitness.of_iso e).tests (basis_regions X)).le
  rw [faithful_iff_regular (IntervalWitness.coframe r e) (IntervalWitness.onto r e) u f,
    (IntervalWitness.comparison r e).support_eq (IntervalWitness.coframe r e),
    sdiff_regular_iff]

end SigmaValuation.FiniteLaw
end
