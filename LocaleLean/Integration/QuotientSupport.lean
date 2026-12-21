/-
Copyright (c) 2026 LocaleLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LocaleLean contributors
-/
import LocaleLean.Integration.QuotientLaws
import LocaleLean.Integration.IntervalProjection

/-! # Support and carriers for surjective inverse images

The least old region mapping to the whole is the support of a
coframe map. The left adjoint transports carriers. Surjectivity
makes it an order embedding preserving arbitrary joins.
-/

open Order
noncomputable section
namespace Order.IsCoframeMap
variable {L M : Type*} [CompleteLattice L] [CompleteLattice M]
  {F : L → M} (h : IsCoframeMap F) (o : Function.Surjective F)

def leastLift (F : L → M) (y : M) := sInf {x | y ≤ F x}
def support (F : L → M) := leastLift F ⊤

include h

theorem gc_lift : GaloisConnection (leastLift F) F := by
  intro y x
  refine ⟨fun l => le_trans ?_ (h.mono l),fun l => sInf_le l⟩
  rw [leastLift,h.map_sInf]
  apply le_sInf
  rintro _ ⟨t,l,rfl⟩
  exact l

theorem support_le {x : L} : support F ≤ x ↔ F x = ⊤ :=
  (h.gc_lift _ _).trans top_le_iff

theorem support_full : F (support F) = ⊤ := h.support_le.mp le_rfl

theorem support_rare {x : L} (z : F x = ⊥) : RareAt (support F) x := by
  intro y l
  have t := h.support_le.mp l
  rwa [h.map_sup,z,bot_sup_eq,← h.support_le] at t

theorem kills_rare {x : L} (z : F x = ⊥) : IsRare (support F ⊓ x) := by
  intro y k
  have l : support F ≤ y :=
    h.support_rare z _ (le_top.trans (k.trans (sup_le_sup inf_le_right le_rfl)))
  exact k.trans (sup_le (inf_le_left.trans l) le_rfl)

include o

theorem map_lift (y : M) : F (leastLift F y) = y := by
  obtain ⟨x,rfl⟩ := o y
  exact le_antisymm (h.mono (h.gc_lift.l_u_le _)) (h.gc_lift.le_u_l _)

theorem lift_eq_support_iff (y : M) : leastLift F y = support F ↔ y = ⊤ :=
  ⟨fun e => (h.map_lift o y).symm.trans ((congrArg F e).trans h.support_full),
    fun e => by rw [e]; rfl⟩

end Order.IsCoframeMap

open scoped ENNReal
open Order OrderDual SigmaCompleteLattice
namespace SigmaValuation.FiniteLaw
open SigmaSublocale (openSub closedSub Constructible)
variable {X Y : Type*} [SigmaFrame X] [SigmaFrame Y]
  {F : SigmaSublocale X → SigmaSublocale Y} (m : IsCoframeMap F)
  (o : Function.Surjective F) {μ : FiniteLaw X}
local notation "L" => SigmaSublocale X
local notation "K" => SigmaSublocale Y

open Order.IsCoframeMap
variable {ν : FiniteLaw Y}

theorem carrier_lift (ν : FiniteLaw Y) :
    (ν.transport m).carrier = leastLift F ν.carrier :=
  ν.carrier_image m m.gc_lift

theorem carrier_support (ν : FiniteLaw Y) :
    (ν.transport m).carrier ≤ support F :=
  (ν.carrier_transport m _).mpr (le_top.trans m.support_full.ge)

include o

theorem faithful_support :
    Random.IsFaithful ν.val ↔ (ν.transport m).carrier = support F := by
  rw [carrier_lift,m.lift_eq_support_iff o,carrier_top]

include m in
theorem supports_iff :
    (∃ ν : FiniteLaw Y, Random.IsFaithful ν.val) ↔
      ∃ μ : FiniteLaw X, μ.carrier = support F ∧ VanishesOn F μ := by
  refine ⟨fun ⟨ν,k⟩ => ⟨_,(faithful_support m o).mp k,vanishes_transport m ν⟩,?_⟩
  rintro ⟨μ,d,z⟩
  obtain ⟨ν,rfl,_⟩ := (descends_iff m o).mp z
  exact ⟨ν,(faithful_support m o).mpr d⟩

theorem BooleanContinuity.of_transport (k : (ν.transport m).BooleanContinuity) :
    ν.BooleanContinuity := by
  apply (boolean_iff_tests _).mpr
  intro a n _
  let b := leastLift F ∘ a
  have q : Monotone b := m.gc_lift.monotone_l.comp n
  have e : leastLift F (σSup a) = σSup b := m.gc_lift.l_iSup
  have l := k.continuous q
  rw [← e,transport_price,m.map_lift o] at l
  simpa only [b,Function.comp_apply,transport_price,m.map_lift o] using l

include m in
theorem UniversalExtension.quotient (u : UniversalExtension X) : UniversalExtension Y :=
  fun _ => BooleanContinuity.of_transport m o (u _)

end SigmaValuation.FiniteLaw
end
