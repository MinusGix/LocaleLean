/-
Copyright (c) 2026 LocaleLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LocaleLean contributors
-/
import LocaleLean.Integration.UniversalCarriers
import LocaleLean.Integration.RationalPerturbation

/-! # Direct image of carriers and the intrinsic form of faithfulness

The carrier of a finite law transports by the left adjoint of any
coframe map. A faithful law corresponds to a continuous valuation
on congruences that is strictly positive away from bottom. Both
hypotheses of the general probability test are presentation invariant.
-/

open scoped ENNReal
open SigmaCompleteLattice OrderDual
noncomputable section
namespace SigmaValuation.FiniteLaw
open SigmaSublocale (openSub closedSub)
variable {X Y : Type*} [SigmaFrame X] [SigmaFrame Y]
  (e : SigmaSublocale X ≃o SigmaSublocale Y)
  {F : SigmaSublocale X → SigmaSublocale Y} (h : Order.IsCoframeMap F)

theorem carrier_transport (μ : FiniteLaw Y) (A : SigmaSublocale X) :
    (μ.transport h).carrier ≤ A ↔ μ.carrier ≤ F A := by
  rw [← full_iff,← full_iff,transport_top,transport_price]

theorem carrier_image (μ : FiniteLaw Y) {G : SigmaSublocale Y → SigmaSublocale X}
    (adj : GaloisConnection G F) : (μ.transport h).carrier = G μ.carrier := by
  apply le_antisymm
  · exact (μ.carrier_transport h _).mpr (adj.le_u_l _)
  exact (adj _ _).mpr ((μ.carrier_transport h _).mp le_rfl)

theorem iso_carrier (μ : FiniteLaw Y) :
    (transportIso e μ).carrier = e.symm μ.carrier :=
  μ.carrier_image (Order.IsCoframeMap.of_iso e) (fun _ _ => e.symm_apply_le)

theorem iso_faithful (μ : FiniteLaw Y) :
    Random.IsFaithful (transportIso e μ).val ↔ Random.IsFaithful μ.val := by
  rw [← carrier_top,← carrier_top,iso_carrier,← e.symm.map_top,e.symm.injective.eq_iff]

theorem faithful_iff_positive (μ : FiniteLaw X) :
    Random.IsFaithful μ.val ↔ ∀ a, μ.congruenceLaw a = 0 → a = ⊥ := by
  rw [← carrier_top]
  constructor
  · intro k a z
    have b := μ.price_of_congruence (ofDual a)
    rw [toDual_ofDual,z,tsub_zero] at b
    exact congrArg toDual (top_unique (k.ge.trans (full_iff.mp b)))
  intro k
  have t := k (toDual μ.carrier) (by rw [congruence_apply,ofDual_toDual,carrier_price,tsub_self])
  exact congrArg ofDual t

theorem price_difference (μ : FiniteLaw X) {x y : X} (l : x ≤ y) :
    μ.price (openSub y ⊓ closedSub x) + μ x = μ y := by
  have m := μ.price_modular (openSub y) (closedSub x)
  rw [show openSub y ⊔ closedSub x = ⊤ from top_unique
    ((openSub_isCompl_closedSub x).sup_eq_top.ge.trans
      (sup_le_sup_right (SigmaSublocale.openSub_mono l) _)),price_top,price_open,price_closed] at m
  apply (ENNReal.add_left_inj (μ.ne_top ⊤)).mp
  rw [add_right_comm,add_comm (μ.price _),← m,add_assoc,tsub_add_cancel_of_le (μ.mono le_top)]

theorem le_iff_prices {μ ν : FiniteLaw X} :
    μ ≤ ν ↔ ∀ A, μ.price A ≤ ν.price A := by
  constructor
  · intro l A
    obtain ⟨ρ,rfl⟩ := le_iff_exists.mp l
    rw [price_add]
    exact le_self_add
  intro p x y l
  rw [← μ.price_difference l,← ν.price_difference l,add_right_comm _ (μ x)]
  exact add_le_add_left (add_le_add_left (p _) _) _

end SigmaValuation.FiniteLaw

namespace RationalRays
open SigmaValuation

theorem no_fitted_presentation {Y : Type*} [SigmaFrame Y] (fit : SigmaSublocale.IsFitted Y) :
    ¬ Nonempty (Region ≃o SigmaSublocale Y) := by
  rintro ⟨e⟩
  exact cut_fails (UniversalExtension.of_fitted_presentation e fit _)

end RationalRays
end
