/-
Copyright (c) 2026 LocaleLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LocaleLean contributors
-/
import LocaleLean.Integration.BandRepresentation
import LocaleLean.Integration.ExtendibleBand

/-! # The bands below a single extendible law

Under countable selection of complemented regions, these bands are
exactly the regular regions inside the carrier of that law. The
isomorphism cuts the law down to a band and takes its carrier.
-/

open scoped ENNReal
open SigmaCompleteLattice
noncomputable section
namespace SigmaValuation.FiniteLaw
variable {X : Type*} [SigmaFrame X]
  {μ ν ρ τ : FiniteLaw X} {A B : SigmaSublocale X}
open Order

theorem carrier_part_complemented (μ : FiniteLaw X) (c : IsComplemented A) :
    (μ.part A).carrier = μ.carrier ⊓ A := by
  obtain ⟨B,k⟩ := c
  have e := μ.part_modular A B
  rw [k.inf_eq_bot,k.sup_eq_top,part_bot,part_top,zero_add] at e
  have t := (carrier_add (μ.part A) (μ.part B)).symm.trans (congrArg carrier e)
  refine le_antisymm (le_inf (carrier_mono (part_le _ _)) (part_carrier _ _)) ?_
  rw [← t,inf_sup_right]
  exact sup_le inf_le_left ((k.symm.disjoint.mono_left (part_carrier _ _)).le_bot.trans bot_le)

theorem lower_carrier (μ : FiniteLaw X) (A : SigmaSublocale X) :
    ￢￢(μ.carrier ⊓ A) ≤ (μ.part A).carrier := by
  rw [(basis_regions X).double]
  apply sSup_le
  rintro C ⟨k,l⟩
  have h := carrier_mono (μ.part_mono (l.trans inf_le_right))
  rw [carrier_part_complemented _ k,inf_eq_right.mpr (l.trans inf_le_left)] at h
  exact h

namespace Band
variable {U V : Band X}

theorem principal_restrict (U : Band X) (μ : FiniteLaw X) :
    principal (U.restrictLaw μ) = U ⊓ principal μ := by
  have l := principal_le.mpr (belongs U μ)
  have k := principal_le.mpr (belongs Uᶜ μ)
  refine le_antisymm (le_inf l (principal_mono (restrict_le _ _))) ?_
  have e := (principal_add _ _).symm.trans (congrArg principal (U.split μ))
  rw [← e,inf_sup_left,inf_eq_right.mpr l]
  exact sup_le le_rfl ((disjoint_compl_right.mono_right k).le_bot.trans bot_le)

theorem principal_part (A : SigmaSublocale X) (μ : FiniteLaw X) :
    principal (μ.part A) = ofRegion A ⊓ principal μ := by
  rw [← restrict_region,principal_restrict]

theorem carrier_in_band (l : U ≤ principal μ) :
    (U.restrictLaw μ).carrier ≤ A ↔ U ≤ ofRegion A := by
  rw [← mem_region,← principal_le,principal_restrict,inf_eq_left.mpr l]

end Band

variable (cc : ComplementedCCC (SigmaSublocale X))
include cc

theorem BooleanContinuity.carrier_part (h : μ.BooleanContinuity) (A : SigmaSublocale X) :
    (μ.part A).carrier = ￢￢(μ.carrier ⊓ A) := by
  refine le_antisymm ?_ (lower_carrier _ _)
  have k := (h.down (μ.part_le A)).regular_carrier cc
  exact k.ge.trans (hnot_le_hnot (hnot_le_hnot
    (le_inf (carrier_mono (part_le _ _)) (part_carrier _ _))))

theorem BooleanContinuity.carrier_faithful (h : μ.BooleanContinuity)
    (f : Random.IsFaithful μ.val) (A : SigmaSublocale X) :
    (μ.part A).carrier = ￢￢A := by
  rw [h.carrier_part cc,(carrier_top μ).mpr f,top_inf_eq]

namespace Band

theorem of_carrier (h : μ.BooleanContinuity) (l : ν ≤ μ) :
    ofRegion ν.carrier ⊓ principal μ = principal ν := by
  refine le_antisymm (fun ρ m => ?_) (le_inf (principal_le.mpr (mem_region.mpr le_rfl))
    (principal_mono l))
  obtain ⟨k,t⟩ := mem_inf.mp m
  exact mem_principal.mpr (ac_of_extension cc ((mem_principal.mp t).boolean h) k)

theorem restrict_carrier (h : μ.BooleanContinuity) {U : Band X} (l : U ≤ principal μ) :
    ofRegion (U.restrictLaw μ).carrier ⊓ principal μ = U := by
  rw [of_carrier cc h (restrict_le _ _),principal_restrict,inf_eq_left.mpr l]

omit cc in
abbrev RegularBelow (A : SigmaSublocale X) :=
  {B : SigmaSublocale X // B ≤ A ∧ ￢￢B = B}

def regularIso (h : μ.BooleanContinuity) :
    Set.Iic (principal μ) ≃o RegularBelow μ.carrier where
  toFun U := ⟨(U.val.restrictLaw μ).carrier,carrier_mono (restrict_le _ _),
    (h.down (restrict_le _ _)).regular_carrier cc⟩
  invFun A := ⟨ofRegion A.val ⊓ principal μ,Set.mem_Iic.mpr inf_le_right⟩
  left_inv U := Subtype.ext (restrict_carrier cc h U.property)
  right_inv A := Subtype.ext (by
    change ((ofRegion A.val ⊓ principal μ).restrictLaw μ).carrier = A.val
    rw [restrict_inf,restrict_eq.mpr (principal_le.mp le_rfl),restrict_region,
      h.carrier_part cc,inf_eq_right.mpr A.property.1,A.property.2])
  map_rel_iff' := by
    intro U V
    change (U.val.restrictLaw μ).carrier ≤ (V.val.restrictLaw μ).carrier ↔ U.val ≤ V.val
    rw [carrier_in_band U.property]
    exact ⟨fun k => (le_inf k U.property).trans (restrict_carrier cc h V.property).le,
      fun k => k.trans ((restrict_carrier cc h V.property).ge.trans inf_le_left)⟩

end Band
end SigmaValuation.FiniteLaw
end
