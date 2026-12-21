/-
Copyright (c) 2026 LocaleLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LocaleLean contributors
-/
import LocaleLean.Integration.SingularThinning
import LocaleLean.Integration.BandPresentation

/-! # Boundaries of events and the exact tests they cannot contain -/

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
variable {U : Band X}

/-- A control law gives one carrier for the entire band. -/
theorem support_restrict (h : μ.Controls) (U : Band X) :
    U.support = (U.restrictLaw μ).carrier := by
  have l : U ≤ principal μ := le_top.trans (control_iff.mp h).ge
  exact (congrArg support (principal_restrict_eq l)).symm.trans (support_principal _)

theorem boundary_no_gdelta (h : μ.Controls) (base : ClopenGenerated X)
    (basis : SigmaFrame.HasCountableBasis X) (s : A ≤ U.boundary) (g : A.IsGDelta) :
    A = ⊥ := by
  rw [boundary,support_restrict h,support_restrict h] at s
  have r := mem_compl.mp (Uᶜ.belongs μ) _ (U.belongs μ)
  exact r.no_gdelta base basis s g

variable (f : Random.IsFaithful μ.val) (u : UniversalExtension X)
include f u

theorem region_support (U : Band X) : ofRegion U.support = U := by
  obtain ⟨A,e⟩ := (surjective_iff f).mpr u U
  change ofRegion A.val = U at e
  exact le_antisymm ((region_map.mono (support_le.mpr e.ge)).trans e.le) U.le_support

theorem support_region (A : SigmaSublocale X) : (ofRegion A).support = ￢￢A := by
  have k := (universal_iff_double (complemented_ccc f)).mp u A
  refine le_antisymm (support_le.mpr k.ge) ?_
  have l := le_double f (ofRegion A).le_support
  exact l.trans hnot_hnot_le

theorem support_compl (U : Band X) : Uᶜ.support = ￢U.support := by
  refine le_antisymm (support_le.mpr ?_)
    (hnot_le_iff_codisjoint_right.mpr (codisjoint_iff.mpr (joint_support f U)))
  have h := region_map.map_sup U.support (￢U.support)
  rw [sup_hnot_self,region_map.map_top,region_support f u] at h
  exact isCompl_compl.symm.left_le_iff.mpr (codisjoint_iff.mpr ((sup_comm _ _).trans h.symm))

theorem boundary_rare (U : Band X) : IsRare U.boundary := by
  rw [boundary,support_compl f u]
  exact rare_boundary _

theorem boundary_common (U : Band X) (ν : FiniteLaw X) : ν.price U.boundary = 0 :=
  (boolean_iff_rare (complemented_ccc f) ν).mp (u ν) _ (boundary_rare f u U)

omit u in
theorem boundary_null (fit : SigmaSublocale.IsFitted X) (U : Band X) :
    μ.val.outerSub U.boundary = 0 :=
  (Random.null_iff_rare _ fit f _).mpr (boundary_rare f (UniversalExtension.fitted fit) _)

end Band

/-- Under a faithful finite ambient law, exact tests suffice to recognize
singularity. The two tested laws need not be faithful. -/
theorem singular_iff_no_gdelta (f : Random.IsFaithful τ.val) (base : ClopenGenerated X)
    (basis : SigmaFrame.HasCountableBasis X) :
    ν.Singular μ ↔ ∀ A ≤ μ.carrier ⊓ ν.carrier, SigmaSublocale.IsGDelta A → A = ⊥ := by
  refine ⟨fun h _ k g => h.no_gdelta base basis k g,fun h ρ r l => ?_⟩
  have fit := Conditioning.fitted_of_clopens base
  have k : IsRare ρ.carrier := (basis_regions X).rare_iff.mpr fun A s c =>
    h _ (s.trans (le_inf (carrier_mono l) (carrier_mono r)))
      (SigmaSublocale.gdelta_of_complemented fit c)
  have u := (boolean_iff_rare (complemented_ccc f) ρ).mp (UniversalExtension.fitted fit ρ)
    _ k
  rw [carrier_price] at u
  exact eq_zero_of_top u

end SigmaValuation.FiniteLaw
end
