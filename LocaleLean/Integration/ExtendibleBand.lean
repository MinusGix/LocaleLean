/-
Copyright (c) 2026 LocaleLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LocaleLean contributors
-/
import LocaleLean.Integration.CountableExtension

/-! # A single generator for the extendible laws

Under the countable chain condition on complemented regions there
is a finite extendible law with largest carrier. The extendible
finite laws are exactly the absolutely continuous laws for it.
The generator can be chosen without assuming any faithful law.
-/

open scoped ENNReal
open SigmaCompleteLattice
noncomputable section
namespace SigmaValuation.FiniteLaw
variable {X : Type*} [SigmaFrame X]
  {μ ν ρ τ : FiniteLaw X} {A B : SigmaSublocale X}
open Order

theorem AC.boolean (h : ν.AC μ) (b : μ.BooleanContinuity) : ν.BooleanContinuity :=
  ν.boolean_iff_overlap.mpr fun _ _ m a e => h _ ((μ.boolean_iff_overlap.mp b) _ _ m a e)

theorem boolean_zero : (0 : FiniteLaw X).BooleanContinuity :=
  boolean_of_rare _ fun _ _ => price_zero _

theorem boolean_combine (f : ℕ → FiniteLaw X) :
    (combine f).BooleanContinuity ↔ ∀ i, (f i).BooleanContinuity := by
  refine ⟨fun b i => AC.boolean (fun _ z => (combine_null _ _).mp z i) b,fun h => ?_⟩
  exact (combine f).boolean_iff_overlap.mpr fun c d m a e =>
    (combine_null _ _).mpr fun i => ((f i).boolean_iff_overlap.mp (h i)) c d m a e

variable (cc : ComplementedCCC (SigmaSublocale X))
include cc

theorem BooleanContinuity.regular (h : μ.BooleanContinuity) (A : SigmaSublocale X) :
    μ.price (￢￢A) = μ.price A := by
  have q := forced_sum cc h.on_opens (￢￢A)
  rw [hnot_hnot_hnot] at q
  exact (ENNReal.add_left_inj (h.extension.measure_ne_top _)).mp
    (q.trans (forced_sum cc h.on_opens A).symm)

theorem boolean_iff_regular :
    μ.BooleanContinuity ↔ ∀ A, μ.price (￢￢A) = μ.price A := by
  refine ⟨fun h => h.regular cc,fun k => μ.boolean_of_rare fun A z => ?_⟩
  rw [← k A,rare_iff_double.mp z,price_bot]

theorem BooleanContinuity.regular_carrier (h : μ.BooleanContinuity) :
    ￢￢μ.carrier = μ.carrier :=
  le_antisymm hnot_hnot_le (full_iff.mp ((h.regular cc _).trans μ.carrier_price))

theorem greatest_extendible_carrier :
    ∃ η : FiniteLaw X, η.BooleanContinuity ∧
      ∀ μ : FiniteLaw X, μ.BooleanContinuity → μ.carrier ≤ η.carrier := by
  let S := {C : SigmaSublocale X | IsComplemented C ∧
    ∃ μ : FiniteLaw X, μ.BooleanContinuity ∧ C ≤ μ.carrier}
  obtain ⟨u,m,e⟩ := cc.sequence (basis_regions X) S (fun _ g => g.1)
    ⟨⟨_,isCompl_bot_top⟩,0,boolean_zero,bot_le⟩
  choose f b l using fun i => (m i).2
  refine ⟨_,(boolean_combine f).mpr b,fun μ h => ?_⟩
  rw [carrier_combine,← h.regular_carrier cc,(basis_regions X).double]
  have t : sSup S ≤ ⨆ i, (f i).carrier := e.ge.trans
    (σSup_le _ _ fun i => (l i).trans (le_iSup (fun j => (f j).carrier) i))
  exact (sSup_le_sSup (show {C | IsComplemented C ∧ C ≤ μ.carrier} ⊆ S from
    fun _ a => ⟨a.1,μ,h,a.2⟩)).trans t

theorem extendible_generator :
    ∃ η : FiniteLaw X, ∀ ν : FiniteLaw X,
      (∃ ρ : SigmaValuation (SigmaSublocale X), ρ.onOpens = ν.val) ↔ ν.AC η := by
  obtain ⟨η,b,k⟩ := greatest_extendible_carrier cc
  refine ⟨η,fun ν => (extension_iff_boolean cc).trans ?_⟩
  exact ⟨fun h => ac_of_extension cc h (k ν h),fun a => a.boolean b⟩

omit cc in
theorem faithful_generator (f : Random.IsFaithful μ.val) :
    ∃ η : FiniteLaw X, ∀ ν : FiniteLaw X, ν.Common ↔ ν.AC η := by
  have c := complemented_ccc f
  obtain ⟨η,k⟩ := extendible_generator c
  exact ⟨η,fun ν => ((common_iff f).trans (boolean_iff_rare c ν).symm).trans
    ((extension_iff_boolean c).symm.trans (k ν))⟩

end SigmaValuation.FiniteLaw
end
