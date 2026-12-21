/-
Copyright (c) 2026 LocaleLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LocaleLean contributors
-/
import LocaleLean.Integration.RegularKernel
import LocaleLean.Integration.FaithfulClasses
import LocaleLean.Integration.ComplementedZeros

/-! # Finite extensions under the countable chain condition

If complemented regions have the countable chain condition, every
finite extension is forced to equal its Boolean price. Existence
means vanishing on rare regions. A faithful finite law supplies the
chain condition, independently of its own extendibility.
-/

open scoped ENNReal
open SigmaCompleteLattice
noncomputable section
namespace SigmaValuation.FiniteLaw
variable {X : Type*} [SigmaFrame X]
  {μ ν ρ τ : FiniteLaw X} {A B : SigmaSublocale X}
open Order
variable {ρ : SigmaValuation (SigmaSublocale X)}

theorem singular_of_disjoint (h : Disjoint μ.carrier ν.carrier) : μ.Singular ν :=
  fun _ l k => eq_zero_of_carrier
    (bot_unique ((le_inf (carrier_mono l) (carrier_mono k)).trans h.le_bot))

theorem complemented_ccc (f : Random.IsFaithful μ.val) : ComplementedCCC (SigmaSublocale X) := by
  intro S m p
  have l : μ.part '' S ⊆ band {μ} := by
    rintro _ ⟨A,_,rfl⟩
    exact mem_band_iff.mpr (AC.of_le (part_le _ _))
  have a : (μ.part '' S).Pairwise Singular := by
    rintro _ ⟨A,k,rfl⟩ _ ⟨B,t,rfl⟩ n
    exact singular_of_disjoint ((p k t (mt (congrArg μ.part) n)).mono
      (μ.part_carrier _) (μ.part_carrier _))
  apply ((countable_in_band (Set.countable_singleton _) l a).image carrier).mono
  exact fun A h => ⟨_,Set.mem_image_of_mem _ h,μ.carrier_of_complemented f (m A h)⟩

variable (cc : ComplementedCCC (SigmaSublocale X))
include cc

/-- The countable supplement has a cost forced by open prices. -/
theorem forced_sum (h : ρ.onOpens = μ.val) (A : SigmaSublocale X) :
    μ.price A + ρ (￢A) = μ ⊤ := by
  obtain ⟨c,d,e,l,t⟩ := cc.supplement (basis_regions X) A
  have b : ρ ⊤ = μ ⊤ := by rw [← ρ.onOpens_top,h]
  have k := complement_cost h e
  rw [t] at k
  refine le_antisymm ((add_le_add_left (μ.price_mono l) _).trans_eq k) ?_
  exact b.ge.trans ((ρ.mono (sup_hnot_self A).ge).trans
    ((ρ.map_sup _ _).trans (add_le_add_left (extension_le h A) _)))

theorem forced (h : ρ.onOpens = μ.val) (A) : ρ A = μ.price A := by
  have := finite_of_agree h
  refine le_antisymm (extension_le h _) ((ENNReal.add_le_add_iff_right
    (ρ.measure_ne_top (￢A))).mp ?_)
  rw [forced_sum cc h,← h,ρ.onOpens_top]
  exact (ρ.mono (sup_hnot_self A).ge).trans (ρ.map_sup _ _)

theorem extension_common (h : ρ.onOpens = μ.val) (r : IsRare A) :
    μ.price A = 0 := by
  have k := forced_sum cc h A
  rw [rare_iff_hnot.mp r,← ρ.onOpens_top,h] at k
  exact (ENNReal.add_left_inj (μ.ne_top ⊤)).mp (k.trans (zero_add _).symm)

theorem boolean_iff_rare (μ : FiniteLaw X) :
    μ.BooleanContinuity ↔ ∀ A, IsRare A → μ.price A = 0 :=
  ⟨fun h _ => extension_common cc h.on_opens,μ.boolean_of_rare⟩

theorem extension_iff_boolean :
    (∃ ρ : SigmaValuation (SigmaSublocale X), ρ.onOpens = μ.val) ↔ μ.BooleanContinuity :=
  ⟨fun ⟨ρ,h⟩ => (boolean_iff_valuation μ).mpr ⟨ρ,forced cc h⟩,fun k => ⟨_,k.on_opens⟩⟩

theorem unique_iff_rare :
    (∃! ρ : SigmaValuation (SigmaSublocale X), ρ.onOpens = μ.val) ↔
      ∀ A, IsRare A → μ.price A = 0 := by
  rw [← boolean_iff_rare cc,← extension_iff_boolean cc]
  exact ⟨ExistsUnique.exists,fun ⟨ρ,h⟩ => ⟨ρ,h,fun τ k => SigmaValuation.ext fun A =>
    (forced cc k A).trans (forced cc h A).symm⟩⟩

theorem universal_iff_no_rare :
    UniversalExtension X ↔ ∀ A : SigmaSublocale X, IsRare A → ¬ CarriesProbability A := by
  refine ⟨fun h B k b => ?_,UniversalExtension.of_rare⟩
  obtain ⟨ν,t⟩ := carries_iff_price.mp b
  exact t ((boolean_iff_rare cc _).mp (h ν) B k)

theorem ac_of_extension (h : μ.BooleanContinuity) (l : μ.carrier ≤ ν.carrier) : μ.AC ν := by
  intro A z
  have r : IsRare (ν.carrier ⊓ A) := by
    intro B w
    have t := zero_rare z B (le_top.trans (w.trans (sup_le_sup_right inf_le_right _)))
    exact w.trans (sup_le (inf_le_left.trans t) le_rfl)
  have t := (boolean_iff_rare cc _).mp h _ r
  rwa [price,μ.part_inter_carrier l] at t

omit cc in
theorem common_iff_unique (f : Random.IsFaithful μ.val) :
    ν.Common ↔ ∃! ρ : SigmaValuation (SigmaSublocale X), ρ.onOpens = ν.val :=
  (common_iff f).trans (unique_iff_rare (complemented_ccc f)).symm

end SigmaValuation.FiniteLaw
end
