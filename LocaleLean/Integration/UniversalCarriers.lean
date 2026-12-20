/-
Copyright (c) 2026 LocaleLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LocaleLean contributors
-/
import LocaleLean.Integration.IntrinsicCarriers
import LocaleLean.Integration.BooleanDefect

/-! # The intrinsic obstruction to extending all laws

In arbitrary logics one examines the overlaps of an increasing
sequence of complemented regions with the meet of their complements.
If there is a faithful finite law, the condition simplifies to the
absence of probabilities on rare regions. That law need not extend.
-/

open scoped ENNReal
open SigmaCompleteLattice Order
noncomputable section
namespace SigmaValuation
open FiniteLaw
variable {X : Type*} [SigmaFrame X] {A : SigmaSublocale X}

/-- A countable failure of disjointness. -/
def IsOverlap (A : SigmaSublocale X) :=
  ∃ c d : ℕ → SigmaSublocale X, Monotone c ∧ (∀ n, IsCompl (c n) (d n)) ∧ A = overlap c d

theorem IsOverlap.rare (k : IsOverlap A) : IsRare A := by
  obtain ⟨_,_,_,e,rfl⟩ := k
  exact overlap_rare e

theorem IsOverlap.zero (k : IsOverlap A) {μ : FiniteLaw X} (c : μ.BooleanContinuity) :
    μ.price A = 0 := by
  obtain ⟨u,v,m,e,rfl⟩ := k
  have t := μ.jump m e
  rw [← c.continuous m] at t
  exact (ENNReal.add_right_inj (μ.price_ne_top _)).mp (t.symm.trans (add_zero _).symm)

namespace UniversalExtension

theorem iff_overlaps :
    UniversalExtension X ↔ ∀ A : SigmaSublocale X, IsOverlap A → ¬ CarriesProbability A := by
  constructor
  · intro h B k b
    obtain ⟨μ,z⟩ := carries_iff_price.mp b
    exact z (k.zero (h μ))
  intro h μ
  apply μ.boolean_iff_overlap.mpr
  intro u v m _ e
  exact Classical.byContradiction fun z => h _ ⟨u,v,m,e,rfl⟩ (carries_iff_price.mpr ⟨μ,z⟩)

theorem of_rare (k : ∀ A : SigmaSublocale X, IsRare A → ¬ CarriesProbability A) :
    UniversalExtension X :=
  iff_overlaps.mpr fun _ i => k _ i.rare

variable (η : FiniteLaw X) (f : Random.IsFaithful η.val)
include f

theorem iff_no_rare :
    UniversalExtension X ↔ ∀ A : SigmaSublocale X, IsRare A → ¬ CarriesProbability A := by
  refine ⟨fun h B k t => ?_,of_rare⟩
  obtain ⟨μ,b⟩ := carries_iff_price.mp t
  have g : Random.IsFaithful (η + μ).val := by
    intro x y l eq
    apply f x y l
    exact (η.mono l).eq_or_lt.resolve_right fun i =>
      (ENNReal.add_lt_add_of_lt_of_le (μ.ne_top x) i (μ.mono l)).ne eq
  have z := ((η + μ).faithful_iff_rare g).mp (h _) B k
  rw [price_add,add_eq_zero] at z
  exact b z.2

theorem carries_of_not_rare (r : ¬ IsRare A) : CarriesProbability A := by
  apply carries_iff_price.mpr
  exact ⟨η,fun e => r (by
    have h := zero_rare e
    rwa [η.carrier_top.mpr f] at h)⟩

theorem carries_iff (h : UniversalExtension X) :
    CarriesProbability A ↔ ¬ IsRare A :=
  ⟨fun t r => (iff_no_rare η f).mp h _ r t,carries_of_not_rare η f⟩

theorem iff_existence :
    UniversalExtension X ↔ ∀ μ : FiniteLaw X, Nonempty (Extensions μ.val) := by
  refine ⟨fun h μ => ⟨⟨_,(h μ).on_opens⟩⟩,fun a μ => ?_⟩
  obtain ⟨ν⟩ := a η
  obtain ⟨ρ⟩ := a μ
  exact (boolean_iff_valuation μ).mpr ⟨_,determined_by_reference
    (η := η) (θ := μ) ν.property f ρ.property⟩

/-- In particular the classification of all possible prices is
available under this intrinsic test, without a fitted presentation. -/
def reference (h : UniversalExtension X) : PriceReference X where
  law := (h η).extension
  finite := inferInstance
  faithful := by rw [(h η).on_opens]; exact f
  detects A z ρ fin := by
    have r : IsRare A := by
      have k := zero_rare (μ := η) (A := A) z
      rwa [η.carrier_top.mpr f] at k
    exact Classical.byContradiction fun t =>
      (iff_no_rare η f).mp h A r (carries_of_charge ρ t fin)

theorem unique_finite (h : UniversalExtension X) (μ : FiniteLaw X) :
    ∃! ρ : SigmaValuation (SigmaSublocale X), ρ.onOpens = μ.val :=
  ⟨_,(h μ).on_opens,fun _ e => SigmaValuation.ext (determined_by_reference
    (η := η) (θ := μ) (h η).on_opens f e)⟩

theorem unique_sigmaFinite (h : UniversalExtension X) (μ : SigmaValuation X)
    [μ.IsSigmaFiniteValuation] :
    ∃! ρ : SigmaValuation (SigmaSublocale X), ρ.onOpens = μ := by
  let t := h.local_tests μ
  let p := h.reference η f
  refine ⟨_,t.greatest.property,fun ρ e => SigmaValuation.ext fun A => ?_⟩
  have c : A ∈ μ.covered := μ.covered_lower le_top ((μ.covered_top_iff).mpr inferInstance)
  exact (PatchFamily.covered_eq ⟨ρ,e⟩ c).trans
    ((iSup_congr fun u => p.local_prices t ⟨ρ,e⟩ u A).trans (t.covered c).symm)

end UniversalExtension
end SigmaValuation
end
