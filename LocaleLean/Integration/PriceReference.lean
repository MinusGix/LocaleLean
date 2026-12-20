/-
Copyright (c) 2026 LocaleLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LocaleLean contributors
-/
import LocaleLean.Integration.PrincipalRemainder
import LocaleLean.Integration.AllLogics

/-! # Reference prices on the region lattice

In any presentation of a lattice that has a faithful finite fitted
presentation, a reference law detects exactly which regions can ever
receive finite positive price. The current observations need not form
a fitted logic.
-/

open scoped ENNReal
open SigmaCompleteLattice
noncomputable section
namespace SigmaValuation
open SigmaSublocale (openSub closedSub openSub_inf openSub_mono openSub_bot openSub_top)
open FiniteLaw
variable {X : Type*} [SigmaFrame X] {μ : SigmaValuation X}
variable {A B : SigmaSublocale X}

theorem zero_of_finite_charge (η : SigmaValuation X) [η.IsFiniteValuation]
    (fit : SigmaSublocale.IsFitted X) (faith : Random.IsFaithful η) (z : η.outerSub A = 0)
    (ρ : SigmaValuation (SigmaSublocale X)) (fin : ρ A ≠ ∞) : ρ A = 0 := by
  have := openCut_finite ρ fin
  have n := Random.null_of_faithful η fit (openCut ρ A) faith z
  refine bot_unique (le_trans ?_ n.le)
  apply le_iInf₂
  intro x l
  change ρ A ≤ ρ (A ⊓ openSub x)
  rw [inf_eq_left.mpr l]

structure PriceReference (X : Type*) [SigmaFrame X] where
  law : SigmaValuation (SigmaSublocale X)
  finite : law.IsFiniteValuation
  faithful : Random.IsFaithful law.onOpens
  detects : ∀ A, law A = 0 → ∀ ρ : SigmaValuation (SigmaSublocale X), ρ A ≠ ∞ → ρ A = 0

namespace PriceReference
attribute [instance] finite
variable {Y : Type*} [SigmaFrame Y]

def transport (η : SigmaValuation Y) [η.IsFiniteValuation]
    (fit : SigmaSublocale.IsFitted Y) (f : Random.IsFaithful η)
    (e : SigmaSublocale X ≃o SigmaSublocale Y) : PriceReference X where
  law := (η.outerSubValuation fit).reindex e
  finite := ⟨ne_top_of_le_ne_top (η.measure_ne_top _) (η.outerSub_le_top _)⟩
  faithful := along_strict fit f e
  detects := by
    intro A z ρ fin
    have r : ρ.reindex e.symm (e A) = ρ A :=
      congrArg ρ (e.symm_apply_apply A)
    exact r.symm.trans (zero_of_finite_charge η fit f z _ (r.trans_ne fin))

variable (p : PriceReference X)

theorem cocontinuous : p.law.IsCocontinuous :=
  cocontinuous_of_faithful (μ := p.law.openLaw) rfl p.faithful

theorem rare_iff (A) : p.law A = 0 ↔ Order.IsRare A := by
  have e := p.law.zero_iff_rare_at p.cocontinuous A
  rwa [(p.law.openLaw.carrier_top).mpr p.faithful] at e

include p in
theorem chargeable_iff (A : SigmaSublocale X) : Chargeable A ↔ ¬ Order.IsRare A := by
  rw [← p.rare_iff]
  exact ⟨fun ⟨ν,_,h,f⟩ z => h (p.detects A z ν f),
    fun h => ⟨p.law,p.cocontinuous.on_finite,h,p.law.measure_ne_top A⟩⟩

include p in
theorem extends_iff (μ : SigmaValuation X) : Nonempty (Extensions μ) ↔ μ.LocalImplications :=
  reference_iff (η := p.law.openLaw) rfl p.faithful μ

include p in
theorem local_prices (h : μ.LocalImplications) (ρ : Extensions μ) : h.system.Matches ρ :=
  patch_agreement (η := p.law.openLaw) rfl p.faithful h ρ

include p in
theorem formula (h : μ.LocalImplications) (ρ : Extensions μ) (A) :
    ρ.val A = h.system.sum A + ρ.val (A ⊓ μ.remainder) :=
  PatchFamily.decomposition p.faithful.principalIdeals (p.local_prices h ρ) A

include p in
theorem unique_iff (h : μ.LocalImplications) :
    Subsingleton (Extensions μ) ↔ h.system.Forced := by
  refine ⟨fun k => (h.system.forced_iff).mpr ⟨_,h.system.recover,
    fun _ _ => k.allEq _ _⟩,?_⟩
  exact fun f => ⟨fun ρ τ =>
    (f.equal (p.local_prices h ρ)).trans (f.equal (p.local_prices h τ)).symm⟩

include p in
theorem every_price (t : ℝ≥0∞) :
    (∃ ρ : Extensions μ, ρ.val A = t) ↔ μ.AdmitsPrice A t := by
  refine ⟨?_,fun ⟨ρ,_,e⟩ => ⟨ρ,e⟩⟩
  rintro ⟨ρ,rfl⟩
  have h := (p.extends_iff μ).mp ⟨ρ⟩
  by_cases f : ρ.val A = ∞
  · rw [f]
    exact ⟨_,h.cocontinuous,top_unique (f.ge.trans (h.dominates ρ A))⟩
  apply (h.price_finite_iff f).mpr
  refine ⟨compatible_of_finite ρ f,h.system.lower_bound (p.local_prices h ρ) _,?_⟩
  by_cases z : Order.IsRare (A ⊓ μ.remainder)
  · have r := p.detects _ ((p.rare_iff _).mpr z) ρ.val
      (ne_top_of_le_ne_top f (ρ.val.mono inf_le_left))
    exact Or.inl (by rw [p.formula h ρ A,r,add_zero])
  exact Or.inr ((p.chargeable_iff _).mpr z)

include p in
theorem finite_range (h : μ.LocalImplications) {t : ℝ≥0∞} (f : t ≠ ∞) :
    (∃ ρ : Extensions μ, ρ.val A = t) ↔ μ.FiniteCompatible A ∧ h.system.sum A ≤ t ∧
      (h.system.sum A = t ∨ ¬ Order.IsRare (A ⊓ μ.remainder)) := by
  rw [p.every_price,h.price_finite_iff f,p.chargeable_iff]

include p in
theorem infinite_range (h : μ.LocalImplications) :
    (∃ ρ : Extensions μ, ρ.val A = ∞) ↔ A ∉ μ.covered ∨ h.system.sum A = ∞ := by
  rw [p.every_price,h.price_infinite_iff]

end PriceReference

end SigmaValuation
end
