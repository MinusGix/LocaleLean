/-
Copyright (c) 2026 LocaleLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LocaleLean contributors
-/
import LocaleLean.Integration.ResidualPrices

/-! # Valuations of arbitrary mass with the complemented chain condition

All compatible finite patch extensions coincide. The countable
selection theorem makes the ideal of covered opens principal. Thus
all variation of prices is on the remaining interval, with exactly
one parameter per possible joint choice on that interval.
-/

open scoped ENNReal
open SigmaCompleteLattice
noncomputable section
namespace SigmaValuation
open SigmaSublocale (openSub closedSub openSub_inf openSub_mono openSub_bot openSub_top)
open FiniteLaw
variable {X : Type*} [SigmaFrame X] {μ : SigmaValuation X}
variable {A B : SigmaSublocale X}

namespace ChainCondition
variable (cc : Order.ComplementedCCC (SigmaSublocale X))
include cc

theorem principal : SigmaFrame.HasPrincipalIdeals X := by
  intro I
  let S := openSub '' {x | x ∈ I}
  have c : ∀ A ∈ S, IsComplemented A := by
    rintro _ ⟨x,_,rfl⟩
    exact ⟨_,openSub_isCompl_closedSub _⟩
  obtain ⟨u,m,e⟩ := cc.sequence (Order.basis_regions X) S c ⟨⊥,I.bot_mem,openSub_bot⟩
  choose f l a using m
  refine ⟨σSup f,I.σSup_mem f l,fun x h => SigmaSublocale.openSub_le_openSub_iff.mp ?_⟩
  have t : (openSub ∘ f) = u := funext a
  rw [SigmaSublocale.openSub_σSup,SigmaSublocale.iSup_eq_sSup,t]
  change openSub x ≤ sSup (Set.range u)
  rw [sSup_range]
  exact (le_sSup (show openSub x ∈ S from ⟨_,h,rfl⟩)).trans e.ge

theorem exists_iff (μ : SigmaValuation X) :
    Nonempty (Extensions μ) ↔ μ.LocalImplications := by
  refine ⟨?_,fun h => ⟨h.greatest⟩⟩
  rintro ⟨ρ⟩ u f
  let v : μ.Patch := ⟨u,f⟩
  exact (μ.patchLawAt v).boolean_iff_implications.mp
    ((extension_iff_boolean cc).mp ⟨_,(PatchFamily.ofExtension ρ).agrees v⟩)

theorem exists_iff_rare (μ : SigmaValuation X) :
    Nonempty (Extensions μ) ↔ ∀ u : μ.Patch, ∀ A, Order.IsRare A →
      (μ.patchLawAt u).price A = 0 := by
  rw [exists_iff cc]
  refine ⟨fun h u => (boolean_iff_rare cc _).mp (h.patch u),fun h u f => ?_⟩
  let v : μ.Patch := ⟨u,f⟩
  exact (μ.patchLawAt v).boolean_iff_implications.mp ((boolean_iff_rare cc _).mpr (h v))

theorem always_matches (h : μ.LocalImplications) (ρ : Extensions μ) : h.system.Matches ρ :=
  fun u => FiniteLaw.forced (μ := μ.patchLawAt u) cc ((PatchFamily.ofExtension ρ).agrees u)

theorem unique_iff (h : μ.LocalImplications) :
    Subsingleton (Extensions μ) ↔ h.system.Forced := by
  refine ⟨fun k => h.system.forced_iff.mpr
    ⟨_,h.system.recover,fun _ _ => k.allEq _ _⟩,fun f => ?_⟩
  exact ⟨fun a b => (f.equal (always_matches cc h a)).trans (f.equal (always_matches cc h b)).symm⟩

theorem unique_sigmaFinite [μ.IsSigmaFiniteValuation] :
    (∃! ρ : SigmaValuation (SigmaSublocale X), ρ.onOpens = μ) ↔ μ.LocalImplications := by
  refine ⟨fun ⟨ρ,e,_⟩ => (exists_iff cc μ).mp ⟨⟨ρ,e⟩⟩,fun h => ?_⟩
  have s := (unique_iff cc h).mpr h.system.forced_of_cover
  exact ⟨_,h.greatest.property,fun ρ k => congrArg Subtype.val (s.allEq ⟨ρ,k⟩ h.greatest)⟩

def residualEquiv (h : μ.LocalImplications) : Residual μ ≃ Extensions μ where
  toFun := h.system.glue
  invFun := residue (principal cc)
  left_inv ν := Subtype.ext (h.system.glue_residual ν)
  right_inv ρ := Subtype.ext (SigmaValuation.ext fun A => by
    rw [PatchFamily.glue_apply]
    exact (PatchFamily.decomposition (principal cc) (always_matches cc h ρ) A).symm)

theorem price_finite_iff (h : μ.LocalImplications) {t : ℝ≥0∞} (f : t ≠ ∞) :
    (∃ ρ : Extensions μ, ρ.val A = t) ↔
      μ.FiniteCompatible A ∧ h.system.sum A ≤ t ∧
      (h.system.sum A = t ∨ IntervalProbability (A ⊓ μ.remainder)) := by
  rw [← h.system.price_finite_iff (principal cc) f]
  exact exists_congr fun ρ => (and_iff_right (always_matches cc h ρ)).symm

theorem price_infinite_iff (h : μ.LocalImplications) :
    (∃ ρ : Extensions μ, ρ.val A = ∞) ↔ A ∉ μ.covered ∨ h.system.sum A = ∞ := by
  rw [← h.system.price_infinite_iff]
  exact exists_congr fun ρ => (and_iff_right (always_matches cc h ρ)).symm

end ChainCondition

end SigmaValuation
end
