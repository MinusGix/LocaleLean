/-
Copyright (c) 2026 LocaleLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LocaleLean contributors
-/
import LocaleLean.Integration.ExtensionProduct
import LocaleLean.Integration.ExtensionCone

/-! # The Boolean extension theorem for σ-finite laws

One exhaustion suffices. Equivalently one may test every finite open
restriction. The canonical extension is unique among laws preserving
filtered infima with a finite member. If the original law is strict on
comparable finite-price opens, any extension has that property.
-/

open scoped ENNReal
open SigmaCompleteLattice
noncomputable section
namespace SigmaValuation
open SigmaSublocale (openSub closedSub openSub_inf openSub_mono openSub_bot openSub_top)
open FiniteLaw
variable {X : Type*} [SigmaFrame X] {μ : SigmaValuation X}

/-- Strictness is imposed only on the finite part of the observable law. -/
def StrictOnFinite (μ : SigmaValuation X) :=
  ∀ a b, a ≤ b → μ b ≠ ∞ → μ a = μ b → a = b

def LocalImplications (μ : SigmaValuation X) :=
  ∀ u, ∀ h : μ u ≠ ∞,
    (FiniteLaw.mk (μ.restrict u) (μ.restrict_isFiniteValuation u h)).ImplicationTest

def HasCanonicalExtension (μ : SigmaValuation X) :=
  ∃ ρ : SigmaValuation (SigmaSublocale X), ρ.onOpens = μ ∧ ρ.IsCocontinuousOnFinite

theorem HasCanonicalExtension.local_tests (h : μ.HasCanonicalExtension) :
    μ.LocalImplications := by
  obtain ⟨ρ,e,c⟩ := h
  intro u fin
  let θ : FiniteLaw X := ⟨μ.restrict u,μ.restrict_isFiniteValuation _ fin⟩
  have eq : (ρ.cut (openSub_isCompl_closedSub u)).onOpens = θ.val := by rw [cut_opens,e]
  have k := ρ.cut_cocontinuous c (openSub_isCompl_closedSub u)
    ((DFunLike.congr_fun e u).trans_ne fin)
  exact θ.boolean_iff_implications.mp ((boolean_iff_valuation θ).mpr
    ⟨_,(FiniteLaw.cocontinuous_iff eq).mp k⟩)

namespace Exhaustion
variable (E : Exhaustion μ) {ρ τ : SigmaValuation (SigmaSublocale X)}

def Tests := ∀ n, (E.incrementLaw n).BooleanContinuity

theorem tests_of_stages (h : ∀ n, (E.stage n).ImplicationTest) : E.Tests := by
  intro n
  have p := (E.stage (n+1)).boolean_iff_implications.mpr (h (n+1))
  exact p.down (part_le _ _)

def canonical (h : E.Tests) : Extensions μ :=
  E.assemble fun n => ⟨(h n).extension,(h n).on_opens⟩

theorem canonical_apply (h : E.Tests) (A : SigmaSublocale X) :
    (E.canonical h).val A = ∑' n, (E.incrementLaw n).price A := rfl

theorem canonical_cocontinuous (h : E.Tests) : (E.canonical h).val.IsCocontinuousOnFinite := by
  rw [E.product_cocontinuous]
  change ∀ n, (E.components (E.assemble _) n).val.IsCocontinuous
  rw [E.recover]
  exact fun n => (h n).cocontinuous

theorem canonical_greatest (h : E.Tests) (e : ρ.onOpens = μ) (A : SigmaSublocale X) :
    ρ A ≤ (E.canonical h).val A := by
  rw [E.canonical_apply,← E.tsum_shells ρ A]
  exact tsum_le_tsum fun n => extension_le (E.component e n) A

theorem canonical_stable (h : E.Tests) : (E.canonical h).val.StablySigmaContinuous := by
  have ex : μ.IsSigmaFiniteValuation := ⟨E.u,E.mono,E.full,E.fin⟩
  have k : (E.canonical h).val.onOpens.IsSigmaFiniteValuation :=
    (E.canonical h).property.symm ▸ ex
  exact stable_of_open_cover _

theorem tests_iff : E.Tests ↔ μ.HasCanonicalExtension :=
  ⟨fun h => ⟨_,(E.canonical h).property,E.canonical_cocontinuous h⟩,
    fun h => E.tests_of_stages fun n => h.local_tests _ (E.fin n)⟩

theorem stages_iff : (∀ n, (E.stage n).ImplicationTest) ↔ μ.HasCanonicalExtension :=
  ⟨fun h => E.tests_iff.mp (E.tests_of_stages h),fun h n => h.local_tests _ (E.fin n)⟩

theorem stage_carrier (h : μ.StrictOnFinite) (n) :
    (E.stage n).carrier = openSub (E.u n) := by
  refine le_antisymm (E.stage_le n) ?_
  intro a b r
  obtain ⟨l,k⟩ := ((E.stage n).carrier_rel _ _).mp r
  have f (x : X) := ne_top_of_le_ne_top (E.fin n)
    (μ.mono (inf_le_left : E.u n ⊓ x ≤ E.u n))
  have s := h (E.u n ⊓ (a ⊓ b)) _ (inf_le_inf_left _ inf_le_left) (f a) l.symm
  have t := h (E.u n ⊓ (a ⊓ b)) _ (inf_le_inf_left _ inf_le_right) (f b) k.symm
  change a ⊓ E.u n = b ⊓ E.u n
  rw [inf_comm,← s,t,inf_comm]

include E in
theorem cocontinuous_of_strict (h : μ.StrictOnFinite) (e : ρ.onOpens = μ) :
    ρ.IsCocontinuousOnFinite := by
  refine ρ.cocontinuous_of_cuts (fun i => openSub_isCompl_closedSub (E.u i))
    (ρ.open_exhaustion E.mono E.full) fun n => ?_
  apply (carrier_test (E.restricted e n)).mpr
  rw [E.stage_carrier h n,cut_apply,inf_idem,stage_apply,inf_top_eq]
  exact DFunLike.congr_fun e _

end Exhaustion

theorem local_iff_canonical (μ : SigmaValuation X) [μ.IsSigmaFiniteValuation] :
    μ.LocalImplications ↔ μ.HasCanonicalExtension := by
  let E := exhaustion μ
  exact ⟨fun h => E.stages_iff.mp fun n => h _ (E.fin n),HasCanonicalExtension.local_tests⟩

theorem local_iff_unique (μ : SigmaValuation X) [μ.IsSigmaFiniteValuation] :
    μ.LocalImplications ↔ ∃! ρ : SigmaValuation (SigmaSublocale X),
      ρ.onOpens = μ ∧ ρ.IsCocontinuousOnFinite := by
  rw [local_iff_canonical]
  refine ⟨?_,fun h => h.exists⟩
  rintro ⟨ρ,e,c⟩
  exact ⟨ρ,⟨e,c⟩,fun _ k => (exhaustion μ).unique k.1 e k.2 c⟩

theorem StrictOnFinite.extension_iff [μ.IsSigmaFiniteValuation] (h : μ.StrictOnFinite) :
    μ.LocalImplications ↔ ∃ ρ : SigmaValuation (SigmaSublocale X), ρ.onOpens = μ := by
  rw [local_iff_canonical]
  exact ⟨fun ⟨ρ,e,_⟩ => ⟨ρ,e⟩,
    fun ⟨ρ,e⟩ => ⟨ρ,e,(exhaustion μ).cocontinuous_of_strict h e⟩⟩

theorem StrictOnFinite.unique [μ.IsSigmaFiniteValuation] (h : μ.StrictOnFinite)
    {ρ τ : SigmaValuation (SigmaSublocale X)} (e : ρ.onOpens = μ) (d : τ.onOpens = μ) : ρ = τ :=
  let E := exhaustion μ
  E.unique e d (E.cocontinuous_of_strict h e) (E.cocontinuous_of_strict h d)

end SigmaValuation
end
