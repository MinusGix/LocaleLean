/-
Copyright (c) 2026 LocaleLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LocaleLean contributors
-/
import LocaleLean.Integration.PriceRange

/-! # A single complementary region when the σ-ideals are principal

There is a largest open covered by finite-price opens. Its closed
complement is the remainder. Every extension splits across this pair,
even without continuity for filtered meets or any finiteness of the
region being priced.
-/

open scoped ENNReal
open SigmaCompleteLattice
noncomputable section
namespace SigmaValuation
open SigmaSublocale (openSub closedSub openSub_inf openSub_mono openSub_bot openSub_top)
open FiniteLaw
variable {X : Type*} [SigmaFrame X] {μ : SigmaValuation X}
variable {A B : SigmaSublocale X}

def coveredOpens (μ : SigmaValuation X) : SigmaIdeal X where
  carrier := {u | openSub u ∈ μ.covered}
  bot_mem := covered_finite (by simp)
  down_closed _ _ l h := μ.covered_lower (openSub_mono l) h
  σSup_mem u f := by
    change openSub (σSup u) ∈ μ.covered
    rw [SigmaSublocale.openSub_σSup,SigmaSublocale.iSup_eq_sSup]
    exact μ.covered_closed _ (Set.range_subset_iff.mpr f) (Set.countable_range _)

variable (pr : SigmaFrame.HasPrincipalIdeals X)
include pr

theorem principal_remainder (μ : SigmaValuation X) :
    ∃ v : X, openSub v ∈ μ.covered ∧ μ.remainder = closedSub v ∧
      ∀ A, A ∈ μ.covered ↔ A ≤ openSub v := by
  obtain ⟨v,m,l⟩ := pr μ.coveredOpens
  have d := covered_iff_disjoint.mp (show openSub v ∈ μ.covered from m)
  have e : μ.remainder = closedSub v := by
    refine le_antisymm ((openSub_isCompl_closedSub v).le_right_iff.mpr d.symm) ?_
    exact le_iInf fun u => SigmaSublocale.closedSub_anti (l u.val (covered_finite u.property))
  exact ⟨v,m,e,fun A => by rw [covered_iff_disjoint,e,(openSub_isCompl_closedSub v).le_left_iff]⟩

theorem split_remainder (ρ : Extensions μ) (A : SigmaSublocale X) :
    ρ.val A = (PatchFamily.ofExtension ρ).sum A + ρ.val (A ⊓ μ.remainder) := by
  obtain ⟨v,m,e,top⟩ := principal_remainder pr μ
  have q : ρ.val (A ⊓ openSub v) = (PatchFamily.ofExtension ρ).sum A := by
    rw [covered_price (μ.covered_lower inf_le_right m)]
    apply iSup_congr
    intro u
    rw [inf_assoc,inf_eq_right.mpr ((top _).mp (covered_finite u.property))]
    rfl
  rw [e,← q]
  exact (ρ.val.cut_add (openSub_isCompl_closedSub v) A).symm

theorem PatchFamily.decomposition {F : PatchFamily μ} {ρ : Extensions μ}
    (e : F.Matches ρ) (A) :
    ρ.val A = F.sum A + ρ.val (A ⊓ μ.remainder) := by
  have k : (PatchFamily.ofExtension ρ).sum A = F.sum A := iSup_congr fun u => e u A
  exact (split_remainder pr ρ A).trans (congrArg (· + ρ.val (A ⊓ μ.remainder)) k)

omit pr
namespace FiniteLaw
variable {η θ : FiniteLaw X} {ν ρ : SigmaValuation (SigmaSublocale X)}

/-- One extendible faithful finite reference forces uniqueness for
*every* finite observable law admitting an extension. -/
theorem determined_by_reference (e : ν.onOpens = η.val) (faith : Random.IsFaithful η.val)
    (a : ρ.onOpens = θ.val) (A) : ρ A = θ.price A := by
  have f : Random.IsFaithful (η + θ).val := by
    intro x y l eq
    apply faith _ _ l
    exact (η.mono l).eq_or_lt.resolve_right fun k =>
      (ENNReal.add_lt_add_of_lt_of_le (θ.ne_top x) k (θ.mono l)).ne eq
  have k : (ν.plus ρ).onOpens = (η + θ).val := by
    apply SigmaValuation.ext
    intro u
    exact congrArg₂ (· + ·) (DFunLike.congr_fun e u) (DFunLike.congr_fun a u)
  have t := (FiniteLaw.cocontinuous_iff k).mp (cocontinuous_of_faithful k f) A
  rw [plus_apply,price_add,(FiniteLaw.cocontinuous_iff e).mp
    (cocontinuous_of_faithful e faith) A] at t
  exact (ENNReal.add_right_inj (η.price_ne_top A)).mp t

end FiniteLaw

theorem patch_agreement {η : FiniteLaw X} {ν : SigmaValuation (SigmaSublocale X)}
    (e : ν.onOpens = η.val) (faith : Random.IsFaithful η.val)
    (h : μ.LocalImplications) (ρ : Extensions μ) : h.system.Matches ρ :=
  fun u => determined_by_reference (θ := μ.patchLawAt u) e faith
    ((PatchFamily.ofExtension ρ).agrees u)

theorem reference_iff {η : FiniteLaw X} {ν : SigmaValuation (SigmaSublocale X)}
    (e : ν.onOpens = η.val) (faith : Random.IsFaithful η.val) (μ : SigmaValuation X) :
    Nonempty (Extensions μ) ↔ μ.LocalImplications := by
  refine ⟨?_,fun h => ⟨h.greatest⟩⟩
  rintro ⟨ρ⟩ u f
  let v : μ.Patch := ⟨u,f⟩
  let θ := μ.patchLawAt v
  apply θ.boolean_iff_implications.mp
  exact (boolean_iff_valuation θ).mpr ⟨_,determined_by_reference (θ := θ) e faith
    ((PatchFamily.ofExtension ρ).agrees v)⟩

end SigmaValuation
end
