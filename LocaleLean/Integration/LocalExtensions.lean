/-
Copyright (c) 2026 LocaleLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LocaleLean contributors
-/
import LocaleLean.Integration.PatchFamily
import LocaleLean.Integration.SigmaFiniteExtension

/-! # The local implication test needs no cover hypothesis

On every σ-frame a law has an extension preserving filtered infima
with a finite member iff every finite open restriction passes the
finite implication test. There is then a greatest extension. Uniqueness
may fail, even for extensions having that continuity property.
-/

open scoped ENNReal
open SigmaCompleteLattice
noncomputable section
namespace SigmaValuation
open SigmaSublocale (openSub closedSub openSub_inf openSub_mono openSub_bot openSub_top)
open FiniteLaw
variable {X : Type*} [SigmaFrame X] {μ : SigmaValuation X}
variable {A B : SigmaSublocale X}

namespace PatchFamily
variable (F : PatchFamily μ)

theorem sum_stable : F.sum.StablySigmaContinuous := by
  intro C f m
  have eq (u) : F.law u (C ⊓ σSup f) = ⨆ n, F.law u (C ⊓ f n) := by
    have := finite_of_agree (μ := μ.patchLawAt u) (F.agrees u)
    exact (F.law u).stablySigmaContinuous_of_finite _ _ m
  simp_rw [sum_apply,eq]
  exact iSup_comm

theorem sum_cocontinuous (h : ∀ u, (F.law u).IsCocontinuous) :
    F.sum.IsCocontinuousOnFinite := by
  have : Nonempty μ.Patch := ⟨⟨⊥,by simp⟩⟩
  refine F.sum.cocontinuous_of_cuts (fun u : μ.Patch => openSub_isCompl_closedSub u.val)
    (fun Z => ?_) fun u => ?_
  · simp_rw [F.sum_cut,F.sum_apply]
  have e : F.sum.cut (openSub_isCompl_closedSub u.val) = F.law u :=
    SigmaValuation.ext (F.sum_cut u)
  rw [e]; exact h _

theorem greatest_cocontinuous (h : ∀ u, (F.law u).IsCocontinuous) :
    F.greatest.val.IsCocontinuousOnFinite :=
  F.sum.outsideInfinity_cocontinuous μ.covered_lower μ.covered_closed (F.sum_cocontinuous h)

end PatchFamily

namespace LocalImplications
variable (h : μ.LocalImplications)

theorem patch (h : μ.LocalImplications) (u : μ.Patch) :
    (μ.patchLawAt u).BooleanContinuity :=
  (μ.patchLawAt u).boolean_iff_implications.mpr (h u.val u.property)

def system (h : μ.LocalImplications) : PatchFamily μ where
  law u := (h.patch u).extension
  agrees u := (h.patch u).on_opens
  compatible := by
    intro u v l A
    let ρ := (h.patch v).extension
    let k := openSub_isCompl_closedSub u.val
    have e : (ρ.cut k).onOpens = (μ.patchLawAt u).val := by
      rw [cut_opens,show ρ.onOpens = (μ.patchLawAt v).val from (h.patch v).on_opens]
      apply SigmaValuation.ext
      intro x
      change μ (v.val ⊓ (u.val ⊓ x)) = μ (u.val ⊓ x)
      rw [← inf_assoc,inf_eq_right.mpr l]
    have := finite_of_agree (h.patch v).on_opens
    exact (FiniteLaw.cocontinuous_iff e).mp
      (ρ.cut_cocontinuous (h.patch v).cocontinuous.on_finite k (ρ.measure_ne_top _)) A

def greatest (h : μ.LocalImplications) : Extensions μ := h.system.greatest

include h
theorem cocontinuous : h.greatest.val.IsCocontinuousOnFinite :=
  h.system.greatest_cocontinuous fun u => (h.patch u).cocontinuous

theorem covered (k : A ∈ μ.covered) :
    h.greatest.val A = ⨆ u : μ.Patch, (μ.patchLawAt u).price A := h.system.value k

theorem uncovered (k : A ∉ μ.covered) : h.greatest.val A = ∞ :=
  h.system.infinite k

theorem dominates (ρ : Extensions μ) (A : SigmaSublocale X) :
    ρ.val A ≤ h.greatest.val A := by
  by_cases m : A ∈ μ.covered
  · rw [h.covered m,covered_price m ρ.val]
    exact iSup_mono fun u => extension_le (μ := μ.patchLawAt u)
      ((PatchFamily.ofExtension ρ).agrees u) A
  rw [h.uncovered m]; exact le_top

theorem agree (ρ : Extensions μ) (c : ρ.val.IsCocontinuousOnFinite) (m : A ∈ μ.covered) :
    ρ.val A = h.greatest.val A := by
  rw [h.covered m,covered_price m ρ.val]
  apply iSup_congr
  intro u
  have t : ρ.val (openSub u.val) ≠ ∞ := (DFunLike.congr_fun ρ.property u.val).trans_ne u.property
  exact (FiniteLaw.cocontinuous_iff (μ := μ.patchLawAt u)
    ((PatchFamily.ofExtension ρ).agrees u)).mp
      (ρ.val.cut_cocontinuous c (openSub_isCompl_closedSub u.val) t) A

end LocalImplications

theorem local_iff_exists (μ : SigmaValuation X) :
    μ.LocalImplications ↔ μ.HasCanonicalExtension :=
  ⟨fun h => ⟨_,h.greatest.property,h.cocontinuous⟩,HasCanonicalExtension.local_tests⟩

theorem local_iff_greatest (μ : SigmaValuation X) :
    μ.LocalImplications ↔ ∃ ρ : Extensions μ, ρ.val.IsCocontinuousOnFinite ∧
      ∀ τ : Extensions μ, ∀ A, τ.val A ≤ ρ.val A :=
  ⟨fun h => ⟨_,h.cocontinuous,h.dominates⟩,fun ⟨ρ,k,_⟩ =>
    (local_iff_exists _).mpr ⟨_,ρ.property,k⟩⟩

end SigmaValuation
end
