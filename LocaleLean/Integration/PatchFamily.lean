/-
Copyright (c) 2026 LocaleLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LocaleLean contributors
-/
import LocaleLean.Integration.FinitePatches

/-! # Assembling extensions over arbitrary finite-price patches

The restriction map from global extensions onto compatible systems of
finite extensions has a greatest section. It takes the directed supremum
of the patch prices on covered regions and assigns infinity elsewhere.
-/

open scoped ENNReal
open SigmaCompleteLattice
noncomputable section
namespace SigmaValuation
open SigmaSublocale (openSub closedSub openSub_inf openSub_mono openSub_bot openSub_top)
open FiniteLaw
variable {X : Type*} [SigmaFrame X] {μ : SigmaValuation X}
variable {A B : SigmaSublocale X}

/-- On nested patches the smaller price is obtained by cutting the larger. -/
structure PatchFamily (μ : SigmaValuation X) where
  law : μ.Patch → SigmaValuation (SigmaSublocale X)
  agrees : ∀ u, (law u).onOpens = μ.restrict u.val
  compatible : ∀ {u v : μ.Patch}, u ≤ v → ∀ A, law v (A ⊓ openSub u.val) = law u A

namespace PatchFamily
variable (F : PatchFamily μ)

def ofExtension (ρ : Extensions μ) : PatchFamily μ where
  law u := ρ.val.cut (openSub_isCompl_closedSub u.val)
  agrees u := by rw [cut_opens,ρ.property]
  compatible := by
    intro u v l A
    rw [cut_apply,cut_apply,inf_assoc,inf_eq_left.mpr (openSub_mono l)]

theorem mono (A : SigmaSublocale X) : Monotone fun u => F.law u A := by
  intro u v l
  exact (F.compatible l A).ge.trans ((F.law v).mono inf_le_left)

/-- The part determined by the finite restrictions before setting
infinite prices on the uncovered regions. -/
def sum : SigmaValuation (SigmaSublocale X) where
  toFun A := ⨆ u, F.law u A
  map_bot' := by simp
  monotone' := fun _ _ l => iSup_mono fun u => (F.law u).mono l
  modular' A B := by
    have : IsDirectedOrder μ.Patch := directed_patches _
    rw [ENNReal.iSup_add_iSup_of_monotone (F.mono A) (F.mono B),
      ENNReal.iSup_add_iSup_of_monotone (F.mono (A ⊔ B)) (F.mono (A ⊓ B))]
    exact iSup_congr fun u => (F.law u).modular A B
  σcontinuous' f m := by
    simp_rw [fun u => (F.law u).σcontinuous m]
    exact iSup_comm

theorem sum_apply (A : SigmaSublocale X) : F.sum A = ⨆ u, F.law u A := rfl

theorem sum_cut (u : μ.Patch) (A : SigmaSublocale X) :
    F.sum (A ⊓ openSub u.val) = F.law u A := by
  rw [F.sum_apply]
  refine le_antisymm (iSup_le fun v => ?_)
    (le_iSup_of_le u (F.compatible (le_refl u) A).ge)
  let t : μ.Patch := ⟨u.val ⊔ v.val,sup_finite u.property v.property⟩
  exact (F.mono _ (show v ≤ t from le_sup_right)).trans_eq
    (F.compatible (show u ≤ t from le_sup_left) A)

theorem sum_opens (x : X) : F.sum (openSub x) = ⨆ u : μ.Patch, μ (u.val ⊓ x) := by
  exact iSup_congr fun u => DFunLike.congr_fun (F.agrees u) x

theorem sum_covered {x : X} (h : openSub x ∈ μ.covered) : F.sum (openSub x) = μ x :=
  (F.sum_opens x).trans (covered_observable h).symm

def greatest : Extensions μ where
  val := F.sum.outsideInfinity μ.covered_lower μ.covered_closed
  property := by
    classical
    apply SigmaValuation.ext
    intro x
    change F.sum.outsideInfinity μ.covered_lower μ.covered_closed (openSub x) = μ x
    by_cases h : openSub x ∈ μ.covered
    · rw [inside F.sum μ.covered_lower μ.covered_closed h,F.sum_covered h]
    rw [outside F.sum μ.covered_lower μ.covered_closed h]
    exact (not_not.mp (mt covered_finite h)).symm

theorem value (h : A ∈ μ.covered) : F.greatest.val A = F.sum A :=
  F.sum.inside μ.covered_lower μ.covered_closed h

theorem infinite (h : A ∉ μ.covered) : F.greatest.val A = ∞ :=
  F.sum.outside μ.covered_lower μ.covered_closed h

theorem recover (u : μ.Patch) (A : SigmaSublocale X) :
    F.greatest.val (A ⊓ openSub u.val) = F.law u A := by
  rw [F.value (μ.covered_lower inf_le_right (covered_finite u.property)),F.sum_cut]

theorem covered_eq (ρ : Extensions μ) (h : A ∈ μ.covered) :
    ρ.val A = (ofExtension ρ).sum A := covered_price h _

theorem le_greatest (ρ : Extensions μ) (A : SigmaSublocale X) :
    ρ.val A ≤ (ofExtension ρ).greatest.val A := by
  by_cases m : A ∈ μ.covered
  · exact ((covered_eq ρ m).trans ((ofExtension ρ).value m).symm).le
  rw [(ofExtension ρ).infinite m]; exact le_top

theorem exists_iff (μ : SigmaValuation X) :
    (∃ ρ : SigmaValuation (SigmaSublocale X), ρ.onOpens = μ) ↔ Nonempty (PatchFamily μ) :=
  ⟨fun ⟨ρ,e⟩ => ⟨ofExtension ⟨ρ,e⟩⟩,fun ⟨F⟩ => ⟨_,F.greatest.property⟩⟩

end PatchFamily

end SigmaValuation
end
