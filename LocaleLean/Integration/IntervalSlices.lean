/-
Copyright (c) 2026 LocaleLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LocaleLean contributors
-/
import LocaleLean.Integration.IntervalProjection
import LocaleLean.Integration.PartitionProduct
import LocaleLean.Integration.RelativeIsomorphism
import LocaleLean.SigmaSublocale.CountableSum

/-! # Realizing intervals by a sum of quotient σ-locales

For each condition, take the part of the upper endpoint where this
is the first failure. Pullback to the disjoint sum is surjective
on regions and induces exactly the comparisons of the interval.
This works for all σ-frames.
-/

open Order SigmaCompleteLattice
noncomputable section
namespace SigmaSublocale
universe u
variable {X : Type u} [SigmaFrame X]
local notation "L" => SigmaSublocale X
variable {A B : SigmaSublocale X}
namespace Slices
open FirstFailure
variable (B : SigmaSublocale X) (c d : ℕ → SigmaSublocale X) (k : ∀ i, IsCompl (c i) (d i))

def slice (i : ℕ) := B ⊓ exit c d i

abbrev Space := SeriesOpens fun i => (slice B c d i).Quotient

def map : X →σ Space B c d :=
  SeriesOpens.combine (X := fun i => (slice B c d i).Quotient)
    (fun i => Quotient.mkHom (slice B c d i))

theorem at_slice (Z : L) (i : ℕ) :
    comap (slice B c d i) (SeriesOpens.regions (pullback (map B c d) Z) i) =
      Z ⊓ slice B c d i := by
  rw [map,SeriesOpens.regions_combine,comap_pullback]

include k

theorem compare :
    IntervalComparison (B ⊓ ⨅ i, c i) B (pullback (map B c d)) := by
  intro x y
  rw [← SeriesOpens.regions.le_iff_le,sup_comm (_ ⊓ _),sup_inf_left,le_inf_iff,
    and_iff_right (inf_le_right.trans le_sup_right),← comparison c d k]
  constructor
  · intro l i
    have h := comap_mono (slice B c d i) (l i)
    rw [at_slice,at_slice,slice,← inf_assoc] at h
    exact h.trans inf_le_left
  intro l i
  apply (comap_le_comap_iff _ _ _).mp
  rw [at_slice,at_slice,slice,← inf_assoc]
  exact le_inf (l i) (inf_le_inf inf_le_right le_rfl)

theorem onto : Function.Surjective (pullback (map B c d)) := by
  intro z
  let u (i : ℕ) := comap (slice B c d i) (SeriesOpens.regions z i)
  have l (i : ℕ) : u i ≤ slice B c d i := comap_le _ _
  refine ⟨⨆ i, u i,SeriesOpens.regions.injective (funext fun i => ?_)⟩
  apply comap_inj
  rw [at_slice]
  refine le_antisymm ?_ (le_inf (_root_.le_iSup u i) (l i))
  obtain ⟨w,e⟩ := complemented c d k i
  have r : (⨆ j, u j) ≤ u i ⊔ w := by
    refine _root_.iSup_le fun j => ?_
    by_cases a : j = i
    · rw [a]
      exact le_sup_left
    exact le_sup_of_le_right (((l j).trans inf_le_right).trans
      (e.le_right_iff.mpr (separated c d k a)))
  exact (inf_le_inf_left _ (show slice B c d i ≤ exit c d i from inf_le_right)).trans
    (e.inf_left_le_of_le_sup_right r)

def iso : Set.Icc (B ⊓ ⨅ i, c i) B ≃o SigmaSublocale (Space B c d) :=
  (compare B c d k).iso inf_le_left (onto B c d k)

end Slices


theorem interval_presentation (h : RelativeTests A B) :
    ∃ (Y : Type u) (_ : SigmaFrame Y) (b : X →σ Y),
      IntervalComparison A B (pullback b) ∧ Function.Surjective (pullback b) := by
  obtain ⟨c,p,rfl⟩ := h
  choose d k using p
  exact ⟨_,inferInstance,Slices.map B c d,Slices.compare B c d k,Slices.onto B c d k⟩

theorem tests_iff_presentable :
    RelativeTests A B ↔
      ∃ (Y : Type u) (_ : SigmaFrame Y), Nonempty (Set.Icc A B ≃o SigmaSublocale Y) := by
  constructor
  · intro h
    obtain ⟨Y,i,b,k,o⟩ := interval_presentation h
    exact ⟨Y,i,⟨k.iso h.le o⟩⟩
  rintro ⟨_,_,⟨e⟩⟩
  exact (IntervalWitness.of_iso e).tests (basis_regions X)

theorem witness_iff_presentable :
    IntervalWitness A B ↔
      ∃ (Y : Type u) (_ : SigmaFrame Y), Nonempty (Set.Icc A B ≃o SigmaSublocale Y) := by
  refine ⟨fun h => tests_iff_presentable.mp (h.tests (basis_regions X)),?_⟩
  rintro ⟨_,_,⟨e⟩⟩
  exact IntervalWitness.of_iso e

theorem relative_iff_gdelta (fit : IsFitted X) :
    RelativeTests A B ↔ ∃ G : L, IsGDelta G ∧ A = B ⊓ G := by
  constructor
  · rintro ⟨c,k,rfl⟩
    refine ⟨_,?_,rfl⟩
    have g := IsGDelta.iInf (G := c) fun i => gdelta_of_complemented fit (k i)
    rw [iInf_eq_sInf] at g
    exact g
  rintro ⟨G,⟨u,rfl⟩,rfl⟩
  exact ⟨_,fun i => ⟨_,openSub_isCompl_closedSub (u i)⟩,
    congrArg (B ⊓ ·) (iInf_eq_sInf _)⟩

theorem interval_iff_gdelta (fit : IsFitted X) :
    (∃ (Y : Type u) (_ : SigmaFrame Y), Nonempty (Set.Icc A B ≃o SigmaSublocale Y)) ↔
      ∃ G : L, IsGDelta G ∧ A = B ⊓ G :=
  tests_iff_presentable.symm.trans (relative_iff_gdelta fit)

end SigmaSublocale
end
