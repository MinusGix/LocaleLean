/-
Copyright (c) 2026 LocaleLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LocaleLean contributors
-/
import LocaleLean.Integration.LocalExtensions

/-! # Which regions can receive a finite price?

For fixed compatible patch prices, two tests are exact. The supremum
of local prices must be finite. Adding a finite open to the region
must never cover an infinite-price open. When both hold, the supremum
of local prices is attainable.
-/

open scoped ENNReal
open SigmaCompleteLattice
noncomputable section
namespace SigmaValuation
open SigmaSublocale (openSub closedSub openSub_inf openSub_mono openSub_bot openSub_top)
open FiniteLaw
variable {X : Type*} [SigmaFrame X] {μ : SigmaValuation X}
variable {A B : SigmaSublocale X}

/-- Compatibility with giving one region finite price. -/
def FiniteCompatible (μ : SigmaValuation X) (A : SigmaSublocale X) :=
  ∀ x u : X, μ u ≠ ∞ → openSub x ≤ A ⊔ openSub u → μ x ≠ ∞

theorem compatible_of_finite (ρ : Extensions μ) (h : ρ.val A ≠ ∞) : μ.FiniteCompatible A := by
  intro x u f l
  rw [← ρ.property] at f ⊢
  exact ne_top_of_le_ne_top (ENNReal.add_ne_top.mpr ⟨h,f⟩)
    ((ρ.val.mono l).trans (ρ.val.map_sup _ _))

/-- The smallest lower family closed under countable joins containing
the finite opens and the additional region A. -/
def enlarged (μ : SigmaValuation X) (A : SigmaSublocale X) :=
  {B | ∃ C ∈ μ.covered, B ≤ A ⊔ C}

theorem enlarged_lower (μ : SigmaValuation X) (A : SigmaSublocale X) :
    IsLowerSet (μ.enlarged A) := by
  rintro B C l ⟨Z,m,k⟩
  exact ⟨Z,m,l.trans k⟩

theorem enlarged_closed (μ : SigmaValuation X) (A : SigmaSublocale X) :
    Order.CountablyClosed (μ.enlarged A) := by
  intro S sub c
  have g (x : S) : ∃ C ∈ μ.covered, x.val ≤ A ⊔ C := sub x.property
  choose f m l using g
  have : Countable S := c.to_subtype
  refine ⟨_,μ.covered_closed _ (Set.range_subset_iff.mpr m) (Set.countable_range _),
    sSup_le fun x k => ?_⟩
  exact (l ⟨x,k⟩).trans (sup_le_sup_left (le_sSup (Set.mem_range_self _)) _)

theorem enlarged_self (μ : SigmaValuation X) (A : SigmaSublocale X) : A ∈ μ.enlarged A :=
  ⟨_,covered_finite (μ := μ) (u := ⊥) (by simp),le_sup_left⟩

theorem enlarged_sub (μ : SigmaValuation X) (A : SigmaSublocale X) :
    μ.covered ⊆ μ.enlarged A := fun C m => ⟨C,m,le_sup_right⟩

namespace PatchFamily
variable (F : PatchFamily μ)

theorem sum_bound (ρ : Extensions μ) (A) : (ofExtension ρ).sum A ≤ ρ.val A :=
  iSup_le fun _ => ρ.val.mono inf_le_left

theorem sum_le_open (x : X) : F.sum (openSub x) ≤ μ x := by
  rw [F.sum_opens]
  exact iSup_le fun _ => μ.mono inf_le_right

/-- A countably covered open in an obstruction can be reduced to one
finite-price open by intersecting with the open being tested. -/
theorem enlarged_agree (h : μ.FiniteCompatible A) {x : X} (m : openSub x ∈ μ.enlarged A) :
    F.sum (openSub x) = μ x := by
  by_cases f : F.sum (openSub x) = ∞
  · exact le_antisymm (F.sum_le_open _) (by rw [f]; exact le_top)
  obtain ⟨C,c,l⟩ := m
  obtain ⟨u,_,k,b⟩ := covered_seq c
  have sub : openSub (x ⊓ σSup u) ∈ μ.covered :=
    μ.covered_lower (openSub_mono inf_le_right) (covered_join k)
  have t : μ (x ⊓ σSup u) ≠ ∞ := by
    rw [← F.sum_covered sub]
    exact ne_top_of_le_ne_top f (F.sum.mono (openSub_mono inf_le_left))
  apply F.sum_covered
  apply covered_finite
  refine h _ _ t ?_
  rw [openSub_inf]
  calc
    openSub x ≤ openSub x ⊓ (A ⊔ openSub (σSup u)) :=
      le_inf le_rfl (l.trans (sup_le_sup_left b _))
    _ ≤ _ := by rw [inf_sup_left]; exact sup_le_sup_right inf_le_right _

def admit (h : μ.FiniteCompatible A) : Extensions μ where
  val := F.sum.outsideInfinity (μ.enlarged_lower A) (μ.enlarged_closed A)
  property := by
    apply SigmaValuation.ext
    intro x
    change F.sum.outsideInfinity (μ.enlarged_lower A) (μ.enlarged_closed A) (openSub x) = _
    by_cases m : openSub x ∈ μ.enlarged A
    · rw [inside F.sum (μ.enlarged_lower A) (μ.enlarged_closed A) m,F.enlarged_agree h m]
    rw [outside F.sum (μ.enlarged_lower A) (μ.enlarged_closed A) m]
    exact (not_not.mp fun k => m (μ.enlarged_sub _ (covered_finite k))).symm

theorem admit_apply (h : μ.FiniteCompatible A) (l : B ∈ μ.enlarged A) :
    (F.admit h).val B = F.sum B := F.sum.inside (μ.enlarged_lower A) (μ.enlarged_closed A) l

theorem admit_self (h : μ.FiniteCompatible A) : (F.admit h).val A = F.sum A :=
  F.admit_apply h (μ.enlarged_self _)

theorem admit_recovers (h : μ.FiniteCompatible A) (u : μ.Patch) (B) :
    (F.admit h).val (B ⊓ openSub u.val) = F.law u B := by
  rw [F.admit_apply h (μ.enlarged_sub _ (μ.covered_lower inf_le_right
    (covered_finite u.property))),F.sum_cut]

theorem admit_cocontinuous (h : μ.FiniteCompatible A) (k : ∀ u, (F.law u).IsCocontinuous) :
    (F.admit h).val.IsCocontinuousOnFinite :=
  F.sum.outsideInfinity_cocontinuous (μ.enlarged_lower A) (μ.enlarged_closed A)
    (F.sum_cocontinuous k)

def Matches (ρ : Extensions μ) : Prop :=
  ∀ (u : μ.Patch) (B), ρ.val (B ⊓ openSub u.val) = F.law u B

theorem lower_bound {ρ : Extensions μ} (m : F.Matches ρ) (A) : F.sum A ≤ ρ.val A := by
  refine iSup_le fun u => ?_
  exact (m u A).ge.trans (ρ.val.mono inf_le_left)

theorem feasible_iff :
    (∃ ρ : Extensions μ, F.Matches ρ ∧ ρ.val A ≠ ∞) ↔
      μ.FiniteCompatible A ∧ F.sum A ≠ ∞ := by
  refine ⟨fun ⟨ρ,m,k⟩ => ⟨compatible_of_finite ρ k,ne_top_of_le_ne_top k (F.lower_bound m _)⟩,?_⟩
  exact fun ⟨h,f⟩ => ⟨F.admit h,F.admit_recovers h,(F.admit_self h).trans_ne f⟩

end PatchFamily

end SigmaValuation
end
