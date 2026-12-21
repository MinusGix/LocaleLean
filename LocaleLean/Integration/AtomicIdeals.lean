/-
Copyright (c) 2026 LocaleLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LocaleLean contributors
-/
import LocaleLean.Integration.AtomicZeros
import LocaleLean.Integration.SigmaFiniteZeros

/-! # When does a lower family come from a σ-finite law?

In a coframe where each element is a countable join of atoms, *every*
lower family closed under countable joins is the zero family of a
σ-finite law. Interval reconstruction is possible exactly when there
is a greatest zero region.
-/

open scoped ENNReal
open SigmaCompleteLattice
noncomputable section
namespace SigmaValuation
namespace AtomicPresentation
variable {ι L : Type*} [Order.Coframe L] (p : AtomicPresentation ι L)
variable {s t : Set ι} {A B : L}

open Order.BoundedJoinIdeal

variable {P : Set L} (lower : IsLowerSet P) (closed : Order.CountablyClosed P)
include lower closed

theorem belongs (A : L) : A ∈ P ↔ ∀ i ∈ p.points A, p.pt i ∈ P := by
  refine ⟨fun h _ l => lower l h,fun h => ?_⟩
  obtain ⟨s,c,e⟩ := p.generates A
  have eq : sSup (p.pt '' s) = A := by rw [sSup_image]; exact e
  rw [← eq]
  exact closed _ (by rintro _ ⟨i,m,rfl⟩; exact h i (p.hull_le.mp e.le m)) (c.image p.pt)

theorem closed_points : p.CountablyClosed {i | p.pt i ∈ P} := by
  intro s c l i m
  apply lower (show p.pt i ≤ p.hull s from m)
  rw [hull,← sSup_image]
  exact closed _ (by rintro _ ⟨j,t,rfl⟩; exact l t) (c.image p.pt)

include p in
theorem realize_zeros :
    ∃ ρ : SigmaValuation L, ρ.IsSigmaFiniteValuation ∧ ρ.zeros = P := by
  have h := p.closed_points lower closed
  refine ⟨h.admissible.law,h.realize.1,Set.ext fun A => ?_⟩
  change h.admissible.law A = 0 ↔ _
  rw [h.realize.2,p.belongs lower closed A]
  exact ⟨fun k _ l => k l,fun k i => k i⟩

include p in
theorem injective_iff :
    Function.Injective (fun A : Set.Iic (sSup P) => trace lower A.val) ↔ sSup P ∈ P := by
  constructor
  · intro h
    apply (p.belongs lower closed _).mpr
    intro i l
    by_contra bad
    have e : (⟨p.pt i,l⟩ : Set.Iic (sSup P)) = ⟨⊥,bot_le⟩ := by
      apply h
      apply Subtype.ext
      apply Set.ext
      intro x
      exact ⟨fun k => ((p.atom i).le_iff.mp k).resolve_right
        (fun eq => bad (eq ▸ x.property)) |>.le,fun k => le_trans k bot_le⟩
    exact (p.atom i).ne_bot (congrArg Subtype.val e)
  intro h A B e
  have le (C D : Set.Iic (sSup P)) (eq : trace lower C.val = trace lower D.val) :
      C ≤ D := by
    let x : P := ⟨C.val,lower C.property h⟩
    exact (show x ∈ (trace lower D.val).val by rw [← eq]; exact le_rfl)
  exact le_antisymm (le A B e) (le B A e.symm)

omit lower closed
theorem all_ideals_iff :
    (∀ Q : Set L, IsLowerSet Q → Order.CountablyClosed Q → sSup Q ∈ Q) ↔
    ∀ A : L, Order.HasCountableSubcover A := by
  refine ⟨fun h A S l => ?_,fun h Q low c => ?_⟩
  · exact Order.countableHull_lower S (l.trans (sSup_le_sSup (Order.subset_countableHull S)))
      (h _ (Order.countableHull_lower S) (Order.countableHull_closed S))
  obtain ⟨T,t,k,e⟩ := h (sSup Q) Q le_rfl
  exact low e (c _ t k)

include p in
theorem selection_iff : Order.GeneratedByCountableSubcovers L ↔
    ∀ A : L, Order.HasCountableSubcover A := by
  refine ⟨fun h => all_ideals_iff.mp fun Q l c => (p.injective_iff l c).mp
    (h.separate Q l c),fun h A _ k => k A (h A) le_rfl⟩

/-- Countable tightness for the closure on the point set. -/
def CountablyTight : Prop := ∀ (s : Set ι) (i : ι), p.pt i ≤ p.hull s →
  ∃ t ⊆ s, t.Countable ∧ p.pt i ≤ p.hull t

theorem tight_iff : p.CountablyTight ↔ ∀ A : L, Order.HasCountableSubcover A := by
  refine ⟨fun h => all_ideals_iff.mp ?_,fun h s i l => ?_⟩
  · intro Q low c
    let Z := {i | p.pt i ∈ Q}
    have b : sSup Q ≤ p.hull Z := by
      refine sSup_le fun A m => ?_
      rw [← p.hull_points A]
      exact p.hull_le.mpr fun i l => p.subset (show i ∈ Z from low l m)
    apply (p.belongs low c _).mpr
    intro i k
    obtain ⟨t,d,ct,e⟩ := h Z i ((show p.pt i ≤ sSup Q from k).trans b)
    exact p.closed_points low c t ct d e
  · rw [hull,← sSup_image] at l
    obtain ⟨U,u,c,k⟩ := h _ _ l
    refine ⟨p.pt ⁻¹' U,?_,c.preimage p.inj,?_⟩
    · intro j m
      obtain ⟨x,t,e⟩ := u m
      exact p.inj e ▸ t
    exact k.trans (sSup_le fun x m => by
      obtain ⟨y,_,rfl⟩ := u m
      exact p.subset m)

end AtomicPresentation

namespace AtomicPresentation
open Order Order.BoundedJoinIdeal
variable {ι X : Type*} [SigmaFrame X] (p : AtomicPresentation ι (SigmaSublocale X))
variable {P : Set (SigmaSublocale X)} (lower : IsLowerSet P) (closed : Order.CountablyClosed P)
include p lower closed

theorem test_iff : CountableMeetsAt (⊥ : BoundedJoinIdeal P) ↔ sSup P ∈ P := by
  obtain ⟨ρ,fin,e⟩ := p.realize_zeros lower closed
  subst P
  change ρ.ZeroTest ↔ _
  refine ⟨fun h => (p.injective_iff ρ.zeros_lower ρ.zeros_closed).mp
    (ρ.sigmaZeroInterval h).injective,fun h => ρ.sigma_zero_iff_bounded.mpr ?_⟩
  intro I _
  exact ρ.zeros_lower (sSup_le (by rintro _ ⟨x,_,rfl⟩; exact le_sSup x.property)) h

omit lower closed in
theorem all_tests_iff :
    (∀ ρ : SigmaValuation (SigmaSublocale X), ρ.IsSigmaFiniteValuation → ρ.ZeroTest) ↔
      p.CountablyTight := by
  rw [p.tight_iff,← all_ideals_iff]
  constructor
  · intro h Q low c
    obtain ⟨ρ,f,rfl⟩ := p.realize_zeros low c
    exact (p.test_iff low c).mp (h ρ f)
  exact fun h ρ _ => (p.test_iff ρ.zeros_lower ρ.zeros_closed).mpr
    (h _ ρ.zeros_lower ρ.zeros_closed)

end AtomicPresentation
end SigmaValuation
end
