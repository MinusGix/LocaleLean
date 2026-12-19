/-
Copyright (c) 2026 LocaleLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LocaleLean contributors
-/
import LocaleLean.Integration.InteriorRepresentation

/-! # How much of an event can be certified?

Two alternative ways of remembering the entire interior are its boundary
on each event and the mass of its interior on each event. More reports
give smaller boundaries and larger certified masses.
-/

namespace LocaleLean.Integration.Conditioning.ObservationInterior
open SigmaValuation
noncomputable section
universe u
variable {B : Type u} [SigmaFrame B] (I J : ObservationInterior B)
  {ν : SigmaValuation B}

theorem box_le_iff_fixed : I.box ≤ J.box ↔ ∀ A, I.box A = A → J.box A = A := by
  constructor
  · exact fun h A ha => le_antisymm (J.le A) (ha.ge.trans (h A))
  exact fun h A => J.greatest (h _ (I.idem A)) (I.le A)

/-- The mass of what can be certified about each event determines the entire
operator once the faithful ambient law is known. -/
theorem box_le_iff_mass (hν : Random.IsFaithful ν) :
    I.box ≤ J.box ↔ ∀ A, ν (I.box A) ≤ ν (J.box A) := by
  refine ⟨fun h A => ν.mono (h A), fun h => (I.box_le_iff_fixed J).mpr ?_⟩
  intro A ha
  exact hν _ _ (J.le A) (le_antisymm (ν.mono (J.le A)) (by simpa only [ha] using h A))

theorem box_eq_iff_mass (hν : Random.IsFaithful ν) :
    I.box = J.box ↔ ∀ A, ν (I.box A) = ν (J.box A) := by
  refine ⟨fun e A => by rw [e], fun e => le_antisymm ?_ ?_⟩
  · exact (I.box_le_iff_mass J hν).mpr fun A => (e A).le
  · exact (J.box_le_iff_mass I hν).mpr fun A => (e A).ge

section Boolean
variable [ComplementedLattice B]

local instance : BooleanAlgebra B := DistribLattice.booleanAlgebraOfComplemented _

/-- The region on which neither answer is certified. -/
def boundary (A : B) : B := (I.box A ⊔ I.box Aᶜ)ᶜ

@[simp] theorem boundary_compl (A : B) : I.boundary Aᶜ = I.boundary A := by
  rw [boundary, compl_compl, sup_comm, boundary]

theorem box_of_boundary (A : B) : A ⊓ (I.boundary A)ᶜ = I.box A := by
  rw [boundary, compl_compl, inf_sup_left, inf_eq_right.mpr (I.le A)]
  have h : A ⊓ I.box Aᶜ ≤ ⊥ := (inf_le_inf_left A (I.le Aᶜ)).trans inf_compl_eq_bot.le
  rw [bot_unique h, sup_bot_eq]

theorem box_le_iff_boundary : I.box ≤ J.box ↔ J.boundary ≤ I.boundary := by
  constructor
  · exact fun h A => compl_le_compl (sup_le_sup (h A) (h Aᶜ))
  intro h A
  rw [← I.box_of_boundary A, ← J.box_of_boundary A]
  exact inf_le_inf_left A (compl_le_compl (h A))

theorem boundary_eq_bot_iff (A : B) :
    I.boundary A = ⊥ ↔ I.box A = A ∧ I.box Aᶜ = Aᶜ := by
  constructor
  · intro h
    exact ⟨by rw [← I.box_of_boundary A, h, compl_bot, inf_top_eq],
      by rw [← I.box_of_boundary Aᶜ, I.boundary_compl, h, compl_bot, inf_top_eq]⟩
  rintro ⟨ha, hc⟩
  rw [boundary, ha, hc, sup_compl_eq_top, compl_top]

end Boolean
end
end LocaleLean.Integration.Conditioning.ObservationInterior
