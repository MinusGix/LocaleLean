/-
Copyright (c) 2026 LocaleLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LocaleLean contributors
-/
import LocaleLean.Integration.BooleanBarrier
import LocaleLean.Integration.IntrinsicCarriers
import LocaleLean.Integration.CommonRandom

/-! # A probability on a pointless Boolean interval is an obstruction

This uses Booleanity of a principal interval in the region order.
It is a priori a different condition from Booleanity of the
σ-frame of opens of the region.
-/

open SigmaSublocale SigmaValuation Random LocaleLean.Integration Order
namespace SigmaValuation
variable {X Y : Type*} [SigmaFrame X] [SigmaFrame Y]
  {μ : SigmaValuation X} {A B : SigmaSublocale X}

/-- Every Boolean interval supporting a probability contains a point. -/
def BooleanIntervalsHavePoints (X : Type*) [SigmaFrame X] : Prop :=
  ∀ A : SigmaSublocale X, ComplementedLattice (Set.Iic A) →
    CarriesProbability A → ∃ P ≤ A, IsAtom P

theorem BooleanIntervalsHavePoints.map (h : BooleanIntervalsHavePoints X)
    (e : SigmaSublocale X ≃o SigmaSublocale Y) : BooleanIntervalsHavePoints Y := by
  intro A c p
  obtain ⟨B,rfl⟩ := e.surjective A
  obtain ⟨P,l,t⟩ := h B (e.Iic B).symm.complementedLattice
    ((CarriesProbability.map_iff e).mp p)
  exact ⟨_,e.monotone l,(e.isAtom_iff _).mpr t⟩

theorem booleanInterval (g : A.IsBoolean) {ν : SigmaValuation A.Quotient}
    (f : IsFaithful ν) : ComplementedLattice (Set.Iic A) := by
  have : ComplementedLattice (SigmaSublocale A.Quotient) := by
    constructor
    intro B
    obtain ⟨v,rfl⟩ := closed_of_boolean_base f.principalIdeals
      ((IsBoolean.iff_quotient _).mp g) B
    exact ⟨_,closedSub_isCompl_openSub v⟩
  exact (comapOrderIso _).complementedLattice

/-- Inside the carrier, a relative summand cannot have zero price. -/
theorem noNullPart_of_boolean_interval [IsFiniteValuation μ] (fit : IsFitted X)
    (b : ComplementedLattice (Set.Iic A)) (e : ran μ ≤ A) : μ.NoNullPart (ran μ) := by
  intro N l z
  obtain ⟨w,k⟩ := b.exists_isCompl ⟨N,l.trans e⟩
  have v : N ⊔ w.val = A := congrArg Subtype.val k.sup_eq_top
  have d : N ⊓ w.val = ⊥ := congrArg Subtype.val k.inf_eq_bot
  have sub := (null_iff_rareAt μ fit N).mp z w.val (e.trans v.ge)
  exact (inf_eq_left.mpr (l.trans sub)).symm.trans d

theorem boolean_witness (fit : IsFitted X) (b : ComplementedLattice (Set.Iic A))
    (q : CarriesProbability A) :
    ∃ μ : SigmaValuation X, IsProbabilityValuation μ ∧ ran μ ≤ A ∧
      ran μ ≠ ⊥ ∧ μ.NoNullPart (ran μ) := by
  obtain ⟨ν,m⟩ := q
  let ρ := ν.map (SigmaSublocale.Quotient.mkHom A)
  have g : IsProbabilityValuation ρ := ⟨m.measure_top⟩
  have l := ran_map_le fit A ν
  refine ⟨ρ,g,l,fun z => ?_,noNullPart_of_boolean_interval fit b l⟩
  have t := ran_measure ρ fit
  rw [z,ρ.outerSub_bot,g.measure_top] at t
  exact zero_ne_one t

theorem null_atom_of_ran_le [IsFiniteValuation μ] (fit : IsFitted X) (e : ran μ ≤ A)
    (a : ∀ P ≤ A, ¬ IsAtom P) {P : SigmaSublocale X} (p : IsAtom P) :
    μ.outerSub P = 0 := by
  have d := (p.le_iff.mp (show ran μ ⊓ P ≤ P from inf_le_right)).resolve_right
    (fun k => a P (k.ge.trans (inf_le_left.trans e)) p)
  rw [← outerSub_ran_inf μ fit,d,μ.outerSub_bot]

end SigmaValuation
