/-
Copyright (c) 2026 LocaleLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LocaleLean contributors
-/
import LocaleLean.Integration.BooleanIntervals

/-! # Exactly when positive atoms are the only local obstruction

The test quantifies over Boolean principal intervals of the abstract
region order. It works simultaneously for all σ-valuations and all
regions. For necessity it suffices to check probabilities on the whole
logic having zero price at every point.
-/

open SigmaSublocale SigmaValuation Random LocaleLean.Integration Order
namespace SigmaValuation
variable {X Y : Type*} [SigmaFrame X] [SigmaFrame Y]
  {μ : SigmaValuation X} {A B : SigmaSublocale X}
open BoundedJoinIdeal

theorem NoNullPart.carries (fit : IsFitted X) (h : μ.NoNullPart A)
    (n : A ≠ ⊥) (u : μ.FiniteOpenCover A) : CarriesProbability A := by
  obtain ⟨v,f,l⟩ := u
  obtain ⟨ν,t,q⟩ := μ.finite_on_cover v f
  have k : ν.NoNullPart A := fun N e z => h _ e ((q N (e.trans l)).mp z)
  obtain ⟨ρ,r,_⟩ := k.probability fit n
  exact ⟨ρ,r⟩

namespace BooleanIntervalsHavePoints
variable (h : BooleanIntervalsHavePoints X) (fit : IsFitted X)
include fit

/-- One can equivalently test internal Booleanity of the observable quotient. -/
theorem iff_internal :
    BooleanIntervalsHavePoints X ↔
      ∀ A : SigmaSublocale X, A.IsBoolean → CarriesProbability A → ∃ P ≤ A, IsAtom P := by
  constructor
  · rintro k A b ⟨ν,t⟩
    let ρ := ν.map (SigmaSublocale.Quotient.mkHom A)
    have g : IsProbabilityValuation ρ := ⟨t.measure_top⟩
    have l : ran ρ ≤ A := ran_map_le fit A ν
    obtain ⟨P,e,p⟩ := k (ran ρ)
      (booleanInterval (b.mono l) (quotientValuation_faithful ρ fit))
      ⟨quotientValuation ρ fit,inferInstance⟩
    exact ⟨P,e.trans l,p⟩
  intro k A b q
  obtain ⟨ρ,t,l,n,u⟩ := boolean_witness fit b q
  obtain ⟨B,e,m,r⟩ := u.boolean_piece fit n
  obtain ⟨ν,g,_⟩ := (u.mono e).probability fit m
  obtain ⟨P,s,p⟩ := k B r ⟨ν,g⟩
  exact ⟨P,s.trans (e.trans l),p⟩

include h

theorem local_iff :
    μ.DetectsBelow A ↔ μ.FiniteOpenCover A ∧ ∀ P ≤ A, IsAtom P → μ.outerSub P = 0 := by
  refine ⟨fun d => ⟨d.finite_cover,d.atoms⟩,fun ⟨u,a⟩ =>
    (detectsBelow_iff_boolean fit).mpr ⟨u,fun B l b k => ?_⟩⟩
  by_contra n
  obtain ⟨v,f,t⟩ := u
  obtain ⟨P,e,p⟩ := (iff_internal fit).mp h B b (k.carries fit n ⟨v,f,l.trans t⟩)
  exact p.ne_bot (k _ e (a P (e.trans l) p))

theorem trace_iff :
    Set.InjOn (trace μ.nullPieces_lower) (Set.Iic A) ↔
      μ.FiniteOpenCover A ∧ ∀ P ≤ A, IsAtom P → μ.outerSub P = 0 :=
  (Iff.intro detectsBelow_of_inj (fun d => d.inj fit)).trans (h.local_iff fit)

theorem detects_iff :
    μ.NullDetects ↔ μ.IsSigmaFiniteValuation ∧ ∀ P, IsAtom P → μ.outerSub P = 0 := by
  rw [← detectsBelow_top,h.local_iff fit,finiteOpenCover_top]
  simp

theorem bijective_iff :
    Function.Bijective (trace μ.nullPieces_lower) ↔
      μ.CompletionTest ∧ μ.IsSigmaFiniteValuation ∧ ∀ P, IsAtom P → μ.outerSub P = 0 := by
  rw [μ.trace_bijective_iff fit,h.detects_iff fit]

omit h in
theorem iff_probabilities :
    BooleanIntervalsHavePoints X ↔
      ∀ μ : SigmaValuation X, IsProbabilityValuation μ →
        (∀ P, IsAtom P → μ.outerSub P = 0) → μ.NullDetects := by
  refine ⟨fun k _ _ a => (k.detects_iff fit).mpr ⟨inferInstance,a⟩,?_⟩
  intro test A b q
  by_contra! a
  obtain ⟨ρ,t,e,n,l⟩ := boolean_witness fit b q
  have d := test ρ t fun _ p => null_atom_of_ran_le fit e a p
  exact n ((detectsBelow_top.mpr d).exclude le_top l)

end BooleanIntervalsHavePoints
end SigmaValuation
