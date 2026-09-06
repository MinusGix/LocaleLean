/-
Copyright (c) 2026 LocaleLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LocaleLean contributors
-/
import LocaleLean.Measure.QuotientValuation
import LocaleLean.Random

/-! # The valuation on the random quotient

For a finite valuation on a fitted σ-frame, the random congruence identifies
opens with the same measure. The valuation therefore descends to the quotient,
retaining its mass and becoming faithful. No spatial points are used.
-/
universe u
namespace Random
open SigmaValuation SigmaSublocale
variable {α : Type u} [SigmaFrame α] (μ : SigmaValuation α) [IsFiniteValuation μ]

/-- The random congruence preserves the value of the original valuation. -/
theorem measure_eq_of_ran_rel (hfit : SigmaSublocale.IsFitted α) {a b : α}
    (h : (ran μ).rel a b) : μ a = μ b := by
  obtain ⟨ha, hb⟩ := (ran_rel_iff μ hfit a b).mp h
  exact ha.trans hb.symm

/-- The unique compatible valuation on the σ-frame presented by the random quotient. -/
noncomputable def quotientValuation (hfit : SigmaSublocale.IsFitted α) :
    SigmaValuation (ran μ).Quotient :=
  μ.descend (ran μ) (fun _ _ h => measure_eq_of_ran_rel μ hfit h)

@[simp] theorem quotientValuation_mk (hfit : SigmaSublocale.IsFitted α) (a : α) :
    quotientValuation μ hfit (SigmaSublocale.Quotient.mk (ran μ) a) = μ a := rfl

@[simp] theorem quotientValuation_mkHom (hfit : SigmaSublocale.IsFitted α) (a : α) :
    quotientValuation μ hfit (SigmaSublocale.Quotient.mkHom (ran μ) a) = μ a := rfl

@[simp] theorem quotientValuation_top (hfit : SigmaSublocale.IsFitted α) :
    quotientValuation μ hfit ⊤ = μ ⊤ := rfl

instance quotientValuation_isFinite (hfit : SigmaSublocale.IsFitted α) :
    IsFiniteValuation (quotientValuation μ hfit) :=
  inferInstanceAs (IsFiniteValuation (μ.descend (ran μ) _))

instance quotientValuation_isProbability [IsProbabilityValuation μ]
    (hfit : SigmaSublocale.IsFitted α) : IsProbabilityValuation (quotientValuation μ hfit) :=
  inferInstanceAs (IsProbabilityValuation (μ.descend (ran μ) _))

theorem quotientValuation_unique (hfit : SigmaSublocale.IsFitted α)
    (ν : SigmaValuation (ran μ).Quotient)
    (hν : ∀ a, ν (SigmaSublocale.Quotient.mk (ran μ) a) = μ a) :
    ν = quotientValuation μ hfit :=
  μ.descend_unique (ran μ) _ ν hν

/-- On comparable quotient opens, equality of measure implies equality of opens. -/
theorem quotientValuation_faithful (hfit : SigmaSublocale.IsFitted α) :
    IsFaithful (quotientValuation μ hfit) := by
  intro p q
  refine _root_.Quotient.inductionOn₂ p q ?_
  intro a b hab hμ
  change μ a = μ b at hμ
  have hi : μ (a ⊓ b) = μ a :=
    measure_eq_of_ran_rel μ hfit (SigmaSublocale.Quotient.mk_le_mk.mp hab)
  apply SigmaSublocale.Quotient.mk_eq_mk.mpr
  exact (ran_rel_iff μ hfit a b).mpr ⟨hi.symm, hμ.symm.trans hi.symm⟩

/-- The only null element of the random quotient is bottom. -/
theorem quotientValuation_eq_zero_iff (hfit : SigmaSublocale.IsFitted α)
    (a : (ran μ).Quotient) : quotientValuation μ hfit a = 0 ↔ a = ⊥ := by
  constructor
  · intro ha
    exact (quotientValuation_faithful μ hfit _ _ bot_le
      ((quotientValuation μ hfit).map_bot.trans ha.symm)).symm
  · rintro rfl
    exact (quotientValuation μ hfit).map_bot

/-- Positive original mass prevents the random quotient from collapsing. -/
theorem quotient_nontrivial (hfit : SigmaSublocale.IsFitted α) (hμ : μ ⊤ ≠ 0) :
    Nontrivial (ran μ).Quotient := by
  apply nontrivial_of_ne (⊥ : (ran μ).Quotient) ⊤
  intro h
  have he := congrArg (quotientValuation μ hfit) h
  rw [(quotientValuation μ hfit).map_bot, quotientValuation_top] at he
  exact hμ he.symm

end Random
