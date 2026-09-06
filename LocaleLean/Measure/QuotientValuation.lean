/-
Copyright (c) 2026 LocaleLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LocaleLean contributors
-/
import LocaleLean.Measure.SigmaValuation
import LocaleLean.SigmaFrame.Quotient

/-! # Descending valuations through σ-frame quotients

A valuation descends exactly when it gives equal values to congruent elements.
For countable continuity we lift an increasing quotient sequence to an increasing
sequence of representatives by taking finite joins. Arbitrary representatives
need not themselves be increasing.
-/
universe u
namespace SigmaValuation
open SigmaCompleteLattice
variable {α : Type u} [SigmaFrame α]

private theorem exists_monotone_representatives (Y : SigmaSublocale α)
    (f : ℕ → Y.Quotient) (hf : Monotone f) :
    ∃ g : ℕ → α, Monotone g ∧ ∀ n, SigmaSublocale.Quotient.mk Y (g n) = f n := by
  let a : ℕ → α := fun n => (f n).out
  have ha (n : ℕ) : SigmaSublocale.Quotient.mk Y (a n) = f n := _root_.Quotient.out_eq _
  refine ⟨fun n => partialSup a (n + 1),
    fun _ _ h => partialSup_mono a (Nat.add_le_add_right h 1), ?_⟩
  intro n
  induction n with
  | zero => simp only [partialSup_succ, partialSup_zero, sup_bot_eq, ha]
  | succ n ih =>
    dsimp only at ih ⊢
    rw [partialSup_succ, ← SigmaSublocale.Quotient.mk_sup, ha, ih]
    exact sup_eq_left.mpr (hf (Nat.le_succ n))

/-- Descend a valuation that is constant on the quotient's congruence classes. -/
noncomputable def descend (μ : SigmaValuation α) (Y : SigmaSublocale α)
    (hμ : ∀ a b, Y.rel a b → μ a = μ b) : SigmaValuation Y.Quotient where
  toFun := _root_.Quotient.lift μ hμ
  map_bot' := μ.map_bot
  monotone' := by
    intro p q
    refine _root_.Quotient.inductionOn₂ p q ?_
    intro a b h
    change μ a ≤ μ b
    rw [← hμ (a ⊓ b) a (SigmaSublocale.Quotient.mk_le_mk.mp h)]
    exact μ.mono inf_le_right
  modular' := by
    intro p q
    refine _root_.Quotient.inductionOn₂ p q ?_
    intro a b
    exact μ.modular a b
  σcontinuous' := by
    intro f hf
    obtain ⟨g, hg, he⟩ := exists_monotone_representatives Y f hf
    have hfun : f = fun n => SigmaSublocale.Quotient.mk Y (g n) := funext fun n => (he n).symm
    rw [hfun, ← SigmaSublocale.Quotient.mk_σSup]
    exact μ.σcontinuous hg

@[simp] theorem descend_mk (μ : SigmaValuation α) (Y : SigmaSublocale α)
    (hμ : ∀ a b, Y.rel a b → μ a = μ b) (a : α) :
    descend μ Y hμ (SigmaSublocale.Quotient.mk Y a) = μ a := rfl

/-- Descent is uniquely determined by preservation on representatives. -/
theorem descend_unique (μ : SigmaValuation α) (Y : SigmaSublocale α)
    (hμ : ∀ a b, Y.rel a b → μ a = μ b) (ν : SigmaValuation Y.Quotient)
    (hν : ∀ a, ν (SigmaSublocale.Quotient.mk Y a) = μ a) : ν = descend μ Y hμ := by
  ext q
  refine _root_.Quotient.inductionOn q ?_
  intro a
  exact hν a

/-- Constancy on congruence classes is both necessary and sufficient for descent. -/
theorem exists_descend_iff (μ : SigmaValuation α) (Y : SigmaSublocale α) :
    (∃ ν : SigmaValuation Y.Quotient, ∀ a, ν (SigmaSublocale.Quotient.mk Y a) = μ a) ↔
      ∀ a b, Y.rel a b → μ a = μ b := by
  constructor
  · rintro ⟨ν, hν⟩ a b hab
    rw [← hν a, ← hν b, SigmaSublocale.Quotient.mk_eq_mk.mpr hab]
  · intro h
    exact ⟨descend μ Y h, descend_mk μ Y h⟩

@[simp] theorem descend_top (μ : SigmaValuation α) (Y : SigmaSublocale α)
    (hμ : ∀ a b, Y.rel a b → μ a = μ b) : descend μ Y hμ ⊤ = μ ⊤ := rfl

instance descend_isFinite (μ : SigmaValuation α) [IsFiniteValuation μ]
    (Y : SigmaSublocale α) (hμ : ∀ a b, Y.rel a b → μ a = μ b) :
    IsFiniteValuation (descend μ Y hμ) := ⟨IsFiniteValuation.measure_top_lt_top (μ := μ)⟩

instance descend_isProbability (μ : SigmaValuation α) [IsProbabilityValuation μ]
    (Y : SigmaSublocale α) (hμ : ∀ a b, Y.rel a b → μ a = μ b) :
    IsProbabilityValuation (descend μ Y hμ) := ⟨IsProbabilityValuation.measure_top (μ := μ)⟩

end SigmaValuation
