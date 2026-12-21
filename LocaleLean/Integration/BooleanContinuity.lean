/-
Copyright (c) 2026 LocaleLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LocaleLean contributors
-/
import LocaleLean.Integration.BooleanPrice

/-! # A countable test for Boolean prices to define a σ-valuation

Only increasing sequences of constructible tests need to be checked.
An approximate common upper bound must also be constructible. Neither
the input tests nor the conclusion of this criterion require a law
on arbitrary regions.
-/

open scoped ENNReal
open SigmaCompleteLattice
noncomputable section
namespace SigmaValuation.FiniteLaw
open SigmaSublocale (openSub closedSub Constructible)
variable {X : Type*} [SigmaFrame X]

variable {A B : SigmaSublocale X} {μ ν : FiniteLaw X}

/-- Constructible upper bounds arbitrarily close to the supremum
of the costs of an increasing sequence of constructible tests. -/
def BooleanContinuity (μ : FiniteLaw X) : Prop :=
  ∀ c : ℕ → SigmaSublocale X, Monotone c → (∀ i, Constructible (c i)) →
    ∀ r : ℝ≥0∞, (⨆ n, μ.price (c n)) < r →
      ∃ C, Constructible C ∧ (∀ n, c n ≤ C) ∧ μ.price C < r

theorem boolean_iff_tests (μ : FiniteLaw X) : μ.BooleanContinuity ↔
    ∀ c : ℕ → SigmaSublocale X, Monotone c → (∀ i, Constructible (c i)) →
      μ.price (σSup c) = ⨆ n, μ.price (c n) := by
  constructor
  · intro h c mc t
    refine le_antisymm ?_ (_root_.iSup_le fun n => μ.price_mono (le_σSup c n))
    by_contra! lt
    obtain ⟨C,_,b,l⟩ := h c mc t _ lt
    exact l.not_ge (μ.price_mono (σSup_le _ _ b))
  intro h c mc t r l
  rw [← h c mc t] at l
  obtain ⟨C,b,le,p⟩ := μ.price_approx l
  exact ⟨C,b,fun n => (le_σSup c n).trans le,p⟩

private theorem partial_constructible {c : ℕ → SigmaSublocale X}
    (h : ∀ i, Constructible (c i)) (n : ℕ) : Constructible (partialSup c n) := by
  induction n with
  | zero => rw [partialSup_zero]; exact SigmaSublocale.Constructible.bot
  | succ n ih => rw [partialSup_succ]; exact (h n).sup ih

/-- Adjoining a neighborhood to a region which already contains
the approximated piece costs at most the excess of that neighborhood. -/
theorem adjoin (μ : FiniteLaw X) {a b c : SigmaSublocale X} {δ : ℝ≥0∞}
    (ab : a ≤ b) (ac : a ≤ c) (l : μ.price c ≤ μ.price a + δ) :
    μ.price (b ⊔ c) ≤ μ.price b + δ := by
  apply (ENNReal.add_le_add_iff_right (μ.price_ne_top a)).mp
  refine (add_le_add_right (μ.price_mono (le_inf ab ac)) _).trans ?_
  rw [← μ.price_modular,add_right_comm,add_assoc]
  exact add_le_add_right l _

private theorem union_estimate (μ : FiniteLaw X) {c a : ℕ → SigmaSublocale X} {δ : ℕ → ℝ≥0∞}
    (le : ∀ i, a i ≤ c i) (p : ∀ i, μ.price (c i) ≤ μ.price (a i) + δ i)
    (b : SigmaSublocale X) (n : ℕ) (h : ∀ i < n, a i ≤ b) :
    μ.price (b ⊔ partialSup c n) ≤ μ.price b + ∑ i ∈ Finset.range n, δ i := by
  induction n with
  | zero => simp
  | succ n ih =>
    have m := μ.adjoin ((h n n.lt_succ_self).trans
      (le_sup_left : b ≤ b ⊔ partialSup c n)) (le n) (p n)
    rw [partialSup_succ,sup_left_comm b,sup_comm (c n),Finset.sum_range_succ,← add_assoc]
    exact m.trans (add_le_add_left (ih fun i hi => h i (Nat.lt_succ_of_lt hi)) _)

/-- The only approximation step. Summably small excesses survive
all the finite unions, without an infinite distributivity assumption. -/
theorem BooleanContinuity.continuous (h : μ.BooleanContinuity) {a : ℕ → SigmaSublocale X}
    (ma : Monotone a) : μ.price (σSup a) = ⨆ i, μ.price (a i) := by
  refine le_antisymm ?_ (_root_.iSup_le fun i => μ.price_mono (le_σSup a i))
  by_contra! lt
  obtain ⟨δ,pos,sum⟩ := ENNReal.exists_pos_sum_of_countable'
    (ne_of_gt (tsub_pos_of_lt lt)) ℕ
  have get (i : ℕ) : ∃ C, Constructible C ∧ a i ≤ C ∧ μ.price C < μ.price (a i) + δ i :=
    μ.price_approx (ENNReal.lt_add_right (μ.price_ne_top _) (pos i).ne')
  choose c t l p using get
  have le : σSup a ≤ σSup (partialSup c) := by
    rw [← σSup_eq_σSup_partialSup]
    exact σSup_le _ _ fun i => (l i).trans (le_σSup c i)
  have step := (boolean_iff_tests μ).mp h _ (partialSup_mono c) (partial_constructible t)
  have bound : μ.price (σSup a) ≤ (⨆ i, μ.price (a i)) + ∑' i, δ i := by
    refine (μ.price_mono le).trans (step.le.trans (_root_.iSup_le fun n => ?_))
    exact (μ.price_mono (le_sup_right : partialSup c n ≤ a n ⊔ partialSup c n)).trans
      ((μ.union_estimate l (fun i => (p i).le) (a n) n (fun i hi => ma hi.le)).trans
        (add_le_add (_root_.le_iSup (fun i => μ.price (a i)) n) (sum_le_tsum _)))
  exact sum.not_ge (tsub_le_iff_right.mpr (by rw [add_comm]; exact bound))


def BooleanContinuity.extension (h : μ.BooleanContinuity) :
    SigmaValuation (SigmaSublocale X) where
  toFun := μ.price
  map_bot' := μ.price_bot
  monotone' := μ.price_mono
  modular' := μ.price_modular
  σcontinuous' := fun _ => h.continuous

namespace BooleanContinuity

variable (h : μ.BooleanContinuity)

theorem apply (A : SigmaSublocale X) : h.extension A = μ.price A := rfl

instance : h.extension.IsFiniteValuation := ⟨μ.price_ne_top _⟩

theorem on_opens : h.extension.onOpens = μ.val := SigmaValuation.ext μ.price_open

theorem cocontinuous : h.extension.IsCocontinuous := μ.price_cocontinuous

theorem stable : h.extension.StablySigmaContinuous :=
  h.extension.stablySigmaContinuous_of_finite

end BooleanContinuity

/-- Even the mere existence of a σ-valuation with these prices forces
the countable test. When the test holds, cocontinuity follows too. -/
theorem boolean_iff_valuation (μ : FiniteLaw X) : μ.BooleanContinuity ↔
    ∃ ρ : SigmaValuation (SigmaSublocale X), ∀ Z, ρ Z = μ.price Z := by
  refine ⟨fun h => ⟨h.extension,h.apply⟩,?_⟩
  rintro ⟨ρ,eq⟩
  apply (boolean_iff_tests μ).mpr
  intro c mc _
  simpa only [eq] using ρ.σcontinuous mc

end SigmaValuation.FiniteLaw
end
