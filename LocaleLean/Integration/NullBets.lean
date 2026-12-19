/-
Copyright (c) 2026 LocaleLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LocaleLean contributors
-/

import LocaleLean.Integration.CoverCost
import LocaleLean.Integration.ExactLaws
import LocaleLean.Integration.L1Random
import LocaleLean.Integration.IntrinsicNull

/-! # A countable betting test for nullity

A nonempty null sublocale can have consistent finite prices. With any
such prices, some countable partition of certainty costs arbitrarily
little. The converse uses the normalized restriction of a positive law.
-/

open scoped ENNReal
namespace LocaleLean.Integration.ClopenPrice
open SigmaValuation SigmaCompleteLattice
open SigmaSublocale (IsFitted)
noncomputable section
variable {X : Type*} [SigmaFrame X]

def ofLaw (ν : SigmaValuation X) [IsProbabilityValuation ν] : ClopenPrice X where
  pay C := ν C.elt
  zero := ν.map_bot
  one := IsProbabilityValuation.measure_top
  split A B := by
    change ν (A.elt ⊓ B.elt) + ν (A.elt ⊓ B.compl) = ν A.elt
    rw [← ν.map_sup_of_Disjoint (B.isCompl'.disjoint.mono
      (inf_le_right : A.elt ⊓ B.elt ≤ B.elt) (inf_le_right : A.elt ⊓ B.compl ≤ B.compl)),
      ← inf_sup_left, B.isCompl'.sup_eq_top, inf_top_eq]

variable (p : ClopenPrice X)

theorem pay_mono : Monotone p.pay := by
  intro A B h
  have e := p.split B A
  rw [inf_eq_right.mpr h] at e
  exact le_self_add.trans_eq e

/-- One test for whether finite quotes extend to a probability law is
that certainty has no countable discount. -/
theorem extension_iff (gen : ClopenGenerated X) :
    (∃ ν : SigmaValuation X, IsProbabilityValuation ν ∧
      ∀ C : Clopen X, ν C.elt = p.pay C) ↔ p.cost ⊤ = 1 := by
  constructor
  · rintro ⟨ν, h, e⟩
    exact le_antisymm p.cost_top (h.measure_top.symm.trans_le
      ((p.greatest gen ν).mpr (fun C => (e C).le) ⊤))
  intro h
  refine ⟨p.valuation gen, ⟨h⟩, fun C => le_antisymm (p.cost_clopen C) ?_⟩
  have a := p.cut ⊤ C
  rw [top_inf_eq, top_inf_eq, h] at a
  have b := p.split ⊤ C
  rw [top_inf_eq, top_inf_eq, p.one] at b
  have c := p.cost_clopen Cᶜ
  have fin : p.pay Cᶜ ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top
    ((p.pay_mono le_top).trans_eq p.one)
  apply (ENNReal.add_le_add_iff_left fin).mp
  rw [add_comm, b, add_comm, ← a]
  exact add_le_add le_rfl c

/-- Disjoint tickets whose countable join pays one throughout the space. -/
def CheapPartitions : Prop :=
  ∀ ε : ℝ≥0∞, 0 < ε → ∃ C : ℕ → Clopen X,
    Pairwise (fun i j => Disjoint (C i).elt (C j).elt) ∧
    σSup (fun i => (C i).elt) = ⊤ ∧ (∑' n, p.pay (C n)) < ε

theorem cheap_iff : p.CheapPartitions ↔ p.cost ⊤ = 0 := by
  constructor
  · intro cheap
    by_contra e
    obtain ⟨C, _, cov, lt⟩ := cheap _ (pos_iff_ne_zero.mpr e)
    exact lt.not_ge (p.cost_le C cov.ge)
  intro e ε pos
  obtain ⟨C, cov, small⟩ := p.cover_lt (e.trans_lt pos)
  let D (i : ℕ) := C i ⊓ (Search.seen C i)ᶜ
  exact ⟨D, Search.first_disjoint C, Search.first_cover C (top_unique cov),
    (tsum_le_tsum fun n => p.pay_mono (show D n ≤ C n from inf_le_left)).trans_lt small⟩

/-- Every finite price list on the sublocale permits arbitrarily
cheap countable partitions exactly when the sublocale is null. -/
theorem null_iff (μ : SigmaValuation X) [IsFiniteValuation μ] (fit : IsFitted X)
    (faith : Random.IsFaithful μ) (gen : ClopenGenerated X) (Z : SigmaSublocale X) :
    μ.outerSub Z = 0 ↔ ∀ q : ClopenPrice Z.Quotient, q.CheapPartitions := by
  constructor
  · intro h q
    exact q.cheap_iff.mpr ((Random.null_iff_no_finite_law μ fit Z faith).mp h
      (q.valuation (gen.quotient Z)) inferInstance)
  intro h
  apply (Random.null_iff_no_probability μ fit Z faith).mpr
  rintro ⟨ν, prob⟩
  let q := ofLaw ν
  have one := (q.extension_iff (gen.quotient Z)).mp ⟨ν, prob, fun _ => rfl⟩
  exact one_ne_zero (one.symm.trans (q.cheap_iff.mp (h q)))

end
end LocaleLean.Integration.ClopenPrice
