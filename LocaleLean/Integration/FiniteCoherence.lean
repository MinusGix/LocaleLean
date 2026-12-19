/-
Copyright (c) 2026 LocaleLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LocaleLean contributors
-/

import LocaleLean.Integration.NullBets
import LocaleLean.Integration.LimitBets
import LocaleLean.Integration.BooleanChoices

/-! # Which countable portfolios defeat finite prices?

A normalized finite price can respect any countable list of covers
fixed in advance. On a nonempty null sublocale, some other partition
must still defeat that very price. Binary prices make the contrast exact.
-/

open scoped ENNReal
namespace LocaleLean.Integration.ClopenPrice
open SigmaValuation SigmaCompleteLattice
open SigmaSublocale (IsFitted)
noncomputable section
variable {X : Type*} [SigmaFrame X]

def Binary (p : ClopenPrice X) : Prop := ∀ C, p.pay C = 0 ∨ p.pay C = 1

/-- Extend an arbitrary descending sequence of nonempty clopens
to consistent yes-or-no prices by the maximal ideal theorem. -/
theorem extend {C : ℕ → Clopen X} (h : Antitone C) (ne : ∀ n, (C n).elt ≠ ⊥) :
    ∃ p : ClopenPrice X, p.Binary ∧ ∀ n, p.pay (C n) = 1 := by
  classical
  obtain ⟨J, prime, sub⟩ := prime_avoiding h (fun n e => ne n (congrArg Clopen.elt e))
  have out := prime.toIsProper.top_notMem
  let f (A) : ℝ≥0∞ := if A ∈ J then 0 else 1
  have s (A B) : f (A ⊓ B) + f (A ⊓ Bᶜ) = f A := by
    by_cases ha : A ∈ J
    · have z : A ⊓ B ∈ J := J.lower inf_le_left ha
      have w : A ⊓ Bᶜ ∈ J := J.lower inf_le_left ha
      simp [f, ha, z, w]
    rcases prime.mem_or_compl_mem (x := B) with b | b
    · have d : A ⊓ Bᶜ ∉ J := fun e => ha (by
        have z := Order.Ideal.sup_mem (J.lower (inf_le_right (a := A)) b) e
        rwa [← inf_sup_left, sup_compl_eq_top, inf_top_eq] at z)
      have z : A ⊓ B ∈ J := J.lower inf_le_right b
      simp [f, ha, d, z]
    · have d : A ⊓ B ∉ J := fun e => ha (by
        have z := Order.Ideal.sup_mem e (J.lower (inf_le_right (a := A)) b)
        rwa [← inf_sup_left, sup_compl_eq_top, inf_top_eq] at z)
      have z : A ⊓ Bᶜ ∈ J := J.lower inf_le_right b
      simp [f, ha, d, z]
  let p : ClopenPrice X := ⟨f, by simp [f, J.bot_mem], by simp [f, out], s⟩
  refine ⟨p, fun A => ?_, fun n => ?_⟩
  · change f A = 0 ∨ f A = 1
    unfold f
    split <;> simp
  · have nn : C n ∉ J := fun e => out (by
      have a := Order.Ideal.sup_mem e (sub n)
      rwa [sup_compl_eq_top] at a)
    exact ite_eq_right nn

/-- A price can pass all the preassigned countable covers at once.
One ticket in each has full price. -/
theorem pass_from (B : Clopen X) (ne : B.elt ≠ ⊥) (D : ℕ → ℕ → Clopen X)
    (covers : ∀ i, σSup (fun j => (D i j).elt) = ⊤) :
    ∃ p : ClopenPrice X, p.Binary ∧ p.pay B = 1 ∧ ∀ i, ∃ j, p.pay (D i j) = 1 := by
  let T := {A : Clopen X // A.elt ≠ ⊥}
  have hit (i : ℕ) (A : T) : ∃ j, (A.val ⊓ D i j).elt ≠ ⊥ := by
    by_contra! bad
    apply A.property
    have e : A.val.elt ⊓ σSup (fun j => (D i j).elt) = ⊥ := by
      rw [SigmaFrame.inf_σSup_eq]
      exact bot_unique (σSup_le _ _ fun j => (bad j).le)
    rwa [covers, inf_top_eq] at e
  choose j ok using hit
  let C : ℕ → T := Nat.rec ⟨B, ne⟩ (fun i A => ⟨_, ok i A⟩)
  have anti : Antitone (fun i => (C i).val) :=
    antitone_nat_of_succ_le fun i => inf_le_left
  obtain ⟨p, bin, one⟩ := extend anti (fun i => (C i).property)
  refine ⟨p, bin, one 0, fun i => ⟨j i (C i), le_antisymm ((p.pay_mono le_top).trans_eq p.one) ?_⟩⟩
  exact (one (i+1)).symm.trans_le (p.pay_mono inf_le_right)

theorem pass [Nontrivial X] (D : ℕ → ℕ → Clopen X)
    (covers : ∀ i, σSup (fun j => (D i j).elt) = ⊤) :
    ∃ p : ClopenPrice X, p.Binary ∧ ∀ i, ∃ j, p.pay (D i j) = 1 := by
  obtain ⟨p, bin, _, ok⟩ := pass_from ⊤ top_ne_bot D covers
  exact ⟨p, bin, ok⟩

theorem nontrivial {Z : SigmaSublocale X} (ne : Z ≠ ⊥) : Nontrivial Z.Quotient := by
  apply nontrivial_of_ne (⊥ : Z.Quotient) ⊤
  intro e
  have rel (U : X) : Z.rel ⊥ U := by
    apply SigmaSublocale.Quotient.mk_eq_mk.mp
    exact le_antisymm bot_le (le_top.trans_eq e.symm)
  exact ne (bot_unique fun U V _ => Z.trans (Z.symm (rel U)) (rel V))

/-- Every announced countable list is passed. Another countable
partition of certainty is priced at exactly zero on every ticket. -/
theorem pass_and_fail (μ : SigmaValuation X) [IsFiniteValuation μ] (fit : IsFitted X)
    (faith : Random.IsFaithful μ) (gen : ClopenGenerated X) (Z : SigmaSublocale X)
    (ne : Z ≠ ⊥) (null : μ.outerSub Z = 0)
    (D : ℕ → ℕ → Clopen Z.Quotient) (covers : ∀ i, σSup (fun j => (D i j).elt) = ⊤) :
    ∃ p : ClopenPrice Z.Quotient, p.Binary ∧ (∀ i, ∃ j, p.pay (D i j) = 1) ∧
      ∃ C : ℕ → Clopen Z.Quotient, Pairwise (fun i j => Disjoint (C i).elt (C j).elt) ∧
        σSup (fun i => (C i).elt) = ⊤ ∧ ∀ i, p.pay (C i) = 0 := by
  have := nontrivial ne
  obtain ⟨p, bin, ok⟩ := pass D covers
  obtain ⟨C, dis, cov, cheap⟩ := (null_iff μ fit faith gen Z).mp null p 1 zero_lt_one
  refine ⟨p, bin, ok, C, dis, cov, fun i => (bin _).resolve_right ?_⟩
  exact ((le_tsum (fun i => p.pay (C i)) i).trans_lt cheap).ne

end
end LocaleLean.Integration.ClopenPrice

namespace CantorSpace.RareBlocks
open LocaleLean.Integration SigmaCompleteLattice SigmaSublocale
noncomputable section

/-- Every classical stream has a finite price assignment agreeing
with all its bits, on the very same dense null part. -/
theorem binary_stream (x : ℕ → Bool) :
    ∃ p : ClopenPrice (infiniteLocus average).Quotient, p.Binary ∧
      ∀ n, p.pay (((prefixCylinder fun i : Fin n => x i).map randomMap).map
        (SigmaSublocale.Quotient.mkHom (infiniteLocus average))) = 1 := by
  let π := SigmaSublocale.Quotient.mkHom (infiniteLocus average)
  apply ClopenPrice.extend
  · exact fun _ _ h => π.monotone (matchWord_anti x h)
  intro n e
  have a : π (matchWord x n) = π ⊥ := e
  exact matchWord_pos x n (dense_infinite.eq_bot (SigmaSublocale.Quotient.mk_eq_mk.mp a.symm))

end
end CantorSpace.RareBlocks
