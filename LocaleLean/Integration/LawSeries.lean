/-
Copyright (c) 2026 LocaleLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LocaleLean contributors
-/
import LocaleLean.Integration.LebesgueParts
import LocaleLean.Integration.ExtensionProduct

/-! # Countable sums preserve all Boolean prices

When a series of positive laws has finite total, the Boolean price
of every region is the sum of the prices and the carrier is the join
of the carriers. The order on finite laws is the increment order.
-/

open scoped ENNReal
open SigmaCompleteLattice
noncomputable section
namespace SigmaValuation.FiniteLaw
variable {X : Type*} [SigmaFrame X]
  {μ ν ρ τ : FiniteLaw X} {A B : SigmaSublocale X}

def IsSeries (ν : FiniteLaw X) (f : ℕ → FiniteLaw X) := ∀ x, ν x = ∑' n, f n x

def seriesLaw (f : ℕ → FiniteLaw X) (h : (∑' n, f n ⊤) ≠ ∞) : FiniteLaw X :=
  ⟨series (fun n => (f n).val),⟨h⟩⟩

theorem seriesLaw_isSeries (f : ℕ → FiniteLaw X) (h : (∑' n, f n ⊤) ≠ ∞) :
    (seriesLaw f h).IsSeries f := fun _ => rfl

def prefixLaw (f : ℕ → FiniteLaw X) (n : ℕ) : FiniteLaw X :=
  ∑ i ∈ Finset.range n, f i

theorem prefix_apply (f : ℕ → FiniteLaw X) (x : X) (n : ℕ) :
    prefixLaw f n x = ∑ i ∈ Finset.range n, f i x := by
  induction n with
  | zero => simp [prefixLaw]
  | succ n h => rw [prefixLaw,Finset.sum_range_succ,add_apply,Finset.sum_range_succ,← h]; rfl

@[simp] theorem price_zero (A : SigmaSublocale X) : (0 : FiniteLaw X).price A = 0 :=
  price_zero_iff.mpr fun _ k _ => bot_unique k

theorem price_prefix (f : ℕ → FiniteLaw X) (A : SigmaSublocale X) (n : ℕ) :
    (prefixLaw f n).price A = ∑ i ∈ Finset.range n, (f i).price A := by
  induction n with
  | zero => simp [prefixLaw]
  | succ n h => rw [prefixLaw,Finset.sum_range_succ,price_add,Finset.sum_range_succ,← h]; rfl

theorem prefix_mono (f : ℕ → FiniteLaw X) : Monotone (prefixLaw f) := by
  apply monotone_nat_of_le_succ
  intro n
  rw [prefixLaw,prefixLaw,Finset.sum_range_succ]
  exact le_sum _ _

variable {f : ℕ → FiniteLaw X}

theorem IsSeries.of_prices (h : ∀ A, ν.price A = ∑' n, (f n).price A) : ν.IsSeries f := by
  intro x
  simpa only [price_open] using h (SigmaSublocale.openSub x)

namespace IsSeries
variable (h : ν.IsSeries f)
include h

theorem eval (x : X) : ν x = ⨆ n, prefixLaw f n x := by
  rw [h x,ENNReal.tsum_eq_iSup_nat]
  simp only [prefix_apply]

theorem prefix_le (n : ℕ) : prefixLaw f n ≤ ν := by
  intro a b l
  rw [h.eval a,ENNReal.add_iSup]
  apply iSup_le
  intro k
  have le := prefix_mono f (le_sup_right : k ≤ n ⊔ k)
  have p := prefix_mono f (le_sup_left : n ≤ n ⊔ k)
  exact (add_le_add_right (eval_le le a) _).trans
    ((increment p l).trans (add_le_add_left
      ((le_iSup (fun j => prefixLaw f j b) _).trans_eq (h.eval b).symm) _))

theorem term_le (n : ℕ) : f n ≤ ν := by
  have l := h.prefix_le (n+1)
  rw [prefixLaw,Finset.sum_range_succ,add_comm] at l
  exact (le_sum _ _).trans l

theorem prices (A : SigmaSublocale X) : ν.price A = ∑' n, (f n).price A := by
  rw [ENNReal.tsum_eq_iSup_nat]
  simp_rw [← price_prefix]
  refine le_antisymm ?_ (iSup_le fun n => le_iff_prices.mp (h.prefix_le n) A)
  apply (ENNReal.add_le_add_iff_right (ν.ne_top ⊤)).mp
  conv_lhs => rw [h.eval,ENNReal.add_iSup]
  apply iSup_le
  intro n
  have v (a b : FiniteLaw X) (e : a + b = ν) :
      ν.price A + a ⊤ ≤ a.price A + ν ⊤ := by
    rw [← e,price_add,add_apply,add_assoc,add_comm (b.price A)]
    exact add_le_add_right (add_le_add_right (b.price_bound _) _) _
  exact (v _ _ (sum_diff (h.prefix_le n))).trans
    (add_le_add_left (le_iSup (fun j => (prefixLaw f j).price A) n) _)

theorem null (A : SigmaSublocale X) : ν.price A = 0 ↔ ∀ n, (f n).price A = 0 := by
  rw [h.prices,tsum_eq_zero_iff]

theorem carrier_eq : ν.carrier = ⨆ n, (f n).carrier := by
  refine le_antisymm (carrier_le.mpr fun x y k => ?_)
    (iSup_le fun n => carrier_mono (h.term_le _))
  rw [h x,h y]
  exact tsum_congr fun n => carrier_le.mp (le_iSup (fun i => (f i).carrier) n) _ _ k

theorem le_of_prefix (k : ∀ n, prefixLaw f n ≤ μ) : ν ≤ μ := by
  apply le_iff_prices.mpr
  intro A
  rw [h.prices,ENNReal.tsum_eq_iSup_nat]
  exact iSup_le fun n => by rw [← price_prefix]; exact le_iff_prices.mp (k n) A

end IsSeries

theorem Singular.add (h : ν.Singular μ) (k : ρ.Singular μ) : (ν + ρ).Singular μ := by
  intro w a b
  exact h _ ((AC.of_le b).remove k a) b

theorem singular_zero (μ : FiniteLaw X) : (0 : FiniteLaw X).Singular μ :=
  fun _ k _ => bot_unique k

theorem IsSeries.singular (h : ν.IsSeries f) :
    ν.Singular μ ↔ ∀ n, (f n).Singular μ := by
  refine ⟨fun s n => s.down (h.term_le n),fun t => ?_⟩
  obtain ⟨ρ,τ,d,_⟩ := decompose μ ν
  apply d.singular.down
  apply h.le_of_prefix
  intro n
  refine d.greatest_singular.2 ⟨h.prefix_le n,?_⟩
  induction n with
  | zero => rw [prefixLaw,Finset.sum_range_zero]; exact singular_zero _
  | succ n ih => rw [prefixLaw,Finset.sum_range_succ]; exact ih.add (t n)

theorem IsSeries.ac (h : ν.IsSeries f) :
    ν.AC μ ↔ ∀ n, (f n).AC μ := by
  refine ⟨fun s n => (AC.of_le (h.term_le n)).trans s,fun t A z => ?_⟩
  exact (h.null _).mpr fun n => t n A z

end SigmaValuation.FiniteLaw
end
