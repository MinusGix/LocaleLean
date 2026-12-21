/-
Copyright (c) 2026 LocaleLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LocaleLean contributors
-/
import LocaleLean.Integration.LawSeries

/-! # Uniform absolute continuity on all Boolean prices

Every absolutely continuous finite law has arbitrarily accurate
approximations from below by sublaws bounded by a finite multiple
of the reference. The error works on all regions simultaneously.
-/

open scoped ENNReal
open SigmaCompleteLattice
noncomputable section
namespace SigmaValuation.FiniteLaw
variable {X : Type*} [SigmaFrame X]
  {μ ν ρ τ : FiniteLaw X} {A B : SigmaSublocale X}

/-- A pointwise bound on all Boolean prices, equivalently domination
of the increments by the corresponding multiple of the reference. -/
def BoundedBy (μ ν : FiniteLaw X) := ∃ n : ℕ, ∀ B, ν.price B ≤ n * μ.price B

theorem BoundedBy.ac (k : μ.BoundedBy ν) : ν.AC μ := by
  obtain ⟨n,h⟩ := k
  exact fun A z => bot_unique ((h A).trans_eq (by rw [z,mul_zero]; rfl))

theorem prefix_bound {f : ℕ → FiniteLaw X} (m : ∀ i, f i ≤ μ)
    (n : ℕ) (B : SigmaSublocale X) : (prefixLaw f n).price B ≤ n * μ.price B := by
  rw [price_prefix]
  exact (Finset.sum_le_sum (s := Finset.range n) fun i _ => le_iff_prices.mp (m i) B).trans_eq
    (by simp [nsmul_eq_mul])

theorem AC.approx (k : ν.AC μ) {r : ℝ≥0∞} (l : r < ν ⊤) :
    ∃ ρ ≤ ν, μ.BoundedBy ρ ∧ r < ρ ⊤ := by
  obtain ⟨f,m,e⟩ := ac_iff_sum.mp k
  have h := IsSeries.of_prices e
  rw [h.eval] at l
  obtain ⟨n,t⟩ := lt_iSup_iff.mp l
  exact ⟨_,h.prefix_le n,⟨n,prefix_bound m n⟩,t⟩

theorem AC.bound (k : ν.AC μ) {ε : ℝ≥0∞} (pos : 0 < ε) :
    ∃ n : ℕ, ∀ B, ν.price B < n * μ.price B + ε := by
  by_cases z : ν ⊤ = 0
  · exact ⟨0,fun B => by simpa [eq_zero_of_top z] using pos⟩
  obtain ⟨ρ,b,⟨n,h⟩,l⟩ := k.approx (ENNReal.sub_lt_self (ν.ne_top _) z pos.ne')
  have t : difference b ⊤ < ε := by
    change ν ⊤ - ρ ⊤ < ε
    rw [ENNReal.sub_lt_iff_lt_right (ρ.ne_top _) (eval_le b _)]
    by_cases c : ε ≤ ν ⊤
    · rw [add_comm]
      exact (ENNReal.sub_lt_iff_lt_right (ne_top_of_le_ne_top (ν.ne_top _) c) c).mp l
    exact (lt_of_not_ge c).trans_le le_self_add
  refine ⟨n,fun B => ?_⟩
  rw [← sum_diff b,price_add]
  exact (add_le_add_left (h B) _).trans_lt (ENNReal.add_lt_add_left
    (ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) (μ.price_ne_top _))
      (((difference b).price_bound _).trans_lt t))

theorem ac_iff_uniform :
    ν.AC μ ↔ ∀ ε : ℝ≥0∞, 0 < ε → ∃ δ : ℝ≥0∞, 0 < δ ∧
      ∀ A, μ.price A < δ → ν.price A < ε := by
  constructor
  · intro h ε k
    obtain ⟨n,l⟩ := h.bound (ENNReal.half_pos k.ne')
    refine ⟨ε / 2 / ↑(n+1),ENNReal.div_pos (ENNReal.half_pos k.ne').ne'
      (ENNReal.natCast_ne_top _),fun A t => ?_⟩
    have b := (ENNReal.lt_div_iff_mul_lt (Or.inl (by simp))
      (Or.inl (ENNReal.natCast_ne_top _))).mp t
    have u : n * μ.price A ≤ ε / 2 := by
      rw [mul_comm]
      exact (mul_le_mul_right (Nat.cast_le.mpr (Nat.le_succ n)) _).trans b.le
    exact (l A).trans_le ((add_le_add_left u _).trans_eq (ENNReal.add_halves ε))
  intro h A z
  by_contra n
  obtain ⟨δ,k,l⟩ := h _ (pos_iff_ne_zero.mpr n)
  exact lt_irrefl _ (l A (z.trans_lt k))

end SigmaValuation.FiniteLaw
end
