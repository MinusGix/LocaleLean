/-
Copyright (c) 2026 LocaleLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LocaleLean contributors
-/
import LocaleLean.Integration.SingularParts

/-! # Lebesgue decomposition and a positive series for the density

For any σ-frame the Boolean prices of the absolutely continuous part
are a countable sum of restrictions of the reference, each divided by
a positive integer. The same regions and coefficients work for every
argument. No point representation, extension or fittedness is assumed.
-/

open scoped ENNReal
open SigmaCompleteLattice
noncomputable section
namespace SigmaValuation.FiniteLaw
variable {X : Type*} [SigmaFrame X]
  {μ ν ρ τ : FiniteLaw X} {A B : SigmaSublocale X}

/-- A single sequence represents all regional prices. -/
def PieceSeries (μ ν : FiniteLaw X) :=
  ∃ f : ℕ → FiniteLaw X, (∀ n, μ.IsPiece (f n)) ∧ ∀ B, ν.price B = ∑' n, (f n).price B

theorem PieceSeries.ac (k : μ.PieceSeries ν) : ν.AC μ := by
  obtain ⟨f,m,e⟩ := k
  intro B z
  rw [e,tsum_eq_zero_iff]
  exact fun n => AC.of_le (m n).le B z

theorem PieceSeries.explicit (k : μ.PieceSeries ν) :
    ∃ (A : ℕ → SigmaSublocale X) (m : ℕ → ℕ), ∀ B,
      ν.price B = ∑' i, μ.price (A i ⊓ B) / (↑(m i + 1) : ℝ≥0∞) := by
  obtain ⟨f,h,e⟩ := k
  unfold IsPiece at h
  choose m A w using h
  exact ⟨A,m,fun B => (e B).trans (tsum_congr fun i => by rw [w,piece_price])⟩

structure Decomposition (μ ν ρ τ : FiniteLaw X) : Prop where
  sum : ρ + τ = ν
  ac : ρ.AC μ
  singular : τ.Singular μ

theorem decompose (μ ν : FiniteLaw X) :
    ∃ ρ τ, Decomposition μ ν ρ τ ∧ μ.PieceSeries ρ := by
  obtain ⟨ρ,τ,f,e,m,s,t⟩ := exhaust μ.IsPiece μ.piece_zero ν
  have k : μ.PieceSeries ρ := ⟨f,m,s⟩
  exact ⟨ρ,τ,⟨e,k.ac,singular_of_no_piece t⟩,k⟩

theorem Singular.of_ac (s : τ.Singular μ) (k : ρ.AC μ) : τ.Singular ρ :=
  fun _ l r => ((AC.of_le r).trans k).eq_zero (s.down l)

namespace Decomposition
variable (h : Decomposition μ ν ρ τ)
include h

theorem greatest_ac : IsGreatest {u | u ≤ ν ∧ u.AC μ} ρ :=
  ⟨⟨le_iff_exists.mpr ⟨τ,h.sum⟩,h.ac⟩,fun _ k => k.2.remove h.singular (k.1.trans_eq h.sum.symm)⟩

theorem greatest_singular : IsGreatest {u | u ≤ ν ∧ u.Singular μ} τ := by
  have e := (add_comm τ ρ).trans h.sum
  refine ⟨⟨le_iff_exists.mpr ⟨ρ,e⟩,h.singular⟩,fun u k => ?_⟩
  exact (AC.of_le (le_refl u)).remove (k.2.of_ac h.ac).symm (k.1.trans_eq e.symm)

theorem unique {v w} (k : Decomposition μ ν v w) : ρ = v ∧ τ = w :=
  ⟨h.greatest_ac.unique k.greatest_ac,h.greatest_singular.unique k.greatest_singular⟩

theorem parts : μ.PieceSeries ρ := by
  obtain ⟨u,v,k,s⟩ := decompose μ ν
  rwa [(h.unique k).1]

end Decomposition

theorem lebesgue (μ ν : FiniteLaw X) :
    ∃! w : FiniteLaw X × FiniteLaw X, Decomposition μ ν w.1 w.2 := by
  obtain ⟨ρ,τ,h,_⟩ := decompose μ ν
  exact ⟨(ρ,τ),h,fun _ k => Prod.ext (k.unique h).1 (k.unique h).2⟩

theorem AC.series (h : ν.AC μ) : μ.PieceSeries ν := by
  obtain ⟨ρ,τ,k,s⟩ := decompose μ ν
  have z := ((AC.of_le k.greatest_singular.1.1).trans h).eq_zero k.singular
  rwa [← k.sum,z,add_zero]

theorem ac_iff_series :
    ν.AC μ ↔ ∃ (A : ℕ → SigmaSublocale X) (m : ℕ → ℕ), ∀ B,
      ν.price B = ∑' i, μ.price (A i ⊓ B) / (↑(m i + 1) : ℝ≥0∞) := by
  refine ⟨fun h => h.series.explicit,?_⟩
  rintro ⟨A,m,e⟩ B z
  rw [e,tsum_eq_zero_iff]
  intro i
  have h : μ.price (A i ⊓ B) = 0 := bot_unique ((μ.price_mono inf_le_right).trans_eq z)
  rw [h,ENNReal.zero_div]

/-- Even arbitrary bounded sublaws of the reference suffice as summands. -/
theorem ac_iff_sum :
    ν.AC μ ↔ ∃ f : ℕ → FiniteLaw X, (∀ n, f n ≤ μ) ∧
      ∀ B, ν.price B = ∑' n, (f n).price B := by
  constructor
  · intro h
    obtain ⟨f,m,e⟩ := h.series
    exact ⟨f,fun n => (m n).le,e⟩
  rintro ⟨f,m,e⟩ B z
  rw [e,tsum_eq_zero_iff]
  exact fun n => AC.of_le (m n) B z

end SigmaValuation.FiniteLaw
end
