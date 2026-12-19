/-
Copyright (c) 2026 LocaleLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LocaleLean contributors
-/

import LocaleLean.Integration.Product
import LocaleLean.Integration.ClopenSeries
import LocaleLean.Integration.ConditioningFitted
import LocaleLean.Integration.CommonRandom

/-! # Bases and full support for products

A countable union of clopen rectangles suffices for each open of the
product of two clopen-generated σ-frames. Full support also passes to
the product. The coin diagonal shows that faithfulness can fail there.
-/

open SigmaCompleteLattice SigmaFrame SigmaFrame.Tensor
universe u
variable {X Y : Type u} [SigmaFrame X] [SigmaFrame Y] [DecidableEq X] [DecidableEq Y]

namespace LocaleLean.Integration

private theorem clopen_join {T : Type*} [SigmaFrame T] {U : ℕ → T}
    (h : ∀ i, ∃ C : ℕ → Clopen T, σSup (fun n => (C n).elt) = U i) :
    ∃ C : ℕ → Clopen T, σSup (fun n => (C n).elt) = σSup U := by
  choose C hc using h
  let D (n : ℕ) := C n.unpair.1 n.unpair.2
  refine ⟨D, le_antisymm (σSup_le _ _ fun n => ?_) (σSup_le _ _ fun i => ?_)⟩
  · exact (le_σSup (fun j => (C n.unpair.1 j).elt) n.unpair.2).trans
      ((hc _).le.trans (le_σSup U _))
  rw [← hc i]
  apply σSup_le
  intro j
  simpa only [D, Nat.unpair_pair] using le_σSup (fun n => (D n).elt) (Nat.pair i j)

/-- Clopen generation passes to the σ-frame of opens of a product. -/
theorem ClopenGenerated.tensor (hx : ClopenGenerated X) (hy : ClopenGenerated Y) :
    ClopenGenerated (X ⊗σ Y) := by
  intro W
  obtain ⟨a, b, rfl⟩ := exists_rectangles W
  apply clopen_join
  intro i
  obtain ⟨A, ha⟩ := hx (a i)
  obtain ⟨B, hb⟩ := hy (b i)
  rw [← ha, ← hb, tmul_σSup_left]
  apply clopen_join
  intro j
  rw [tmul_σSup_right]
  exact ⟨fun k => ((A j).map inl ⊓ (B k).map inr), rfl⟩

end LocaleLean.Integration

namespace SigmaValuation

/-- Positivity on every nonempty open passes to the product. -/
theorem prod_full_support {μ : SigmaValuation X} {ν : SigmaValuation Y}
    (hx : ∀ U, μ U = 0 → U = ⊥) (hy : ∀ V, ν V = 0 → V = ⊥)
    (W : X ⊗σ Y) (h : (μ.prod ν) W = 0) : W = ⊥ := by
  obtain ⟨a, b, rfl⟩ := exists_rectangles W
  apply densest_σSup_eq_bot.mpr
  intro i
  have z := le_zero_iff.mp (((μ.prod ν).mono
    (le_σSup (fun j => tmul (a j) (b j)) i)).trans h.le)
  rw [prod_tmul, mul_eq_zero] at z
  rcases z with h₁ | h₂
  · rw [hx _ h₁, tmul_bot_left]
  · rw [hy _ h₂, tmul_bot_right]

end SigmaValuation
