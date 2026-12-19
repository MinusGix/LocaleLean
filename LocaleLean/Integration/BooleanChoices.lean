/-
Copyright (c) 2026 LocaleLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LocaleLean contributors
-/

module

public import Mathlib.Order.PrimeIdeal

/-! # Finite consistency for a descending sequence of Boolean tests -/

namespace LocaleLean.Integration

/-- The complements of decreasing nonzero tests fit in a prime ideal. -/
public theorem prime_avoiding {B : Type*} [BooleanAlgebra B] {C : ℕ → B}
    (h : Antitone C) (ne : ∀ n, C n ≠ ⊥) :
    ∃ J : Order.Ideal B, J.IsPrime ∧ ∀ n, (C n)ᶜ ∈ J := by
  let I : Order.Ideal B :=
    { carrier := {A | ∃ n, A ≤ (C n)ᶜ}
      lower' := by
        rintro a b le ⟨n, hn⟩
        exact ⟨n, le.trans hn⟩
      nonempty' := ⟨⊥, 0, bot_le⟩
      directed' := by
        rintro a ⟨i, hi⟩ b ⟨j, hj⟩
        exact ⟨(C (max i j))ᶜ, ⟨_, le_rfl⟩, hi.trans (compl_le_compl (h (le_max_left _ _))),
          hj.trans (compl_le_compl (h (le_max_right _ _)))⟩ }
  have proper : I.IsProper := by
    apply Order.Ideal.isProper_iff_top_notMem.mpr
    rintro ⟨n, hn⟩
    have e : C n = ⊥ := by simpa using compl_le_compl hn
    exact ne n e
  obtain ⟨J, sub, max⟩ := proper.exists_le_maximal
  exact ⟨J, inferInstance, fun n => sub (show (C n)ᶜ ∈ I from ⟨n, le_rfl⟩)⟩

end LocaleLean.Integration
