/-
Copyright (c) 2026 LocaleLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LocaleLean contributors
-/
import LocaleLean.Reals.Evaluation
import LocaleLean.Integration.Cantor

/-! # Ordinary values of clopen indicators and Cantor payoffs -/
namespace LocaleLean.Integration.Clopen
open Reals TopologicalSpace
variable {α : Type*} [TopologicalSpace α]

open Classical in
/-- An indicator evaluates to one on its clopen and zero outside. -/
theorem evaluate_char (S : Clopen (Opens α)) (x : α) :
    C.evaluate S.χ x = (if x ∈ S.elt then 1 else 0 : ℝ) := by
  classical
  apply pointOfReal_injective
  rw [C.point_evaluate]
  apply Reals.hom_ext
  intro p q
  apply propext
  change x ∈ S.χ (gen p q) ↔ pointOfReal _ (gen p q)
  rw [χ_gen, charFun_apply, pointOfReal_gen]
  have hc : x ∈ S.compl ↔ x ∉ S.elt := by
    have hi := S.isCompl'.inf_eq_bot
    have hu := S.isCompl'.sup_eq_top
    constructor
    · intro hx hs
      have : x ∈ S.elt ⊓ S.compl := ⟨hs, hx⟩
      rw [hi] at this
      exact this
    · intro hx
      have : x ∈ S.elt ⊔ S.compl := by rw [hu]; trivial
      exact this.resolve_left hx
  simp only [partialChar, Opens.mem_sup]
  split_ifs <;> simp_all only [Opens.mem_bot, false_or, or_false] <;> norm_cast at * <;> tauto

end LocaleLean.Integration.Clopen

namespace CantorSpace
open Reals LocaleLean.Integration

/-- A pointfree prefix payoff evaluates to the table entry for the observed prefix. -/
@[simp] theorem evaluate_prefixPayoff (n : ℕ) (q : (Fin n → Bool) → ℚ) (x : ℕ → Bool) :
    C.evaluate (prefixPayoff n q) x = (q (fun i => x i) : ℝ) := by
  classical
  unfold prefixPayoff
  rw [C.evaluate_sum]
  simp only [C.evaluate_smul, Clopen.evaluate_char, mem_prefix]
  rw [Finset.sum_eq_single (fun i : Fin n => x i)]
  · simp
  · intro w _ hw
    have hn : ¬ ∀ i : Fin n, x i = w i := by
      intro h
      exact hw (funext fun i => (h i).symm)
    simp [hn]
  · simp

/-- Translate the pointfree approximation bound into the ordinary table error. -/
theorem prefixPayoff_error_iff (f : (ℕ → Bool) → ℝ) (hf : Continuous f)
    (n : ℕ) (q : (Fin n → Bool) → ℚ) (r : ℝ) :
    C.AnLE' (C.abs (C.ofContinuous f hf - prefixPayoff n q)) (C.ofReal r) ↔
      ∀ x, |f x - (q (fun i => x i) : ℝ)| ≤ r := by
  simp only [C.anLE'_iff_evaluate_le, C.evaluate_abs, C.evaluate_sub,
    C.evaluate_ofContinuous, evaluate_prefixPayoff, C.evaluate_ofReal]

end CantorSpace
