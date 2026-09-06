/-
Copyright (c) 2026 LocaleLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LocaleLean contributors
-/
import LocaleLean.Integration.Evaluation
import Mathlib.Topology.Compactness.Compact

/-! # Uniform approximation by rational Cantor prefix payoffs -/
namespace CantorSpace
open Reals TopologicalSpace

/-- A sufficiently long common prefix controls the oscillation of a continuous function. -/
theorem exists_prefix_oscillation (f : (ℕ → Bool) → ℝ) (hf : Continuous f)
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ n : ℕ, ∀ x y : ℕ → Bool, (∀ i : Fin n, x i = y i) → |f x - f y| < δ := by
  classical
  have hlocal : ∀ z : ℕ → Bool, ∃ s : Finset ℕ,
      ∀ x ∈ cylinderSet s z, |f x - f z| < δ / 2 := by
    intro z
    have ho : IsOpen {x | |f x - f z| < δ / 2} :=
      isOpen_lt (hf.sub continuous_const).abs continuous_const
    obtain ⟨s, u, hu, hs⟩ := isOpen_pi_iff.mp ho z (by
      change |f z - f z| < δ / 2
      simpa only [sub_self, abs_zero] using half_pos hδ)
    refine ⟨s, fun x hx => hs ?_⟩
    intro i hi
    rw [hx i hi]
    exact (hu i hi).2
  choose s hs using hlocal
  obtain ⟨t, ht⟩ := isCompact_univ.elim_finite_subcover
    (fun z => cylinderSet (s z) z) (fun z => (cylinderSet_isClopen _ _).isOpen)
    (by intro x _; exact Set.mem_iUnion.mpr ⟨x, fun _ _ => rfl⟩)
  refine ⟨t.sup (fun z => (s z).sup id + 1), ?_⟩
  intro x y hxy
  obtain ⟨z, hzt, hxz⟩ := Set.mem_iUnion₂.mp (ht (Set.mem_univ x))
  have hyz : y ∈ cylinderSet (s z) z := by
    intro i hi
    have hin : i < t.sup (fun z => (s z).sup id + 1) :=
      lt_of_lt_of_le (Nat.lt_succ_of_le (Finset.le_sup (f := id) hi))
        (Finset.le_sup (f := fun z => (s z).sup id + 1) hzt)
    exact (hxy ⟨i, hin⟩).symm.trans (hxz i hi)
  calc |f x - f y| ≤ |f x - f z| + |f z - f y| := abs_sub_le _ _ _
    _ = |f x - f z| + |f y - f z| := by rw [abs_sub_comm (f z)]
    _ < δ / 2 + δ / 2 := add_lt_add (hs z x hxz) (hs z y hyz)
    _ = δ := by ring

/-- Extend a finite word to an infinite sequence by filling the tail with `false`. -/
def extendPrefix {n : ℕ} (w : Fin n → Bool) : ℕ → Bool :=
  fun i => if h : i < n then w ⟨i, h⟩ else false

@[simp] theorem extendPrefix_apply {n : ℕ} (w : Fin n → Bool) (i : Fin n) :
    extendPrefix w i = w i := by simp [extendPrefix, i.isLt]

/-- Every continuous Cantor function is uniformly approximated by a rational prefix table. -/
theorem exists_rational_prefix_approximation (f : (ℕ → Bool) → ℝ) (hf : Continuous f)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ (n : ℕ) (q : (Fin n → Bool) → ℚ),
      ∀ x : ℕ → Bool, |f x - (q (fun i => x i) : ℝ)| < ε := by
  obtain ⟨n, hn⟩ := exists_prefix_oscillation f hf (half_pos hε)
  have hq : ∀ w : Fin n → Bool, ∃ q : ℚ, |f (extendPrefix w) - (q : ℝ)| < ε / 2 := by
    intro w
    obtain ⟨q, hlow, hhigh⟩ := exists_rat_btwn
      (show f (extendPrefix w) - ε / 2 < f (extendPrefix w) + ε / 2 by linarith)
    exact ⟨q, abs_lt.mpr ⟨by linarith, by linarith⟩⟩
  choose q hq using hq
  refine ⟨n, q, fun x => ?_⟩
  have hx := hn x (extendPrefix (fun i : Fin n => x i)) (by intro i; simp)
  calc |f x - (q (fun i => x i) : ℝ)| ≤
        |f x - f (extendPrefix (fun i : Fin n => x i))| +
        |f (extendPrefix (fun i : Fin n => x i)) - (q (fun i => x i) : ℝ)| := abs_sub_le _ _ _
    _ < ε / 2 + ε / 2 := add_lt_add hx (hq _)
    _ = ε := by ring

/-- Uniform rational prefix approximation in the analytic order of pointfree functions. -/
theorem exists_prefixPayoff_approximation (f : (ℕ → Bool) → ℝ) (hf : Continuous f)
    {r : ℚ} (hr : 0 < r) :
    ∃ (n : ℕ) (q : (Fin n → Bool) → ℚ),
      C.AnLE' (C.abs (C.ofContinuous f hf - prefixPayoff n q)) (C.ofReal (r : ℝ)) := by
  obtain ⟨n, q, hq⟩ := exists_rational_prefix_approximation f hf
    (show (0 : ℝ) < (r : ℝ) by exact_mod_cast hr)
  exact ⟨n, q, (prefixPayoff_error_iff f hf n q _).mpr (fun x => (hq x).le)⟩

/-- Every pointfree real function on Cantor opens admits rational prefix approximants. -/
theorem exists_prefixPayoff_approximation_of_pointfree (F : C (Opens (ℕ → Bool)))
    {r : ℚ} (hr : 0 < r) :
    ∃ (n : ℕ) (q : (Fin n → Bool) → ℚ),
      C.AnLE' (C.abs (F - prefixPayoff n q)) (C.ofReal (r : ℝ)) := by
  simpa only [C.ofContinuous_evaluate] using
    exists_prefixPayoff_approximation (C.evaluate F) (C.continuous_evaluate F) hr

end CantorSpace
