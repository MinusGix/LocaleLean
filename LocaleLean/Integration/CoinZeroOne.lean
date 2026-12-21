/-
Copyright (c) 2026 LocaleLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LocaleLean contributors
-/
import LocaleLean.Integration.BilateralShift
import LocaleLean.Integration.RandomFrequency
import LocaleLean.Integration.UniqueZeroOne

/-! # Zero-one laws for regions of the random coin space

The space of random fair coin sequences has no points
(`randomOpens_no_points`), so its symmetries have no orbits to speak of.
A region is any sublocale of it, with no measurability assumption. The three
classical zero-one laws hold for regions, and the conclusion is stronger
than for sets: a region that is not null is the **whole** space.

* `tail_zero_one`: regions that ignore any finite set of flips (Kolmogorov).
* `exchangeable_zero_one`: regions that ignore transpositions (Hewitt–Savage).
* `shift_zero_one`: regions that one nonzero shift sends into themselves.
-/

open Order SigmaValuation SigmaSublocale SigmaCompleteLattice LocaleLean.Integration
noncomputable section
namespace CantorSpace.NullPieces
open NoAlarm Toggle
local notation "X" => RandomOpens
local notation "L" => SigmaSublocale X
local notation "μ" => randomValuation

theorem random_ran : Random.ran (μ) = ⊤ :=
  (Random.ran_eq_top_iff _ random_fitted).mpr randomValuation_faithful

/-- The criterion on the coin space: a family of fair maps with no other
invariant probability has only trivial stable regions. -/
theorem zero_one_of_only_fair {ι : Type*} {a : ι → X →σ X} (pres : ∀ i u, (μ) (a i u) = (μ) u)
    (unique : ∀ ν : SigmaValuation X, ν ⊤ = 1 → (∀ i u, ν (a i u) = ν u) → ν = μ)
    {Z : L} (st : Stable a Z) : (μ).outerSub Z = 0 ∨ Z = ⊤ := by
  refine (zero_one_of_unique random_fitted pres (fun ν one _ inv => ?_) st).imp id fun h => ?_
  · exact unique ν (one.trans IsProbabilityValuation.measure_top) inv
  · exact top_unique (random_ran.ge.trans h)

/-- **Kolmogorov's zero-one law for regions.** -/
theorem tail_zero_one {Z : L} (st : ∀ s : Set ℕ, s.Finite → Z ≤ pullback (flip s) Z) :
    (μ).outerSub Z = 0 ∨ Z = ⊤ :=
  zero_one_of_only_fair (a := fun s : {s : Set ℕ // s.Finite} => flip s.1)
    (fun s => flip_mass s.1) (fun _ one inv => flip_invariant one fun s fin => inv ⟨s, fin⟩)
    fun s => st s.1 s.2

namespace Coordinates

/-- Permutations that together move each coin arbitrarily far. -/
theorem perm_zero_one {ι : Type*} {e : ι → Equiv.Perm ℕ} (far : ∀ i n, ∃ j, n ≤ e j i)
    {Z : L} (st : ∀ j, Z ≤ pullback (perm (e j)) Z) : (μ).outerSub Z = 0 ∨ Z = ⊤ := by
  refine zero_one_of_only_fair (a := fun j => perm (e j)) (fun j => perm_price (e j))
    (fun ν one inv => ?_) st
  have : IsFiniteValuation ν := ⟨one.trans_ne ENNReal.one_ne_top⟩
  refine mobile_fair one fun i n => ?_
  obtain ⟨j, hj⟩ := far i n
  exact ⟨e j, hj, inv j⟩

/-- **The Hewitt–Savage zero-one law for regions.** -/
theorem exchangeable_zero_one {Z : L}
    (st : ∀ i j, Z ≤ pullback (perm (Equiv.swap i j)) Z) : (μ).outerSub Z = 0 ∨ Z = ⊤ :=
  perm_zero_one (e := fun p : ℕ × ℕ => Equiv.swap p.1 p.2)
    (fun i n => ⟨(i, n), (Equiv.swap_apply_left i n).ge⟩) fun p => st p.1 p.2

theorem shift_iterates (z : ℤ) (k : ℕ) (u : X) :
    iterates (perm (translate z)) k u = perm (translate (k * z)) u := by
  induction k with
  | zero => rw [Nat.cast_zero, zero_mul, translate_zero, perm_refl]; rfl
  | succ k ih =>
    refine (congrArg (perm (translate z)) ih).trans ?_
    rw [perm_comp, translate_add, Nat.cast_succ, add_mul, one_mul]

/-- **One shift suffices.** The region need only be sent into itself. -/
theorem shift_zero_one {z : ℤ} (nz : z ≠ 0) {Z : L}
    (st : Z ≤ pullback (perm (translate z)) Z) : (μ).outerSub Z = 0 ∨ Z = ⊤ := by
  refine perm_zero_one (e := fun k : ℕ => translate (k * z)) (fun i n => ?_) fun k => ?_
  · have inf : (Set.range (fun k : ℕ => translate (k * z) i)).Infinite := by
      apply Set.infinite_range_of_injective
      intro a b eq
      have h := add_left_cancel (index.injective eq)
      exact_mod_cast mul_right_cancel₀ nz h
    obtain ⟨_, ⟨k, rfl⟩, h⟩ := inf.exists_gt n
    exact ⟨k, h.le⟩
  · refine (stable_iterates.mpr st k).trans_eq (congrArg (pullback · Z) ?_)
    exact DFunLike.ext _ _ (shift_iterates z k)

/-- Every nonempty region that a shift sends into itself is dense. -/
theorem shift_dense {z : ℤ} (nz : z ≠ 0) {Z : L}
    (st : Z ≤ pullback (perm (translate z)) Z) (ne : Z ≠ ⊥) : IsDense Z :=
  isDense_of_zero_one random_fitted (iterates_acting (perm (translate z)))
    randomValuation_faithful
    (fun _ h => (shift_zero_one nz (stable_iterates.mp h)).imp id fun e => le_top.trans e.ge)
    (stable_iterates.mpr st) ne

/-- The least nonempty region that a shift sends into itself is the smallest
dense one. -/
theorem shift_isLeast {z : ℤ} (nz : z ≠ 0) :
    IsLeast {Z : L | Z ≤ pullback (perm (translate z)) Z ∧ Z ≠ ⊥} densestSub := by
  refine ⟨⟨le_densestSub (densestSub_isDense.pullback_of_inverse
    (g := perm (translate (-z))) (fun u => ?_) fun u => ?_), fun e => ?_⟩,
    fun Z h => le_densestSub (shift_dense nz h.1 h.2)⟩
  · rw [perm_comp, translate_add, add_neg_cancel, translate_zero, perm_refl]
  · rw [perm_comp, translate_add, neg_add_cancel, translate_zero, perm_refl]
  · exact top_ne_bot (densestSub_isDense.eq_bot (a := (⊤ : X)) (by rw [e]; trivial))

/-- That region is null, so a shift-stable region has mass zero or is everything,
and both kinds occur among the nonempty ones. -/
theorem densest_null : (μ).outerSub (densestSub : L) = 0 :=
  le_zero_iff.mp ((outerSub_mono _ (le_densestSub Frequency.errors_dense)).trans
    Frequency.errors_null.le)

/-- **Every open but the whole space is eventually left.** The chance that the
first `n` shifts of a random sequence all lie in `U` tends to zero. -/
theorem shift_exits {z : ℤ} (nz : z ≠ 0) {U : X} (hU : U ≠ ⊤) :
    ⨅ n, (μ) ((Finset.range n).inf fun k => perm (translate (k * z)) U) = 0 := by
  have h := (one_map_iff random_fitted (perm (translate z))).mpr
    (fun Z st => (shift_zero_one nz st).imp id fun e => le_top.trans e.ge) U
    fun e => hU (randomValuation_faithful _ _ le_top e)
  simpa only [shift_iterates] using h

end Coordinates
end CantorSpace.NullPieces
end
