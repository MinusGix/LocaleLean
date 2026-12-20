/-
Copyright (c) 2026 LocaleLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LocaleLean contributors
-/
import LocaleLean.Integration.RareRows

/-! # Finite restrictions on the rows

Each mask still allows a full side of every cell and leaves sufficiently
late rows untouched. One more label can always be installed while
retaining a given nonempty relatively open patch. Its cost is bounded
by a tail of the rare events.
-/

open scoped ENNReal
open SigmaValuation SigmaCompleteLattice SigmaSublocale LocaleLean.Integration
noncomputable section
namespace CantorSpace.NullPieces.Rows
open BlockCodes NoAlarm SigmaValuation.ExactChange
local notation "X" => RandomOpens
local notation "L" => SigmaSublocale RandomOpens
local notation "μ" => randomValuation
local notation "Q" => Exact

structure Mask (S : Set ℕ) : Prop where
  free : ∀ k, ∃ b, ∀ t, slotId k b t ∉ S
  fresh : ∃ N, ∀ n ≥ N, ∀ i b t, slotId (Nat.pair n i) b t ∉ S

variable {S : Set ℕ}

theorem Mask.add (h : Mask S) (r : Set ℕ) (n : ℕ)
    (m : ∀ i b t, slotId (Nat.pair n i) b t ∉ S) :
    Mask (S ∪ forbidden n r) := by
  constructor
  · intro k
    obtain ⟨⟨j,i⟩,e⟩ := Nat.pairEquiv.surjective k
    change Nat.pair j i = k at e
    subst k
    by_cases l : j = n
    · subst j
      refine ⟨!(bit r i),fun t => ?_⟩
      rintro (d|⟨a,u,w⟩)
      · exact m _ _ _ d
      obtain ⟨p,b⟩ := same w
      obtain rfl := (Nat.pair_eq_pair.mp p).2
      cases e : bit r i <;> simp [e] at b
    obtain ⟨b,p⟩ := h.free (Nat.pair j i)
    refine ⟨b,fun t => ?_⟩
    rintro (d|⟨a,u,w⟩)
    · exact p _ d
    exact l (Nat.pair_eq_pair.mp (same w).1).1
  obtain ⟨N,p⟩ := h.fresh
  refine ⟨max N (n+1),fun j l i b t => ?_⟩
  rintro (d|⟨a,u,w⟩)
  · exact p j ((le_max_left _ _).trans l) _ _ _ d
  have e := (Nat.pair_eq_pair.mp (same w).1).1
  omega

theorem Mask.dense (h : Mask S) (k : ℕ) : core S ≤ openSub (cell k) := by
  obtain ⟨b,d⟩ := h.free k
  apply core_le
  intro i
  refine ⟨slotId k b i,?_,d i,hit _ _ _⟩
  exact (Nat.right_le_pair _ _).trans (Nat.right_le_pair _ _)

theorem Mask.meets (h : Mask S) {a : X} (l : ¬ a ≤ alarmFor S) (k : ℕ) :
    ¬ a ⊓ cell k ≤ alarmFor S := by
  intro e
  have r := (le_open_iff_top_rel _ _).mp (h.dense k)
  have m := (core S).inf_congr ((core S).refl a) r
  rw [inf_top_eq] at m
  exact l ((clearCongr_rel_bot _ _).mp ((core S).trans
    ((clearCongr_rel_bot _ _).mpr e) ((core S).symm m)))

theorem alarm_le_tail (r : Set ℕ) (n) : alarm r n ≤ TailLaw.after event n := by
  apply (alarm_le _ _).mpr
  rintro _ ⟨i,t,rfl⟩
  have l : n ≤ slotId (Nat.pair n i) (bit r i) t :=
    (Nat.left_le_pair _ _).trans (Nat.left_le_pair _ _)
  obtain ⟨k,e⟩ := Nat.exists_eq_add_of_le l
  rw [e,add_comm]
  exact le_σSup (fun j => event (j+n)) k

theorem eventually_free (a w : X) (h : ¬ a ≤ w) (r : Set ℕ) (N : ℕ) :
    ∃ n ≥ N, ¬ a ≤ w ⊔ alarm r n := by
  by_contra! t
  have g : (∑' n, (μ) (event n)) ≠ ⊤ := by rw [total]; simp
  have m : (μ) (w ⊔ a) ≤ (μ) w + 0 := by
    apply ge_of_tendsto ((ENNReal.tendsto_sum_nat_add _ g).const_add _)
    filter_upwards [Filter.eventually_ge_atTop N] with n l
    refine ((μ).mono (sup_le le_sup_left (t n l))).trans ?_
    exact ((μ).map_sup _ _).trans (add_le_add le_rfl
      (((μ).mono (alarm_le_tail r n)).trans (TailLaw.countable_subadditive _ μ)))
  rw [add_zero] at m
  exact h (le_sup_right.trans (randomValuation_faithful _ _ le_sup_left
    (le_antisymm ((μ).mono le_sup_left) m)).ge)

end CantorSpace.NullPieces.Rows
end
