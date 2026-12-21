/-
Copyright (c) 2026 LocaleLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LocaleLean contributors
-/
import LocaleLean.Integration.RowMasks

/-! # Leaving other labels available

Rows used for one label have arbitrarily late witnesses for failure
of every other label. The assertions about availability also make
sense with no fresh row left.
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

def available (S : Set ℕ) := ∀ k, ∃ b, ∀ t, slotId k b t ∉ S

def outside (R : Set (Set ℕ)) (S : Set ℕ) :=
  ∀ r ∉ R, ∀ n, ∃ i, ∀ t, slotId (Nat.pair n i) (bit r i) t ∉ S

variable {S : Set ℕ} {R : Set (Set ℕ)} {r s : Set ℕ}

theorem differ (h : r ≠ s) : ∃ i, bit r i ≠ bit s i := by
  classical
  obtain ⟨i,l⟩ := not_forall.mp (mt Set.ext h)
  exact ⟨i,by simpa [bit] using l⟩

theorem avoids {n j i b t} (m : slotId (Nat.pair n i) b t ∈ forbidden j r) :
    n = j ∧ b = bit r i := by
  obtain ⟨a,u,w⟩ := m
  obtain ⟨p,e⟩ := same w
  obtain ⟨l,rfl⟩ := Nat.pair_eq_pair.mp p
  exact ⟨l,e⟩

theorem outside.add (h : outside R S) (a : r ∈ R) {n : ℕ}
    (m : ∀ i b t, slotId (Nat.pair n i) b t ∉ S) :
    outside R (S ∪ forbidden n r) := by
  intro s b j
  by_cases e : j = n
  · subst j
    obtain ⟨i,d⟩ := differ (show s ≠ r from fun l => b (l.symm ▸ a))
    exact ⟨i,fun t l => l.elim (m _ _ _) fun g => d (avoids g).2⟩
  obtain ⟨i,d⟩ := h s b j
  exact ⟨i,fun t l => l.elim (d t) fun g => e (avoids g).1⟩

theorem available.le (h : available S) : core S ≤ allCells := by
  apply _root_.le_iInf
  intro k
  obtain ⟨b,d⟩ := h k
  apply core_le
  intro i
  refine ⟨slotId k b i,?_,d i,hit _ _ _⟩
  exact (Nat.right_le_pair _ _).trans (Nat.right_le_pair _ _)

theorem outside.dense (h : outside R S) (a : r ∉ R) (n : ℕ) :
    core S ≤ openSub (alarm r n) := by
  obtain ⟨i,d⟩ := h r a n
  apply core_le
  intro k
  refine ⟨slotId (Nat.pair n i) (bit r i) k,?_,d k,?_⟩
  · exact (Nat.right_le_pair _ _).trans (Nat.right_le_pair _ _)
  exact (alarm_le _ _).mp le_rfl _ ⟨i,k,rfl⟩

theorem outside.meets (h : outside R S) (m : r ∉ R) {a : X}
    (l : ¬ a ≤ alarmFor S) (n : ℕ) : ¬ a ⊓ alarm r n ≤ alarmFor S := by
  intro e
  have g := (le_open_iff_top_rel _ _).mp (h.dense m n)
  have u := (core S).inf_congr ((core S).refl a) g
  rw [inf_top_eq] at u
  exact l ((clearCongr_rel_bot _ _).mp ((core S).trans
    ((clearCongr_rel_bot _ _).mpr e) ((core S).symm u)))

end CantorSpace.NullPieces.Rows
end
