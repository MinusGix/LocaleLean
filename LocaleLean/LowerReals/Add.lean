/-
Copyright (c) 2026 LocaleLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LocaleLean contributors
-/
import LocaleLean.LowerReals.Indicator
import Mathlib.Algebra.Order.Monoid.Defs

/-! # Addition by splitting a rational threshold

To witness that a sum exceeds q, split q as a + b and witness the two strict
bounds locally. Negative thresholds allow either summand to be zero. All joins
in this construction are countable.
-/

namespace LocaleLean.LowerFunction
open SigmaCompleteLattice
noncomputable section
universe u v
variable {X : Type u} {Y : Type v} [SigmaFrame X] [SigmaFrame Y]

private def sumTest (f g : LowerFunction X) (q : ℚ) : X :=
  σiSup fun a => f.above a ⊓ g.above (q - a)

private theorem le_sumTest (f g : LowerFunction X) {a b q : ℚ} (h : q ≤ a + b) :
    f.above a ⊓ g.above b ≤ sumTest f g q :=
  (inf_le_inf_left _ (g.antitone (by linarith : q - a ≤ b))).trans
    (le_σiSup (fun r => f.above r ⊓ g.above (q - r)) a)

instance : Add (LowerFunction X) where
  add f g := {
    above := sumTest f g
    negative := fun q hq => by
      have h := le_sumTest f g (a := q / 2) (b := q / 2) (q := q) (by linarith)
      rw [f.negative _ (by linarith), g.negative _ (by linarith), inf_top_eq] at h
      exact top_le_iff.mp h
    rounded := fun q => by
      apply le_antisymm
      · apply σiSup_le
        intro a
        rw [f.rounded a, higher, σiSup_inf_eq]
        apply σiSup_le
        intro r
        split
        next h =>
          exact (le_sumTest f g le_rfl).trans (le_higher _ (by linarith : q < r + (q - a)))
        · simp
      · apply higher_le
        intro r hr
        apply σiSup_le
        intro a
        exact le_sumTest f g (by linarith)
  }

theorem add_above (f g : LowerFunction X) (q : ℚ) :
    (f + g).above q = σiSup fun a => f.above a ⊓ g.above (q - a) := rfl

theorem le_add_above (f g : LowerFunction X) {a b q : ℚ} (h : q ≤ a + b) :
    f.above a ⊓ g.above b ≤ (f + g).above q :=
  le_sumTest f g h

theorem add_above_le {f g : LowerFunction X} {q : ℚ} {U : X}
    (h : ∀ a b : ℚ, q = a + b → f.above a ⊓ g.above b ≤ U) :
    (f + g).above q ≤ U := by
  rw [add_above]
  exact σiSup_le _ _ fun a => h a (q - a) (by linarith)

private theorem comm (f g : LowerFunction X) : f + g = g + f := by
  suffices h : ∀ a b : LowerFunction X, a + b ≤ b + a from le_antisymm (h f g) (h g f)
  intro a b q
  apply add_above_le
  intro r s hrs
  rw [inf_comm]
  exact le_add_above b a (by linarith)

private theorem assoc (f g k : LowerFunction X) : f + g + k = f + (g + k) := by
  ext q
  apply le_antisymm
  · apply add_above_le
    intro a b hab
    rw [add_above, σiSup_inf_eq]
    apply σiSup_le
    intro r
    rw [inf_assoc]
    exact (inf_le_inf_left _ (le_add_above g k le_rfl)).trans (le_add_above f _ (by linarith))
  · apply add_above_le
    intro a b hab
    rw [add_above, inf_σiSup_eq]
    apply σiSup_le
    intro r
    rw [← inf_assoc]
    exact (inf_le_inf_right _ (le_add_above f g le_rfl)).trans (le_add_above _ k (by linarith))

instance : Zero (LowerFunction X) := ⟨⊥⟩

@[simp] theorem bot_eq_zero : (⊥ : LowerFunction X) = 0 := rfl

theorem zero_above (q : ℚ) : (0 : LowerFunction X).above q = if q < 0 then ⊤ else ⊥ :=
  bot_above q

theorem le_add_self (f g : LowerFunction X) : f ≤ f + g := by
  intro q
  rw [f.rounded q]
  apply higher_le
  intro r hr
  have h := le_add_above f g (a := r) (b := q - r) (q := q) (by linarith)
  rwa [g.negative _ (by linarith), inf_top_eq] at h

private theorem addZero (f : LowerFunction X) : f + 0 = f := by
  apply le_antisymm _ (le_add_self _ _)
  intro q
  apply add_above_le
  intro a b hab
  rw [zero_above]
  split
  · exact inf_le_left.trans (f.antitone (by linarith))
  · simp

instance : AddCommMonoid (LowerFunction X) where
  add_assoc := assoc
  zero_add f := (comm _ _).trans (addZero f)
  add_zero := addZero
  add_comm := comm
  nsmul := nsmulRec

theorem add_mono {f g k l : LowerFunction X} (hf : f ≤ g) (hk : k ≤ l) :
    f + k ≤ g + l := by
  intro q
  apply add_above_le
  intro a b hab
  exact (inf_le_inf (hf a) (hk b)).trans (le_add_above _ _ hab.le)

instance : IsOrderedAddMonoid (LowerFunction X) where
  add_le_add_left _ _ h _ := add_mono h le_rfl

@[simp] theorem top_add (f : LowerFunction X) : ⊤ + f = ⊤ :=
  top_le_iff.mp (le_add_self _ _)

@[simp] theorem add_top (f : LowerFunction X) : f + ⊤ = ⊤ := by
  rw [add_comm, top_add]

@[simp] theorem pullback_zero (h : X →σ Y) :
    (0 : LowerFunction X).pullback h = 0 := by
  ext q
  simp only [pullback_above, zero_above]
  split <;> simp

@[simp] theorem pullback_add (h : X →σ Y) (f g : LowerFunction X) :
    (f + g).pullback h = f.pullback h + g.pullback h := by
  ext q
  simp only [pullback_above, add_above, h.map_σiSup, h.map_inf]

theorem add_supSeq (f : LowerFunction X) (g : ℕ → LowerFunction X) :
    f + supSeq g = supSeq (fun n => f + g n) := by
  apply le_antisymm
  · intro q
    apply add_above_le
    intro a b hab
    rw [supSeq_above, SigmaFrame.inf_σSup_eq]
    exact σSup_le_σSup fun n => le_add_above _ _ hab.le
  · exact supSeq_le fun n => add_mono le_rfl (le_supSeq g n)

theorem supSeq_add (f : ℕ → LowerFunction X) (g : LowerFunction X) :
    supSeq f + g = supSeq (fun n => f n + g) := by
  simp only [add_comm _ g, add_supSeq]

/-- For increasing sequences the same stage suffices for both witnesses. -/
theorem supSeq_add_supSeq {f g : ℕ → LowerFunction X} (hf : Monotone f) (hg : Monotone g) :
    supSeq f + supSeq g = supSeq (fun n => f n + g n) := by
  apply le_antisymm
  · rw [supSeq_add]
    apply supSeq_le
    intro i
    rw [add_supSeq]
    apply supSeq_le
    intro j
    exact (add_mono (hf (le_max_left i j)) (hg (le_max_right i j))).trans
      (le_supSeq (fun n => f n + g n) (max i j))
  · exact supSeq_le fun i => add_mono (le_supSeq f i) (le_supSeq g i)

/-- A nonnegative payment of c on U lowers the threshold by c there.
For a negative c the second term is redundant, as the payment is clipped to zero. -/
theorem add_step_above (f : LowerFunction X) (c : ℚ) (U : X) (q : ℚ) :
    (f + step c U).above q = f.above q ⊔ (U ⊓ f.above (q - c)) := by
  apply le_antisymm
  · apply add_above_le
    intro a b hab
    rw [step_above]
    split
    · exact le_sup_of_le_left (inf_le_left.trans (f.antitone (by linarith)))
    split
    · exact le_sup_of_le_right (le_inf inf_le_right (inf_le_left.trans (f.antitone (by linarith))))
    · simp
  · apply sup_le (le_add_self f _ q)
    rw [f.rounded (q - c), higher, inf_σiSup_eq]
    apply σiSup_le
    intro r
    split
    next h =>
      have hu : U ≤ (step c U).above (q - r) := by
        rw [step_above, ite_eq_left (by linarith : q - r < c)]
        split <;> simp
      rw [inf_comm]
      exact (inf_le_inf_left _ hu).trans (le_add_above _ _ (by linarith))
    · simp

end
end LocaleLean.LowerFunction
