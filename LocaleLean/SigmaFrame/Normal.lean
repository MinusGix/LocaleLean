/-
Copyright (c) 2026 LocaleLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LocaleLean contributors
-/
import LocaleLean.SigmaFrame.Cozero

/-! # Normality of regular σ-frames

The argument for regular Lindelöf locales in Picado–Pultr VII.2.2
uses two countable covers. Here regularity supplies them directly.
Use the given separators in place of pseudocomplements.
-/

open SigmaCompleteLattice
namespace IsRegularσFrame
variable {α : Type*} [SigmaFrame α] [IsRegularσFrame α]

private theorem pieces (a : α) :
    ∃ x y : ℕ → α, Monotone x ∧ σSup x = a ∧
      (∀ i, x i ⊓ y i = ⊥) ∧ ∀ i, a ⊔ y i = ⊤ := by
  obtain ⟨f, hf, eq⟩ := exists_rather_below a
  let x : ℕ → α := Nat.rec (f 0) fun n u => u ⊔ f (n+1)
  have h (i) : RatherBelow (x i) a := by
    induction i with
    | zero => exact hf 0
    | succ i ih =>
      have u := ih.sup_congr (hf (i+1))
      rw [sup_idem] at u
      exact u
  have inc : Monotone x := monotone_nat_of_le_succ fun _ => le_sup_left
  have full : σSup x = a := by
    refine le_antisymm (σSup_le x _ fun n => (h n).le_of_distrib) ?_
    rw [eq]
    apply σSup_le
    rintro (_ | n)
    · exact le_σSup x 0
    exact le_sup_right.trans (le_σSup x (n+1))
  unfold RatherBelow at h
  choose y d t using h
  exact ⟨x, y, inc, full, d, t⟩

/-- Disjoint open shrinkings of a two-element cover. -/
theorem normal {a b : α} (top : a ⊔ b = ⊤) :
    ∃ u v : α, u ⊓ v = ⊥ ∧ b ⊔ u = ⊤ ∧ a ⊔ v = ⊤ := by
  obtain ⟨x, p, mono, eq, d, t⟩ := pieces a
  obtain ⟨y, q, inc, e, c, w⟩ := pieces b
  let U (n) := x n ⊓ q n
  let V (n) := y n ⊓ p n
  refine ⟨σSup U, σSup V, ?_, ?_, ?_⟩
  · apply bot_unique
    rw [SigmaFrame.σSup_inf_eq]
    apply σSup_le
    intro i
    rw [SigmaFrame.inf_σSup_eq]
    apply σSup_le
    intro j
    rcases le_total i j with h | h
    · exact (inf_le_inf (inf_le_left.trans (mono h)) inf_le_right).trans (d j).le
    rw [inf_comm]
    exact (inf_le_inf (inf_le_left.trans (inc h)) inf_le_right).trans (c i).le
  · apply top_unique
    rw [← top]
    refine sup_le ?_ le_sup_left
    rw [← eq]
    apply σSup_le
    intro i
    have g : x i ≤ b ⊔ U i := by
      rw [show U i = x i ⊓ q i from rfl, sup_inf_left, w, inf_top_eq]
      exact le_sup_right
    exact g.trans (sup_le_sup le_rfl (le_σSup U i))
  · apply top_unique
    rw [← top]
    refine sup_le le_sup_left ?_
    rw [← e]
    apply σSup_le
    intro i
    have g : y i ≤ a ⊔ V i := by
      rw [show V i = y i ⊓ p i from rfl, sup_inf_left, t, inf_top_eq]
      exact le_sup_right
    exact g.trans (sup_le_sup le_rfl (le_σSup V i))

theorem interpolates {a b : α} (h : RatherBelow a b) :
    ∃ c, RatherBelow a c ∧ RatherBelow c b := by
  obtain ⟨d, ad, bd⟩ := h
  obtain ⟨c, e, ce, dc, be⟩ := normal bd
  exact ⟨c, ⟨d, ad, (sup_comm _ _).trans dc⟩, e, ce, be⟩

theorem completelyBelow_iff {a b : α} :
    CompletelyBelow a b ↔ RatherBelow a b :=
  ⟨fun h => h.ratherBelow,
    fun h => ⟨RatherBelow, h, fun _ _ g => g, fun _ _ g => interpolates g⟩⟩

theorem cozero (a : α) : IsCozero a := by
  obtain ⟨f, h, e⟩ := exists_rather_below a
  exact ⟨f, fun n => completelyBelow_iff.mpr (h n), e⟩

/-- A theorem to avoid a typeclass search cycle with the converse. -/
theorem completelyRegular (α : Type*) [SigmaFrame α] [IsRegularσFrame α] :
    IsCompletelyRegularσFrame α := ⟨cozero⟩

end IsRegularσFrame
