/-
Copyright (c) 2026 LocaleLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LocaleLean contributors
-/
import LocaleLean.Integration.VanishingTests

/-! # Exiting an infinite branch of unsuccessful finite tests -/

open Order LocaleLean.Integration
noncomputable section
namespace Order
variable {L M : Type*} [Coframe L] [Coframe M] {A B : L} {F : L → M}
namespace VanishingTests

/-- Follow a failure down one of two children. The exits give a genuine
partition. Every tail of the partition still has a failed test. -/
theorem path (w : VanishingTests L) (P : Clopen L → Prop) (z : ¬ P ⊤)
    (k : ∀ x d, P (x ⊓ d) → P (x ⊓ dᶜ) → P x) :
    ∃ t : ℕ → Clopen L, (∀ i, ¬ P (t i)) ∧ Antitone t ∧
      RegionsCover (exits t) ⊤ ∧ Pairwise (fun i j => Disjoint (exits t i) (exits t j)) := by
  obtain ⟨W,h⟩ := w
  have next' (i : ℕ) (x : {x // ¬ P x}) :
      ∃ y : {x // ¬ P x}, y.val ≤ x.val ∧ (y.val ≤ W i ∨ y.val ≤ (W i)ᶜ) := by
    by_cases a : P (x.val ⊓ W i)
    · exact ⟨⟨_,fun v => x.property (k _ _ a v)⟩,inf_le_left,.inr inf_le_right⟩
    exact ⟨⟨_,a⟩,inf_le_left,.inl inf_le_right⟩
  choose m q using next'
  let t := Nat.rec (motive := fun _ => {x // ¬ P x}) ⟨⊤,z⟩ m
  have d : Antitone fun i => (t i).val := antitone_nat_of_succ_le fun i => (q i (t i)).1
  refine ⟨_,fun i => (t i).property,d,partition rfl d (fun Y l => h Y fun i => ?_)⟩
  exact ((q i (t i)).2).imp (fun v => (l (i+1)).trans v) (fun v => (l (i+1)).trans v)

theorem before {t : ℕ → Clopen L} (d : Antitone t) {i j : ℕ} (l : i < j) :
    Disjoint (t j) (exits t i) :=
  isCompl_compl.disjoint.mono (d l) inf_le_right

theorem after {t : ℕ → Clopen L} (d : Antitone t) {i j : ℕ} (l : j ≤ i) :
    exits t i ≤ t j := inf_le_left.trans (d l)

/-- Choose one successively later witness for each requirement. -/
theorem diagonal {Z : Type*} (P : ℕ → ℕ → Z → Prop)
    (h : ∀ n k, ∃ i ≥ k, ∃ x, P n i x) :
    ∃ i : ℕ → ℕ, StrictMono i ∧ ∃ x : ℕ → Z, ∀ n, P n (i n) (x n) := by
  choose w a b using h
  let i := Nat.rec (motive := fun _ => ℕ) (w 0 0) (fun n j => w (n+1) (j+1))
  have p (n) : ∃ x, P n (i n) x := by
    cases n with
    | zero => exact b 0 0
    | succ n => exact b (n+1) (i n + 1)
  choose x z using p
  exact ⟨i,strictMono_nat_of_lt_succ fun n => a (n+1) (i n + 1),x,z⟩

end VanishingTests
end Order
end
