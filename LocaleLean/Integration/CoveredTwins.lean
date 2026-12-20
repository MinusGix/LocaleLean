/-
Copyright (c) 2026 LocaleLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LocaleLean contributors
-/
import LocaleLean.Integration.PartitionPrices

/-! # Two uncomplemented positive atoms and the same covering zero order

Fix an uncountable cardinal for the first block. Let the second run
through uncountable cardinals up to the first. The total zero order
is constant, and the second cardinal is an unmarked lattice invariant.
-/

open Cardinal
noncomputable section
namespace CountableRemainder.CoveredTwins
open PartitionEvents
universe w
variable (A B C : Type w)

def assign : A ⊕ B → Bool := Sum.elim (fun _ => false) (fun _ => true)

abbrev space := PartitionEvents.Region (assign A B)
abbrev zeroOrder := ↥(balanced (assign A B)).val.nullPieces

theorem left_size : #(fibers (assign A B) false) = #A := by
  let f : A → fibers (assign A B) false := fun x => ⟨Sum.inl x,rfl⟩
  refine (mk_congr (Equiv.ofBijective f ⟨fun x y k => Sum.inl.inj (congrArg Subtype.val k),
    ?_⟩)).symm
  rintro ⟨(x|y),k⟩
  · exact ⟨x,rfl⟩
  exact (Bool.false_ne_true (Eq.symm k)).elim

theorem right_size : #(fibers (assign A B) true) = #B := by
  let f : B → fibers (assign A B) true := fun y => ⟨Sum.inr y,rfl⟩
  refine (mk_congr (Equiv.ofBijective f ⟨fun x y k => Sum.inr.inj (congrArg Subtype.val k),
    ?_⟩)).symm
  rintro ⟨(x|y),k⟩
  · exact (Bool.false_ne_true k).elim
  exact ⟨y,rfl⟩

variable [Uncountable A] [Uncountable B]

theorem large : Large (assign A B) := by
  intro i c
  have l := mk_le_aleph0_iff.mpr c.to_subtype
  cases i
  · rw [left_size] at l
    exact aleph0_lt_mk.not_ge l
  rw [right_size] at l
  exact aleph0_lt_mk.not_ge l

theorem covers : sSup (balanced (assign A B)).val.nullPieces = ⊤ :=
  (total _).mpr (large _ _)

omit [Uncountable B] in
def zeros (l : #B ≤ #A) : zeroOrder A B ≃o Small A :=
  (nulls _).symm.trans (rename ((Cardinal.eq.mp (show #(A ⊕ B) = #A by
    rw [mk_sum,lift_id,lift_id,add_eq_left (aleph0_le_mk A) l])).some))

variable [Uncountable C]

omit [Uncountable B] [Uncountable C] in
theorem same (l : #B ≤ #A) (m : #C ≤ #A) : Nonempty (zeroOrder A B ≃o zeroOrder A C) :=
  ⟨(zeros A B l).trans (zeros A C m).symm⟩

theorem types : Nonempty (space A B ≃o space A C) ↔ #B = #C := by
  rw [cardinal_iff _ _ (large A B) (large A C)]
  constructor
  · rintro ⟨j,k⟩
    have t := k true
    rw [right_size] at t
    cases e : j true
    · have d : j false = true := Bool.eq_true_of_not_eq_false fun n =>
        Bool.false_ne_true (j.injective (n.trans e.symm))
      have w := k false
      rw [e,left_size] at t
      rw [d,left_size,right_size] at w
      exact t.trans w
    rwa [e,right_size] at t
  intro h
  refine ⟨Equiv.refl _,fun i => ?_⟩
  cases i <;> simp only [Equiv.refl_apply,left_size,right_size,h]

/-- A specific pair in ZFC with no continuum hypothesis. -/
theorem concrete :
    Nonempty (zeroOrder (Set ℝ) ℝ ≃o zeroOrder (Set ℝ) (Set ℝ)) ∧
    ¬ Nonempty (space (Set ℝ) ℝ ≃o space (Set ℝ) (Set ℝ)) ∧
    sSup (balanced (assign (Set ℝ) ℝ)).val.nullPieces = ⊤ ∧
    sSup (balanced (assign (Set ℝ) (Set ℝ))).val.nullPieces = ⊤ := by
  have l : #ℝ < #(Set ℝ) := by rw [mk_set]; exact cantor _
  have : Uncountable (Set ℝ) := aleph0_lt_mk_iff.mp (aleph0_lt_mk.trans l)
  exact ⟨same _ _ _ l.le le_rfl,fun e => l.ne ((types _ _ _).mp e),covers _ _,covers _ _⟩

end CountableRemainder.CoveredTwins
end
