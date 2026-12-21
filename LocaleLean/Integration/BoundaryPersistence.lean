/-
Copyright (c) 2026 LocaleLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LocaleLean contributors
-/
import LocaleLean.Integration.BoundaryPrice

/-! # Keeping a split after later refinements

Two strict inequalities make both answers possible on a basic open.
A strict upper bound on the sum of two prices makes the inequalities
persist even at the limit.
-/

noncomputable section
namespace Order.BooleanTopology
variable {B : Type*} [BooleanAlgebra B] (T : BooleanTopology B)
  {S : BooleanSubalgebra B} {x y z u v w : B}
variable {p : B → ℝ} (r : Price p)

def Split (w x z : B) := ¬ w ⊓ x ≤ z ∧ ¬ w ≤ x ⊔ z

theorem split_iff : Split w x z ↔ ¬ w ⊓ zᶜ ≤ xᶜ ∧ ¬ w ⊓ zᶜ ≤ x := by
  have l : w ⊓ zᶜ ≤ xᶜ ↔ w ⊓ x ≤ z := by
    rw [le_compl_iff_disjoint_right,disjoint_iff,inf_right_comm]
    exact (disjoint_iff.symm.trans isCompl_compl.le_left_iff.symm)
  have k : w ⊓ zᶜ ≤ x ↔ w ≤ x ⊔ z := by
    constructor
    · intro h
      conv_lhs => rw [← inf_top_eq w,← (show z ⊔ zᶜ = ⊤ from sup_compl_eq_top),inf_sup_left]
      exact sup_le (inf_le_right.trans le_sup_right) (h.trans le_sup_left)
    intro h
    exact (inf_le_inf_right _ h).trans (by
      rw [inf_sup_right,inf_compl_eq_bot,sup_bot_eq]; exact inf_le_left)
  rw [l,k]
  rfl

theorem Crosses.split (h : T.Crosses (w ⊓ v) x) (d : Disjoint v y) :
    Split w (y ⊔ x) (T.exclude v x) := by
  refine ⟨fun l => h (le_trans ?_ (l.trans ?_)),fun k => ?_⟩
  · exact inf_le_inf (inf_le_left : w ⊓ v ≤ w) le_sup_right
  · exact T.ext_anti (inf_le_inf_right _ inf_le_right)
  apply h.remains T
  rw [inf_assoc]
  have r : Disjoint (v ⊓ T.exterior x) ((y ⊔ x) ⊔ T.exclude v x) := by
    rw [disjoint_sup_right,disjoint_sup_right]
    exact ⟨⟨d.mono_left inf_le_left,((T.le_ext (T.ext_open x)).mp le_rfl).mono_left
      inf_le_right⟩,((T.le_ext (T.ext_open _)).mp le_rfl).symm⟩
  exact (r.symm.mono_left k).eq_bot

include r in
theorem persist {a : ℝ} (f : p x + p z < a) (h : Split w x z) :
    ∃ b, p x + p z < b ∧ b ≤ a ∧ ∀ y t, x ≤ y → z ≤ t → p y + p t ≤ b → Split w y t := by
  let c := p x + p (z ⊔ w ⊓ x)
  let d := p (x ⊔ z ⊔ w) + p (x ⊓ z)
  have l : p x + p z < c := add_lt_add_right
    (r.strict (lt_of_le_not_ge le_sup_left (fun k => h.1 (le_sup_right.trans k)))) _
  have m : p x + p z < d := by
    rw [← r.modular x z]
    exact add_lt_add_left
      (r.strict (lt_of_le_not_ge le_sup_left (fun k => h.2 (le_sup_right.trans k)))) _
  obtain ⟨b,j,k⟩ := exists_between (lt_min f (lt_min l m))
  obtain ⟨e,g⟩ := lt_min_iff.mp (lt_min_iff.mp k).2
  refine ⟨b,j,(lt_min_iff.mp k).1.le,fun y t u v s => ⟨fun n => ?_,fun n => ?_⟩⟩
  · exact e.not_ge ((add_le_add (r.mono u) (r.mono
      (sup_le v ((inf_le_inf_left w u).trans n)))).trans s)
  have i : d ≤ p (y ⊔ t) + p (y ⊓ t) :=
    add_le_add (r.mono (sup_le (sup_le_sup u v) n)) (r.mono (inf_le_inf u v))
  rw [r.modular] at i
  exact g.not_ge (i.trans s)

end Order.BooleanTopology
end
