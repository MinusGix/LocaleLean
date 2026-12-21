/-
Copyright (c) 2026 LocaleLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LocaleLean contributors
-/
import Mathlib.Order.BooleanSubalgebra
import Mathlib.Order.BooleanAlgebra.Basic

/-! # A topology of tests on a Boolean algebra

The Boolean elements will be complemented regions. Only some are
declared observable. Every test can be decided somewhere on every
nonempty closed part. No completeness of the Boolean algebra is used.
-/

namespace Order
structure BooleanTopology (B : Type*) [BooleanAlgebra B] where
  opens : Set B
  top : ⊤ ∈ opens
  inf : ∀ {x y}, x ∈ opens → y ∈ opens → x ⊓ y ∈ opens
  interior : B → B
  greatest : ∀ x, IsGreatest (opens ∩ Set.Iic x) (interior x)
  decide : ∀ {u}, u ∈ opens → u ≠ ⊤ → ∀ x,
    ∃ v ∈ opens, ¬ v ≤ u ∧ (v ⊓ uᶜ ≤ x ∨ v ⊓ uᶜ ≤ xᶜ)
end Order

noncomputable section
namespace Order.BooleanTopology
variable {B : Type*} [BooleanAlgebra B] (T : BooleanTopology B)
  {S : BooleanSubalgebra B} {x y z u v w : B}

/-- The largest open disjoint from a test. -/
def exterior (x : B) := T.interior xᶜ

theorem ext_open (x) : T.exterior x ∈ T.opens := (T.greatest xᶜ).1.1

theorem ext_le (x) : T.exterior x ≤ xᶜ := (T.greatest xᶜ).1.2

theorem ext_anti : Antitone T.exterior :=
  fun _ _ h => (T.greatest _).2 ⟨T.ext_open _,(T.ext_le _).trans (compl_le_compl h)⟩

theorem le_ext (o : v ∈ T.opens) : v ≤ T.exterior x ↔ Disjoint v x :=
  ⟨fun l => le_compl_iff_disjoint_right.mp (l.trans (T.ext_le x)),
    fun d => (T.greatest _).2 ⟨o,le_compl_iff_disjoint_right.mpr d⟩⟩

theorem hit (o : v ∈ T.opens) : ¬ v ≤ T.exterior x ↔ v ⊓ x ≠ ⊥ := by
  rw [T.le_ext o,disjoint_iff]

theorem le_closure (x) : x ≤ (T.exterior x)ᶜ :=
  le_compl_iff_disjoint_right.mpr ((T.le_ext (T.ext_open x)).mp le_rfl).symm

theorem ext_top_iff : T.exterior x = ⊤ ↔ x = ⊥ := by
  rw [← top_le_iff,T.le_ext T.top,disjoint_iff,top_inf_eq]

theorem decide_open (o : v ∈ T.opens) (h : v ≠ ⊥) (x : B) :
    ∃ w ∈ T.opens, w ≤ v ∧ w ≠ ⊥ ∧ (w ≤ x ∨ w ≤ xᶜ) := by
  obtain ⟨u,s,k,r⟩ := T.decide (T.ext_open v) (mt T.ext_top_iff.mp h) x
  exact ⟨u ⊓ v,T.inf s o,inf_le_right,(T.hit s).mp k,
    r.imp ((inf_le_inf_left _ (T.le_closure v)).trans ·)
      ((inf_le_inf_left _ (T.le_closure v)).trans ·)⟩

/-- Exterior of the open part left when requiring a negative answer. -/
def exclude (v x : B) := T.exterior (v ⊓ T.exterior x)

theorem exclude_le (v x : B) : T.exterior v ≤ T.exclude v x := T.ext_anti inf_le_left

theorem exclude_mono (l : x ≤ y) : T.exclude v x ≤ T.exclude v y :=
  T.ext_anti (inf_le_inf_left _ (T.ext_anti l))

/-- Disjoint tests cannot both be dense on a nonempty relatively open part. -/
theorem exclude_inf (o : v ∈ T.opens) (d : Disjoint x y) :
    T.exclude v x ⊓ T.exclude v y ≤ T.exterior v := by
  have r := T.inf (T.ext_open (v ⊓ T.exterior x)) (T.ext_open (v ⊓ T.exterior y))
  apply (T.le_ext r).mpr
  rw [disjoint_iff]
  by_contra h
  obtain ⟨w,a,l,n,k⟩ := T.decide_open (T.inf r o) h x
  have z {b : B} (i : w ≤ T.exclude v b) (j : w ≤ bᶜ) : False := by
    have m := (T.le_ext a).mp (show w ≤ T.exterior (v ⊓ T.exterior b) from i)
    exact n (bot_unique (m le_rfl (le_inf (l.trans inf_le_right)
      ((T.greatest _).2 ⟨a,j⟩))))
  exact k.elim (fun l' => z (l.trans (inf_le_left.trans inf_le_right))
    (l'.trans (le_compl_iff_disjoint_right.mpr d)))
    (z (l.trans (inf_le_left.trans inf_le_left)))

end Order.BooleanTopology
end
