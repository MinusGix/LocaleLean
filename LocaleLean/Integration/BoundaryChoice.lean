/-
Copyright (c) 2026 LocaleLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LocaleLean contributors
-/
import LocaleLean.Integration.BooleanTopology

/-! # Extending a family of disjoint tests with nonempty boundaries

When continuity fails on every open part, one can find another
test crossing a boundary while avoiding an earlier test.
-/

noncomputable section
namespace Order.BooleanTopology
variable {B : Type*} [BooleanAlgebra B] (T : BooleanTopology B)
  {S : BooleanSubalgebra B} {x y z u v w : B}

def ContinuousAt (S : BooleanSubalgebra B) (w : B) :=
  ∀ x ∈ S, w ⊓ x ∈ T.opens

def NowhereOn (S : BooleanSubalgebra B) (u : B) :=
  ∀ w ∈ T.opens, w ≤ u → w ≠ ⊥ → ¬ T.ContinuousAt S w

/-- A test that remains positive on the closure of its open exterior. -/
def Crosses (w x : B) := ¬ w ⊓ x ≤ T.exclude w x

theorem Crosses.remains (h : T.Crosses w x) : w ⊓ T.exterior x ≠ ⊥ :=
  fun z => h (le_top.trans_eq (T.ext_top_iff.mpr z).symm)

theorem continuous_of_no_crossing (o : w ∈ T.opens) (h : ∀ x ∈ S, w ⊓ x ≤ T.exclude w x) :
    T.ContinuousAt S w := by
  intro x m
  have l : w ⊓ T.exclude w x ≤ x := by
    rw [← compl_compl x,le_compl_iff_disjoint_right,disjoint_iff,compl_compl]
    rw [inf_right_comm]
    have r : w ⊓ xᶜ ⊓ T.exclude w x ≤ T.exterior w :=
      (inf_le_inf_right _ (h _ (BooleanSubalgebra.compl_mem m))).trans
        (T.exclude_inf o disjoint_compl_left)
    exact bot_unique (((T.le_ext (T.ext_open w)).mp le_rfl) r (inf_le_left.trans inf_le_left))
  rw [show w ⊓ x = w ⊓ T.exclude w x from
    le_antisymm (le_inf inf_le_left (h _ m)) (le_inf inf_le_left l)]
  exact T.inf o (T.ext_open _)

theorem NowhereOn.choice (b : T.NowhereOn S u) (o : w ∈ T.opens) (l : w ≤ u)
    (p : w ≠ ⊥) : ∃ x ∈ S, T.Crosses w x := by
  by_contra! no
  exact b w o l p (T.continuous_of_no_crossing o (fun x m => not_not.mp (no x m)))

theorem ext_sup (x y : B) : T.exterior (x ⊔ y) = T.exterior x ⊓ T.exterior y := by
  refine le_antisymm (le_inf (T.ext_anti le_sup_left) (T.ext_anti le_sup_right))
    ((T.le_ext (T.inf (T.ext_open x) (T.ext_open y))).mpr ?_)
  rw [disjoint_sup_right]
  exact ⟨((T.le_ext (T.ext_open x)).mp le_rfl).mono_left inf_le_left,
    ((T.le_ext (T.ext_open y)).mp le_rfl).mono_left inf_le_right⟩

/-- Retain the boundary inside a prescribed open and avoid any previously
chosen test whose open exterior still intersects that open. -/
theorem NowhereOn.more (b : T.NowhereOn S u) (o : w ∈ T.opens) (l : w ≤ u)
    (m : x ∈ S) (p : w ⊓ T.exterior x ≠ ⊥) :
    ∃ y ∈ S, Disjoint x y ∧ T.Crosses w y ∧ w ⊓ T.exterior (x ⊔ y) ≠ ⊥ := by
  obtain ⟨d,t,c⟩ := b.choice T (T.inf o (T.ext_open x)) (inf_le_left.trans l) p
  let y := d ⊓ xᶜ
  have r : y ≤ d := inf_le_left
  refine ⟨y,BooleanSubalgebra.inf_mem t (BooleanSubalgebra.compl_mem m),
    disjoint_compl_right.mono_right inf_le_right,?_,?_⟩
  · intro z
    have h : w ⊓ T.exterior x ⊓ d ≤ w ⊓ y := le_inf (inf_le_left.trans inf_le_left)
      (le_inf inf_le_right ((inf_le_left.trans inf_le_right).trans (T.ext_le x)))
    exact c (((h.trans z).trans (T.exclude_mono r)).trans (T.ext_anti (inf_le_inf_right _
      inf_le_left)))
  rw [T.ext_sup,← inf_assoc]
  exact ne_bot_of_le_ne_bot (c.remains T) (inf_le_inf_left _ (T.ext_anti r))

end Order.BooleanTopology
end
