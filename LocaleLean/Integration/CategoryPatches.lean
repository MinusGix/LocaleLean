/-
Copyright (c) 2026 LocaleLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LocaleLean contributors
-/
import LocaleLean.Integration.CountableStages
import LocaleLean.Integration.LocalContinuity

/-! # Simultaneous continuity below the category covering number

No countable basis is assumed. Here the second Boolean algebra
of questions is countable, while the first basis can have any size
strictly below the covering number of the meagre ideal.
-/

open Cardinal
noncomputable section
namespace Order.BooleanTopology
variable {B : Type*} [BooleanAlgebra B] (T : BooleanTopology B)
  {S : BooleanSubalgebra B} {x y z u v w : B}
variable {p : B → ℝ} (r : Price p) {ι : Type}
include r

theorem Stage.attend (ct : Countable S) (b : T.NowhereOn S u) {w : ι → B}
    (size : #ι < CategoryCover.number) (o : ∀ i, w i ∈ T.opens)
    (j : u ∈ T.opens) (n : u ≠ ⊥) :
    ∃ t : ℕ → Stage T S u p, (t 0).cap < p ⊤ ∧ (∀ i, (t i).Next (t (i+1)) ⊥) ∧
      ∀ i, ∃ k, Ensures (w i) (t k) := by
  obtain ⟨a,l,k⟩ := exists_between (r.strict (lt_top_iff_ne_top.mpr (mt T.ext_top_iff.mp n)))
  let s : Stage T S u p := ⟨u,j,le_rfl,⊥,BooleanSubalgebra.bot_mem,disjoint_bot_right,a,by
    rwa [r.bot,zero_add]⟩
  choose next step done using sequence_of_choices r ct b
  obtain ⟨x,m⟩ := CategoryCover.path s next size (fun i => Ensures (w i))
    (fun i v => done v _ (o i))
  exact ⟨CategoryCover.run s next x,k,fun _ => step _ _,m⟩

theorem category_patch (a : Limits p T.opens T.opens) (b : Limits p S Set.univ)
    (ct : Countable S) {w : ι → B} (size : #ι < CategoryCover.number)
    (o : ∀ i, w i ∈ T.opens) (base : ∀ v ∈ T.opens, ∀ z ∈ T.opens,
      (∀ i, w i ≤ v → w i ≤ z) → v ≤ z)
    (j : u ∈ T.opens) (n : u ≠ ⊥) :
    ∃ v ∈ T.opens, v ≤ u ∧ v ≠ ⊥ ∧ T.ContinuousAt S v := by
  by_contra! no
  obtain ⟨t,c,e,d⟩ := Stage.attend T r ct (show T.NowhereOn S u from no) size o j n
  obtain ⟨x,z,l,h⟩ := Stage.limit T r a b (w := fun _ => ⊥) e
  have nz : z ≠ ⊤ := fun m => c.not_ge
    (calc
      p ⊤ = p z := congrArg p m.symm
      _ ≤ p x + p z := le_add_of_nonneg_left (r.nonneg x)
      _ ≤ (t 0).cap := (h 0).2.2)
  obtain ⟨v,s,m,f⟩ := T.decide l nz x
  apply m
  apply base _ s _ l
  intro i r'
  by_contra r''
  obtain ⟨k,q⟩ := d i
  have g := split_iff.mp (q x z (h k) r'')
  exact f.elim (fun p => g.2 ((inf_le_inf_right _ r').trans p))
    (fun p => g.1 ((inf_le_inf_right _ r').trans p))

end Order.BooleanTopology
end
