/-
Copyright (c) 2026 LocaleLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LocaleLean contributors
-/
import LocaleLean.Integration.BoundarySequence

/-! # A countable selection theorem for observable patches

In every nonempty open there is a nonempty open patch where all
members of the second Boolean algebra are observable. We do not
assume a countable basis on that second algebra.
-/

noncomputable section
namespace Order.BooleanTopology
variable {B : Type*} [BooleanAlgebra B] (T : BooleanTopology B)
  {S : BooleanSubalgebra B} {x y z u v w : B}
variable {p : B → ℝ} (r : Price p)

/-- A countable basis for separating the opens. -/
def CountablyBased :=
  ∃ w : ℕ → B, (∀ n, w n ∈ T.opens) ∧ ∀ v ∈ T.opens, ∀ z ∈ T.opens,
    (∀ n, w n ≤ v → w n ≤ z) → v ≤ z

variable (a : Limits p T.opens T.opens) (b : Limits p S Set.univ)
include r a b

theorem Stage.limit {w : ℕ → B} {t : ℕ → Stage T S u p}
    (e : ∀ n, (t n).Next (t (n + 1)) (w n)) :
    ∃ x, ∃ z ∈ T.opens, ∀ n, (t n).Safe x z := by
  have i : Monotone (fun n => (t n).chosen) :=
    monotone_nat_of_le_succ fun n => (e n).2.1
  have j : Monotone (fun n => T.exterior (t n).part) :=
    monotone_nat_of_le_succ fun n => T.ext_anti (e n).1
  have k : Antitone (fun n => (t n).cap) :=
    antitone_nat_of_succ_le fun n => (e n).2.2.1
  obtain ⟨x,_,s,g⟩ := b _ i (fun n => (t n).mem)
  obtain ⟨z,o,l,h⟩ := a _ j (fun n => T.ext_open _)
  refine ⟨x,z,o,fun n => ⟨s n,l n,?_⟩⟩
  apply le_sub_iff_add_le.mp
  apply g
  intro m
  rw [le_sub_iff_add_le,add_comm,← le_sub_iff_add_le]
  apply h
  intro q
  rw [le_sub_iff_add_le,add_comm]
  let d := max n (max m q)
  have i' : m ≤ d := (le_max_left _ _).trans (le_max_right _ _)
  have j' : q ≤ d := (le_max_right _ _).trans (le_max_right _ _)
  exact (add_le_add (r.mono (i i')) (r.mono (j j'))).trans
    ((t d).spare.le.trans (k (le_max_left _ _)))

theorem patch (base : T.CountablyBased) (o : u ∈ T.opens) (n : u ≠ ⊥) :
    ∃ v ∈ T.opens, v ≤ u ∧ v ≠ ⊥ ∧ T.ContinuousAt S v := by
  by_contra! no
  have bad : T.NowhereOn S u := no
  obtain ⟨w,k,y⟩ := base
  obtain ⟨t,c,e⟩ := Stage.sequence r bad w k o n
  obtain ⟨x,z,j,h⟩ := Stage.limit T r a b e
  have nz : z ≠ ⊤ := fun m => c.not_ge
    (calc
      p ⊤ = p z := congrArg p m.symm
      _ ≤ p x + p z := le_add_of_nonneg_left (r.nonneg x)
      _ ≤ (t 0).cap := (h 0).2.2)
  obtain ⟨v,s,d,f⟩ := T.decide j nz x
  apply d
  apply y _ s _ j
  intro i r'
  by_contra r''
  have g := split_iff.mp ((e i).2.2.2 x z (h (i + 1)) r'')
  exact f.elim (fun l => g.2 ((inf_le_inf_right _ r').trans l))
    (fun l => g.1 ((inf_le_inf_right _ r').trans l))

end Order.BooleanTopology
end
