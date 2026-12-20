/-
Copyright (c) 2026 LocaleLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LocaleLean contributors
-/
import LocaleLean.Integration.InvariantTests
import Mathlib.Tactic.DeriveCountable

/-! # A countable invariant family around each sequence of questions

Choose predecessors as well as complements in the given algebra.
Finite expressions preserve countability without a global inverse
for the transformation.
-/

noncomputable section
namespace Order.TestAlgebra
variable {M : Type*} [CompleteLattice M] {S : Set M} {F : M → M}

inductive Expr where
  | bot
  | seed (n : ℕ)
  | flip (e : Expr)
  | previous (e : Expr)
  | meet (e d : Expr)
  | join (e d : Expr)
deriving Countable

def eval (h : TestAlgebra S) (c p : S → S) (a : ℕ → S) : Expr → S
  | .bot => ⟨⊥,h.bot⟩
  | .seed n => a n
  | .flip e => c (eval h c p a e)
  | .previous e => p (eval h c p a e)
  | .meet e d => ⟨_,h.inf (eval h c p a e).property (eval h c p a d).property⟩
  | .join e d => ⟨_,h.sup (eval h c p a e).property (eval h c p a d).property⟩

theorem countable_family (h : TestAlgebra S) (k : HasPredecessors F S) (a : ℕ → S) :
    ∃ T ⊆ S, T.Countable ∧ TestAlgebra T ∧ HasPredecessors F T ∧ ∀ i, (a i).val ∈ T := by
  choose c r using (fun x : S => (show ∃ y : S, IsCompl x.val y.val from
    (h.compl _ x.property).elim fun y m => ⟨⟨y,m.1⟩,m.2⟩))
  choose p l using (fun x : S => (show ∃ y : S, F y.val = x.val from
    (k _ x.property).elim fun y m => ⟨⟨y,m.1⟩,m.2⟩))
  let f := eval h c p a
  let T := Set.range (Subtype.val ∘ f)
  have i : T ⊆ S := by rintro _ ⟨e,rfl⟩; exact (f e).property
  refine ⟨T,i,Set.countable_range _,⟨⟨.bot,rfl⟩,?_,?_,?_,?_⟩,?_,fun n => ⟨.seed n,rfl⟩⟩
  · rintro _ _ ⟨e,rfl⟩ ⟨d,rfl⟩
    exact ⟨.meet e d,rfl⟩
  · rintro _ _ ⟨e,rfl⟩ ⟨d,rfl⟩
    exact ⟨.join e d,rfl⟩
  · rintro _ ⟨e,rfl⟩
    exact ⟨_,⟨.flip e,rfl⟩,r _⟩
  · exact fun v m => h.countable v (fun n => i (m n))
  rintro _ ⟨e,rfl⟩
  exact ⟨_,⟨.previous e,rfl⟩,l _⟩

end Order.TestAlgebra
end
