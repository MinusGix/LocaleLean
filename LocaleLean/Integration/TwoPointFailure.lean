/-
Copyright (c) 2026 LocaleLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LocaleLean contributors
-/
import LocaleLean.Integration.CountableSums

/-! # How much is lost by mixing two points?

Two Boolean σ-frames, with laws equally divided between two points,
have isomorphic zero orders but nonisomorphic region lattices. Even
whether the zeros join to top changes.
-/

open LocaleLean.Integration SigmaValuation SigmaCompleteLattice
open SigmaSublocale (openSub kernel)
open scoped ENNReal
noncomputable section
namespace CountableRemainder
variable {α β : Type*}

section
variable {L M : Type*} [Lattice L] [Lattice M] [BoundedOrder L] [BoundedOrder M]

private theorem atom_axis {x : L} :
    IsAtom (x,(⊥ : M)) ↔ IsAtom x := by
  simp only [isAtom_iff_le_of_ge]
  refine ⟨fun h => ⟨fun e => h.1 (Prod.ext e rfl),fun y n k =>
    (h.2 (y,⊥) (fun e => n (congrArg Prod.fst e)) ⟨k,le_rfl⟩).1⟩,
    fun h => ⟨fun e => h.1 (congrArg Prod.fst e),fun y n k =>
      ⟨h.2 y.1 (fun e => n (Prod.ext e (bot_unique k.2))) k.1,bot_le⟩⟩⟩

private theorem axes (x : L × M) (h : IsAtom x) :
    (x.2 = ⊥ ∧ IsAtom x.1) ∨ (x.1 = ⊥ ∧ IsAtom x.2) := by
  rcases x with ⟨y,z⟩
  by_cases e : y = ⊥
  · subst y
    exact Or.inr ⟨rfl,atom_axis.mp
      ((OrderIso.prodComm.isAtom_iff _).mpr h)⟩
  have k := (h.le_iff.mp (show (y,⊥) ≤ (y,z) from ⟨le_rfl,bot_le⟩)).resolve_left
    (fun l => e (congrArg Prod.fst l))
  cases (show z = ⊥ from (congrArg Prod.snd k).symm)
  exact Or.inl ⟨rfl,atom_axis.mp h⟩

end

theorem only_one [Countable β] (x : Region α × Region β) (a : IsAtom x)
    (k : ¬ IsComplemented x) : x = (tip α,⊥) := by
  rcases axes x a with ⟨e,t⟩|⟨e,t⟩
  · refine Prod.ext (only_tip t ?_) e
    rintro ⟨W,h⟩
    exact k ⟨(W,⊤),Prod.isCompl_iff.mpr ⟨h,e.symm ▸ isCompl_bot_top⟩⟩
  have c : IsComplemented x.2 := by
    by_contra n
    exact n ((only_tip t n).symm ▸ tip_complemented _)
  obtain ⟨W,h⟩ := c
  exact (k ⟨(⊤,W),Prod.isCompl_iff.mpr ⟨e.symm ▸ isCompl_bot_top,h⟩⟩).elim

theorem different {γ δ : Type*} [Uncountable α] [Uncountable β] [Countable δ] :
    ¬ Nonempty (SigmaSublocale (Combined α β) ≃o SigmaSublocale (Combined γ δ)) := by
  rintro ⟨H⟩
  let e : Region α × Region β ≃o Region γ × Region δ :=
    SumOpens.regions.trans (H.trans SumOpens.regions.symm)
  have j (x) (h : IsAtom x) (n : ¬ IsComplemented x) : e x = (tip γ,⊥) := by
    refine only_one _ ((e.isAtom_iff _).mpr h) ?_
    rintro ⟨Y,c⟩
    obtain ⟨V,rfl⟩ := e.surjective Y
    exact n ⟨V,e.isCompl_iff.mpr c⟩
  have l : e (tip α,⊥) = (tip γ,⊥) :=
    j _ (atom_axis.mpr (tip_atom _)) (by
      rintro ⟨x,k⟩
      exact tip_not_complemented α ⟨_,(Prod.isCompl_iff.mp k).1⟩)
  have t : e (⊥,tip β) = (tip γ,⊥) :=
    j _ ((OrderIso.prodComm.isAtom_iff _).mp (atom_axis.mpr (tip_atom _))) (by
      rintro ⟨x,k⟩
      exact tip_not_complemented β ⟨_,(Prod.isCompl_iff.mp k).2⟩)
  exact (tip_atom α).ne_bot (congrArg Prod.fst (e.injective (l.trans t.symm)))

theorem failure (α β : Type*) [Uncountable α] [Uncountable β] :
    Nonempty (↥(two α β).nullPieces ≃o ↥(two (α ⊕ β) Empty).nullPieces) ∧
    sSup (two α β).nullPieces = ⊤ ∧ sSup (two (α ⊕ β) Empty).nullPieces ≠ ⊤ ∧
    ¬ Nonempty (SigmaSublocale (Combined α β) ≃o SigmaSublocale (Combined (α ⊕ β) Empty)) :=
  ⟨⟨regroup _ _⟩,total_both _ _,total_fails _ _,different⟩

end CountableRemainder
end
