/-
Copyright (c) 2026 LocaleLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LocaleLean contributors
-/
import LocaleLean.Integration.ComplementedInterpolation
import LocaleLean.Integration.SeparateExact
import LocaleLean.Integration.UpperDecisions

/-! # Splitting adds exactly one Boolean generator

Every complemented decision after separation comes by taking old
complemented decisions on each of the two sides independently.
-/

open Order LocaleLean.Integration
noncomputable section
namespace Order.Separate
variable {L M : Type*} [Coframe L] [Coframe M] {R S : L} {U V : M}
  (e : Set.Iic R ≃o Set.Iic U) (f : Set.Iic S ≃o Set.Iic V)
  (c : IsCompl U V) (b : ComplementedBasis L) (a : CountableMeetsAt (⊥ : L))

include e b a in
theorem part_decision (d : Clopen M) :
    ∃ z : Clopen L, part e z.elt = d.elt ⊓ U := by
  let x : Set.Iic U := ⟨d.elt ⊓ U,inf_le_right⟩
  let y : Set.Iic U := ⟨d.compl ⊓ U,inf_le_right⟩
  have k : IsCompl x y := by
    apply IsCompl.of_eq
    · apply Subtype.ext
      exact (d.isCompl'.disjoint.mono inf_le_left inf_le_left).eq_bot
    apply Subtype.ext
    change d.elt ⊓ U ⊔ d.compl ⊓ U = U
    rw [← inf_sup_right,d.isCompl'.sup_eq_top,top_inf_eq]
  have h : IsCompl (e.symm x) (e.symm y) :=
    (IsCoframeMap.of_iso e.symm).isCompl k
  obtain ⟨z,l⟩ := b.iic_lift a (U := e.symm x) ⟨_,h⟩
  have w : (⟨z.elt ⊓ R,inf_le_right⟩ : Set.Iic R) = e.symm x :=
    Subtype.ext ((inf_comm _ _).trans l)
  exact ⟨z,congrArg Subtype.val ((congrArg e w).trans (e.apply_symm_apply x))⟩

include c in
theorem decision_left (x : L) : split e f x ⊓ U = part e x := by
  rw [split,inf_sup_right,inf_eq_left.mpr (part_le _ _),
    (c.symm.disjoint.mono_left (part_le _ _)).eq_bot,sup_bot_eq]

include c in
theorem decision_right (x : L) : split e f x ⊓ V = part f x := by
  rw [split,sup_comm]
  exact decision_left f e c.symm _

include c b a in
theorem two_decisions (d : Clopen M) :
    ∃ x y : Clopen L, d.elt = split e f x.elt ⊓ U ⊔ split e f y.elt ⊓ V := by
  obtain ⟨x,k⟩ := part_decision e b a d
  obtain ⟨y,l⟩ := part_decision f b a d
  exact ⟨x,y,by rw [decision_left e f c,decision_right e f c,k,l,← inf_sup_left,
    c.sup_eq_top,inf_top_eq]⟩

end Order.Separate
end
