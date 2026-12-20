/-
Copyright (c) 2026 LocaleLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LocaleLean contributors
-/
import LocaleLean.Integration.TestCofinality
import Mathlib.SetTheory.Cardinal.Regular

/-! # Countable cofinality distinguishes two notions of test size

In an order admitting lower bounds of countable sets, the coinitiality
is either one or has uncountable cofinality. Thus an uncountable test
number of countable cofinality is strictly smaller than the coinitiality.
-/

open Cardinal
universe u
noncomputable section
namespace Order
variable {P : Type u} [PartialOrder P] {ι : Type u} {κ : Cardinal.{u}}

theorem initial_segment (κ : Cardinal.{u}) (a : ℵ₀ ≤ κ) (i : κ.ord.ToType) :
    #(Set.Iic i) < κ := by
  have h : (#κ.ord.ToType).ord = Ordinal.type (α := κ.ord.ToType) (· < ·) := by
    rw [mk_ord_toType,Ordinal.type_toType]
  exact (mk_Iic_lt i h (a.trans_eq (mk_ord_toType _).symm)).trans_eq (mk_ord_toType _)

theorem CountableLowerBounds.large (l : CountableLowerBounds P) (a : ℵ₀ ≤ cof Pᵒᵈ) :
    ℵ₀ < (cof Pᵒᵈ).ord.cof := by
  let c := cof Pᵒᵈ
  obtain ⟨S,h,e⟩ := exists_cof_eq Pᵒᵈ
  obtain ⟨w⟩ := Cardinal.eq.mp ((mk_ord_toType c).trans e.symm)
  let f (i : c.ord.ToType) := (w i).val
  have m (j : c.ord.ToType) : ∃ x : Pᵒᵈ, ∀ i ≤ j, ¬ x ≤ f i := by
    by_contra! q
    have d : IsCofinal (f '' Set.Iic j) := by
      intro x
      obtain ⟨i,u,k⟩ := q x
      exact ⟨_,Set.mem_image_of_mem _ u,k⟩
    exact (initial_segment c a j).not_ge ((cof_le d).trans mk_image_le)
  choose x p using m
  obtain ⟨D,v,d⟩ := exists_cof_eq c.ord.ToType
  rw [Ordinal.cof_toType] at d
  by_contra! z
  have t : D.Countable := mk_le_aleph0_iff.mp (d.le.trans z)
  obtain ⟨y,r⟩ := l _ (t.image (fun j => (x j).ofDual))
  obtain ⟨s,k,u⟩ := h (OrderDual.toDual y)
  obtain ⟨i,b⟩ := w.surjective ⟨s,k⟩
  obtain ⟨j,q,o⟩ := v i
  have g : x j ≤ OrderDual.toDual y := r (Set.mem_image_of_mem _ q)
  exact p j i o ((g.trans u).trans_eq (congrArg Subtype.val b.symm))

theorem CountableLowerBounds.strict (l : CountableLowerBounds P)
    (a : ℵ₀ ≤ κ) (c : κ.ord.cof ≤ ℵ₀)
    (n : ∀ τ < κ, ¬ SigmaGenBound τ P) :
    κ < cof Pᵒᵈ := by
  by_contra! t
  rcases t.eq_or_lt with e|m
  · have d := l.large (a.trans_eq e.symm)
    rw [e] at d
    exact d.not_ge c
  exact n _ m (SigmaGenBound.of_cof le_rfl)

end Order
end
