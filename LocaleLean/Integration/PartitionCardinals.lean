/-
Copyright (c) 2026 LocaleLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LocaleLean contributors
-/
import LocaleLean.Integration.PartitionIsomorphisms

/-! # Unmarked classification by the cardinalities of the blocks -/

noncomputable section
open Cardinal
namespace CountableRemainder.PartitionEvents
universe w
variable {α β : Type w} {ι κ : Type*} (u : α → ι) (v : β → κ)

theorem fiber_le (k : Large v) (e : α ≃ β) (j : ι ≃ κ) (a : Agrees u v e j) (i) :
    #(fibers u i) ≤ #(fibers v (j i)) := by
  let D := {x | v (e x) ≠ j (u x)}
  have l : fibers u i ⊆ e.symm '' fibers v (j i) ∪ D := by
    intro x m
    apply or_iff_not_imp_right.mpr
    intro n
    exact ⟨e x,(not_not.mp n).trans (congrArg j (show u x = i from m)),e.symm_apply_apply _⟩
  have t : ℵ₀ ≤ #(fibers v (j i)) :=
    le_of_not_ge fun r => k _ (Set.countable_coe_iff.mp (mk_le_aleph0_iff.mp r))
  refine (mk_le_mk_of_subset l).trans ((mk_union_le _ _).trans ?_)
  rw [mk_image_eq e.symm.injective,add_eq_left t
    ((mk_le_aleph0_iff.mpr (Set.Countable.to_subtype a)).trans t)]

theorem cardinals (h : Large u) (k : Large v) (e : α ≃ β) (j : ι ≃ κ) (a : Agrees u v e j)
    (i) : #(fibers u i) = #(fibers v (j i)) := by
  have l := fiber_le v u h e.symm j.symm (reverse u v e j a) (j i)
  rw [j.symm_apply_apply] at l
  exact le_antisymm (fiber_le _ _ k _ _ a _) l

theorem exact_assignment (j : ι ≃ κ)
    (m : ∀ i, #(fibers u i) = #(fibers v (j i))) :
    ∃ e : α ≃ β, ∀ x, v (e x) = j (u x) := by
  let g := fun i => Classical.choice (Cardinal.eq.mp (m i))
  let F : (Σ i, {x // u x = i}) ≃ (Σ i, {x // v x = i}) := Equiv.sigmaCongr j g
  refine ⟨(Equiv.sigmaFiberEquiv u).symm.trans
    (F.trans (Equiv.sigmaFiberEquiv v)),fun x => ?_⟩
  exact (g (u x) ⟨x,rfl⟩).property

theorem cardinal_iff [Countable ι] [Countable κ] (h : Large u) (k : Large v) :
    Nonempty (Region u ≃o Region v) ↔
      ∃ j : ι ≃ κ, ∀ i, #(fibers u i) = #(fibers v (j i)) := by
  rw [isomorphic_iff u v h k]
  refine ⟨fun ⟨e,j,a⟩ => ⟨j,cardinals _ _ h k e j a⟩,?_⟩
  rintro ⟨j,t⟩
  obtain ⟨e,p⟩ := exact_assignment _ _ j t
  exact ⟨e,j,Set.countable_empty.mono fun x n => (n (p x)).elim⟩

end CountableRemainder.PartitionEvents
end
