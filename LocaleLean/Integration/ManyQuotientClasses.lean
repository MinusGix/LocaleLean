/-
Copyright (c) 2026 LocaleLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LocaleLean contributors
-/
import Mathlib.SetTheory.Cardinal.Arithmetic

/-! # Counting classes with small fibres, omitting one prescribed class -/

open Cardinal
namespace Setoid

/-- If every class has real codes and the domain is larger than the
continuum, the quotient still has full size after removing any one class. -/
theorem many_classes {ι : Type} (s : Setoid ι) (large : #(Set ℕ) < #ι)
    (small : ∀ i, Nonempty ({j // s.r j i} ↪ Set ℕ)) (skipClass : ι) :
    ∃ a : ι → ι, (∀ i, ¬ s.r (a i) skipClass) ∧ ∀ i j, i ≠ j → ¬ s.r (a i) (a j) := by
  classical
  let q := @Quotient.mk _ s
  let f (i : ι) := (small i).some
  let code (i j : ι) := if h : s.r j i then f i ⟨j,h⟩ else ∅
  let g (i : ι) := (q i,code (q i).out i)
  have inj : Function.Injective g := by
    intro i j k
    obtain ⟨u,v⟩ := Prod.mk.inj k
    rw [u] at v
    have a : s.r i (q j).out := @Quotient.exact _ s _ _ (u.trans (q j).out_eq.symm)
    have b : s.r j (q j).out := @Quotient.exact _ s _ _ (q j).out_eq.symm
    simp only [code,dite_eq_left a,dite_eq_left b] at v
    exact congrArg Subtype.val ((f _).injective v)
  have l := Cardinal.mk_le_of_injective inj
  simp only [Cardinal.mk_prod,Cardinal.lift_id] at l
  have m : #ι ≤ #(Quotient s) := (le_max_iff.mp (l.trans
    (mul_le_max_of_aleph0_le_right (aleph0_le_mk (Set ℕ))))).resolve_right large.not_ge
  obtain ⟨t⟩ := (Cardinal.le_def _ _).mp m
  have : Infinite ι := Cardinal.infinite_iff.mpr ((aleph0_le_mk _).trans large.le)
  have : Infinite (Quotient s) := Infinite.of_injective t t.injective
  have w := mk_compl_of_infinite {q skipClass} (by
    rw [mk_singleton]
    exact one_lt_aleph0.trans_le (aleph0_le_mk _))
  obtain ⟨e⟩ := (Cardinal.le_def _ _).mp (m.trans_eq w.symm)
  refine ⟨fun i => (e i).val.out,fun i a => ?_,fun i j n a => ?_⟩
  · exact (e i).property ((e i).val.out_eq.symm.trans (@Quotient.sound _ s _ _ a))
  · exact n (e.injective (Subtype.ext ((e i).val.out_eq.symm.trans
      ((@Quotient.sound _ s _ _ a).trans (e j).val.out_eq))))

end Setoid
