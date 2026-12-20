/-
Copyright (c) 2026 LocaleLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LocaleLean contributors
-/
import LocaleLean.Integration.IntervalLaws
import LocaleLean.Integration.ComplementLifting

/-! # Countable hit tests pass to every interval

A complemented cut removes the lower endpoint. Apply the old tests inside
that cut, then restrict those tests to it before projecting to the interval.
No countability assumption on either endpoint is needed.
-/

open Order LocaleLean.Integration
noncomputable section
namespace Order
variable {L M : Type*} [Coframe L] [Coframe M] {A B : L} {F : L → M}

namespace IntervalComparison
variable (k : IntervalComparison A B F) (m : IsCoframeMap F)

include k m in
theorem disjoint_cut {x y : L} (u : x ≤ B) (d : Disjoint A y) :
    Disjoint (F x) (F y) ↔ Disjoint x y := by
  rw [disjoint_iff,← m.map_inf,k.kill_iff m,
    inf_eq_left.mpr (inf_le_left.trans u),disjoint_iff]
  exact ⟨fun e => bot_unique (d e inf_le_right),fun e => e.le.trans bot_le⟩

include k m in
theorem hits (o : Function.Surjective F) (b : ComplementedBasis L) (h : CountableHitTests L) :
    CountableHitTests M := by
  intro y n
  obtain ⟨x,rfl⟩ := o y
  have l : ¬ x ⊓ B ≤ A := fun e => n ((k.kill_iff m x).mpr e)
  obtain ⟨v,⟨w,c⟩,r,t⟩ : ∃ v, IsComplemented v ∧ A ≤ v ∧ ¬ x ⊓ B ≤ v := by
    by_contra! j
    exact l (b _ _ j)
  have d : Disjoint A w := c.disjoint.mono_left r
  obtain ⟨D,p,a,W,u⟩ := h (x ⊓ B ⊓ w) (fun e => t (c.le_left_iff.mpr (disjoint_iff.mpr e)))
  have g := p.trans inf_le_left
  have j : D ≤ B := g.trans inf_le_right
  have z := p.trans inf_le_right
  refine ⟨F D,m.mono (g.trans inf_le_left),?_,
    fun i => m.clopens (⟨_,_,c.symm⟩ ⊓ W i),?_⟩
  · intro e
    exact a (bot_unique (d (by simpa [inf_eq_left.mpr j] using (k.kill_iff m D).mp e) z))
  intro y
  obtain ⟨y,rfl⟩ := o y
  have v : F (y ⊓ B) = F y := le_antisymm (m.mono inf_le_left)
    ((k _ _).mpr le_sup_right)
  conv => rhs; rw [← v]
  rw [k,inf_eq_left.mpr j]
  have e : D ≤ A ⊔ y ↔ D ≤ y ⊓ B ⊓ w := by
    refine ⟨fun q => le_inf (le_inf ?_ j) z,fun q =>
      ((q.trans inf_le_left).trans inf_le_left).trans le_sup_right⟩
    have f := inf_le_inf_left w q
    rw [inf_eq_right.mpr z,inf_sup_left,d.symm.eq_bot,bot_sup_eq] at f
    exact f.trans inf_le_right
  rw [e,u]
  apply forall_congr'
  intro i
  change ¬ Disjoint (y ⊓ B ⊓ w) (W i).elt ↔ ¬ Disjoint (F (y ⊓ B)) (F (w ⊓ (W i).elt))
  rw [k.disjoint_cut m inf_le_right (d.mono_right inf_le_left),disjoint_iff,disjoint_iff,
    inf_assoc]

end IntervalComparison

end Order
end
