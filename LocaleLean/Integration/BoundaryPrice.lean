/-
Copyright (c) 2026 LocaleLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LocaleLean contributors
-/
import LocaleLean.Integration.BoundaryChoice
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Tactic.Linarith

/-! # Choosing a boundary at arbitrarily small cost

Charge both the price of the test and the loss in the closure of a
remaining open part. A single supremum controls both quantities.
Only finite additivity is used in this step.
-/

noncomputable section
namespace Order.BooleanTopology
variable {B : Type*} [BooleanAlgebra B] (T : BooleanTopology B)
  {S : BooleanSubalgebra B} {x y z u v w : B}

structure Price (p : B → ℝ) : Prop where
  bot : p ⊥ = 0
  strict : StrictMono p
  modular : ∀ x y, p (x ⊔ y) + p (x ⊓ y) = p x + p y

variable {p : B → ℝ} (r : Price p)
include r

theorem Price.mono : Monotone p := r.strict.monotone

theorem Price.positive (nz : x ≠ ⊥) : 0 < p x :=
  r.bot ▸ r.strict (bot_lt_iff_ne_bot.mpr nz)

theorem Price.nonneg (x : B) : 0 ≤ p x := r.bot ▸ r.mono (bot_le (a := x))

theorem Price.sum_le (x y : B) : p (x ⊔ y) ≤ p x + p y := by
  linarith [r.modular x y,r.nonneg (x ⊓ y)]

theorem Price.disjoint (d : Disjoint x y) : p (x ⊔ y) = p x + p y := by
  simpa only [d.eq_bot,r.bot,add_zero] using r.modular x y

theorem price_increment (o : v ∈ T.opens) (d : Disjoint x y) :
    p x + p (T.exclude v x) + (p y + p (T.exclude v y) - p (T.exterior v)) ≤
      p (x ⊔ y) + p (T.exclude v (x ⊔ y)) := by
  have l : T.exclude v x ⊔ T.exclude v y ≤ T.exclude v (x ⊔ y) :=
    sup_le (T.exclude_mono le_sup_left) (T.exclude_mono le_sup_right)
  rw [r.disjoint d]
  linarith [r.modular (T.exclude v x) (T.exclude v y),r.mono l,r.mono (T.exclude_inf o d)]

theorem NowhereOn.cheap (b : T.NowhereOn S u) (o : w ∈ T.opens) (p' : w ≠ ⊥)
    (l : w ≤ u) (v : B) (a : v ∈ T.opens) {δ : ℝ} (pos : 0 < δ) :
    ∃ y ∈ S, T.Crosses w y ∧ p y + p (T.exclude v y) - p (T.exterior v) < δ := by
  let costs := {z | ∃ x ∈ S, w ⊓ T.exterior x ≠ ⊥ ∧ p x + p (T.exclude v x) = z}
  have ne : costs.Nonempty := ⟨_,⊥,BooleanSubalgebra.bot_mem,by
    rw [T.ext_top_iff.mpr (rfl : (⊥ : B) = ⊥),inf_top_eq]
    exact p',rfl⟩
  have bd : BddAbove costs := ⟨p ⊤ + p ⊤,by
    rintro _ ⟨x,_,_,rfl⟩
    exact add_le_add (r.mono le_top) (r.mono le_top)⟩
  obtain ⟨_,⟨x,m,k,rfl⟩,h⟩ := exists_lt_of_lt_csSup ne
    (show sSup costs - δ < sSup costs by linarith)
  obtain ⟨y,t,d,g,f⟩ := b.more T o l m k
  have q := le_csSup bd (show _ ∈ costs from
    ⟨_,BooleanSubalgebra.sup_mem m t,f,rfl⟩)
  exact ⟨y,t,g,by linarith [T.price_increment r a d]⟩

end Order.BooleanTopology
end
