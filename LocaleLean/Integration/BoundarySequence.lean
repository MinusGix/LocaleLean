/-
Copyright (c) 2026 LocaleLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LocaleLean contributors
-/
import LocaleLean.Integration.BoundaryPersistence

/-! # A sequence attending to each basic open

The selected tests and discarded open parts increase. The upper
bounds on the sum of their prices decrease. Each step ensures that
the basic open under consideration is either discarded or split,
even after passing to an upper bound within the final price limit.
-/

noncomputable section
namespace Order.BooleanTopology
variable {B : Type*} [BooleanAlgebra B] (T : BooleanTopology B)
  {S : BooleanSubalgebra B} {x y z u v w : B}
variable {p : B → ℝ} (r : Price p)

structure Stage (T : BooleanTopology B) (S : BooleanSubalgebra B) (u : B) (p : B → ℝ) where
  part : B
  obs : part ∈ T.opens
  le : part ≤ u
  chosen : B
  mem : chosen ∈ S
  disc : Disjoint part chosen
  cap : ℝ
  spare : p chosen + p (T.exterior part) < cap

namespace Stage
variable {T} {s t : Stage T S u p}

def Safe (s : Stage T S u p) (x z : B) :=
  s.chosen ≤ x ∧ T.exterior s.part ≤ z ∧ p x + p z ≤ s.cap

def Next (s t : Stage T S u p) (w : B) :=
  t.part ≤ s.part ∧ s.chosen ≤ t.chosen ∧ t.cap ≤ s.cap ∧
    ∀ x z, t.Safe x z → ¬ w ≤ z → Split w x z

include r in
theorem step (b : T.NowhereOn S u) (s : Stage T S u p) (w : B) (o : w ∈ T.opens) :
    ∃ t, s.Next t w ∧ t.part = s.part ⊓ T.exterior t.chosen := by
  by_cases m : w ⊓ s.part = ⊥
  · exact ⟨s,⟨le_rfl,le_rfl,le_rfl,fun _ _ h n =>
      (n (((T.le_ext o).mpr (disjoint_iff.mpr m)).trans h.2.1)).elim⟩,
      (inf_eq_left.mpr ((T.le_ext s.obs).mpr s.disc)).symm⟩
  obtain ⟨y,k,j,l⟩ := b.cheap T r (T.inf o s.obs) m (inf_le_right.trans s.le) _ s.obs
    (sub_pos.mpr s.spare)
  have e := j.split T s.disc
  have a : p (s.chosen ⊔ y) + p (T.exclude s.part y) < s.cap := by
    linarith [r.sum_le s.chosen y]
  obtain ⟨c,f,g,h⟩ := persist r a e
  have d : Disjoint (s.part ⊓ T.exterior y) (s.chosen ⊔ y) :=
    disjoint_sup_right.mpr ⟨s.disc.mono_left inf_le_left,
      ((T.le_ext (T.ext_open y)).mp le_rfl).mono_left inf_le_right⟩
  exact ⟨⟨_,T.inf s.obs (T.ext_open y),inf_le_left.trans s.le,_,
      BooleanSubalgebra.sup_mem s.mem k,d,c,f⟩,⟨inf_le_left,le_sup_left,g,
    fun x z a _ => h x z a.1 a.2.1 a.2.2⟩,by
      change s.part ⊓ T.exterior y = s.part ⊓ T.exterior (s.chosen ⊔ y)
      rw [T.ext_sup,← inf_assoc,inf_eq_left.mpr ((T.le_ext s.obs).mpr s.disc)]⟩

include r in
theorem next (b : T.NowhereOn S u) (s : Stage T S u p) (w : B) (o : w ∈ T.opens) :
    ∃ t, s.Next t w :=
  (step r b s w o).imp (fun _ j => j.1)

include r in
theorem sequence (b : T.NowhereOn S u) (w : ℕ → B) (o : ∀ n, w n ∈ T.opens)
    (j : u ∈ T.opens) (n : u ≠ ⊥) :
    ∃ t : ℕ → Stage T S u p, (t 0).cap < p ⊤ ∧ ∀ i, (t i).Next (t (i+1)) (w i) := by
  obtain ⟨a,l,k⟩ := exists_between (r.strict (lt_top_iff_ne_top.mpr (mt T.ext_top_iff.mp n)))
  let s : Stage T S u p := ⟨u,j,le_rfl,⊥,BooleanSubalgebra.bot_mem,disjoint_bot_right,a,by
    rwa [r.bot,zero_add]⟩
  choose step e using fun i z => next r b z (w i) (o i)
  exact ⟨Nat.rec s step,k,fun i => e i _⟩

end Stage

/-- Realization with no increase in price at a countable limit. -/
def Limits (p : B → ℝ) (source target : Set B) :=
  ∀ f : ℕ → B, Monotone f → (∀ n, f n ∈ source) →
    ∃ x ∈ target, (∀ n, f n ≤ x) ∧ ∀ b : ℝ, (∀ n, p (f n) ≤ b) → p x ≤ b

end Order.BooleanTopology
end
