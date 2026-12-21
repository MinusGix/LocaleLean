/-
Copyright (c) 2026 LocaleLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LocaleLean contributors
-/
import LocaleLean.Integration.CountableChoices
import LocaleLean.Integration.BoundarySequence

/-! # A countably branching choice of stages

The chosen test determines the new open part within a fixed stage.
The cap can be lowered to a rational number. Thus countably many
choices cover all requirements, regardless of the size of the basis.
-/

open Cardinal
noncomputable section
namespace Order.BooleanTopology
variable {B : Type*} [BooleanAlgebra B] (T : BooleanTopology B)
  {S : BooleanSubalgebra B} {x y z u v w : B}
variable {p : B → ℝ} (r : Price p)
namespace Stage
variable {T} {s t : Stage T S u p}

def Ensures (w : B) (t : Stage T S u p) :=
  ∀ x z, t.Safe x z → ¬ w ≤ z → Split w x z

def Candidate (s : Stage T S u p) := {q : Stage T S u p × ℚ //
  s.Next q.1 ⊥ ∧ q.1.part = s.part ⊓ T.exterior q.1.chosen ∧ q.1.cap = (q.2 : ℝ)}

theorem stage_eq (a : s.part = t.part) (b : s.chosen = t.chosen) (c : s.cap = t.cap) :
    s = t := by
  cases s
  cases t
  cases a
  cases b
  cases c
  rfl

theorem countable_candidates (ct : Countable S) (s : Stage T S u p) : Countable s.Candidate := by
  let encode := fun q : s.Candidate => ((⟨q.val.1.chosen,q.val.1.mem⟩ : S),q.val.2)
  apply Function.Injective.countable (f := encode)
  intro a b e
  have m : a.val.1.chosen = b.val.1.chosen := congrArg (fun k => k.1.val) e
  have n : a.val.2 = b.val.2 := congrArg (fun k : S × ℚ => k.2) e
  exact Subtype.ext (Prod.ext (stage_eq (by rw [a.property.2.1,b.property.2.1,m]) m
    (by rw [a.property.2.2,b.property.2.2,n])) n)

include r

theorem candidate (b : T.NowhereOn S u) (s : Stage T S u p) (o : w ∈ T.opens) :
    ∃ q : s.Candidate, Ensures w q.val.1 := by
  obtain ⟨t,⟨l,k,j,a⟩,e⟩ := step r b s w o
  obtain ⟨q,z,f⟩ := exists_rat_btwn t.spare
  let v : Stage T S u p := {t with cap := q,spare := z}
  have m : s.Next v ⊥ := ⟨l,k,f.le.trans j,fun _ _ _ n => (n bot_le).elim⟩
  exact ⟨⟨(v,q),m,e,rfl⟩,fun x z' h n => a x z' ⟨h.1,h.2.1,h.2.2.trans f.le⟩ n⟩

theorem sequence_of_choices (ct : Countable S) (b : T.NowhereOn S u)
    (s : Stage T S u p) :
    ∃ t : ℕ → Stage T S u p, (∀ n, s.Next (t n) ⊥) ∧
      ∀ w ∈ T.opens, ∃ n, Ensures w (t n) := by
  let := countable_candidates ct s
  let : Nonempty s.Candidate := (candidate r b s T.top).nonempty
  obtain ⟨t,k⟩ := exists_surjective_nat s.Candidate
  refine ⟨fun n => (t n).val.1,fun n => (t n).property.1,fun w o => ?_⟩
  obtain ⟨q,a⟩ := candidate r b s o
  obtain ⟨n,rfl⟩ := k q
  exact ⟨n,a⟩

end Stage
end Order.BooleanTopology
end
