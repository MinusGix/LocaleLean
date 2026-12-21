/-
Copyright (c) 2026 LocaleLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LocaleLean contributors
-/

import LocaleLean.Integration.AnswerAllocation
import LocaleLean.Integration.OppositeTests

/-! # A unique minimal solution without a weakest one

The second menu of the fan example has an old-open second answer,
so the entire overlap has old certificates. Its forced reports cannot
solve the task. The observer making the unique minimal choice therefore
fails to be a coarsening of every solution.
-/

namespace LocaleLean.Integration
open SigmaValuation SigmaCompleteLattice Conditioning TailLaw EventTask
open SigmaSublocale (IsFitted)
noncomputable section
universe u

theorem EventTask.pull_binary_trace {B L X : Type u}
    [SigmaFrame B] [SigmaFrame L] [SigmaFrame X]
    {b : X →σ B} {j : X →σ L} {f : B →σ L} {A C : B}
    (bij : Function.Bijective f) (over : ∀ U, f (b U) = j U)
    (ok : Binary (traces j (either (f A) (f C))) (f A) (f C)) :
    Binary (traces b (either A C)) A C := by
  obtain ⟨W, full, good⟩ := ok
  choose V eq using fun i => bij.2 (W i)
  refine ⟨V, bij.1 (by rw [f.map_σSup, funext eq, full, f.map_top]), fun i => ⟨?_, ?_⟩⟩
  · intro D d
    have d' : f D ∈ either (f A) (f C) := d.imp (f.monotone ·) (f.monotone ·)
    obtain ⟨U, u⟩ := (good i).1 _ d'
    exact ⟨U, bij.1 (by rw [f.map_inf, f.map_inf, eq, over, u])⟩
  have le {E} (h : W i ≤ f E) : V i ≤ E := by
    apply inf_eq_left.mp
    exact bij.1 (by rw [f.map_inf, eq, inf_eq_left.mpr h])
  exact (good i).2.imp le le

namespace Atomic.Fan

theorem unique_without_least :
    ∃ (ν : SigmaValuation (Set Ω)) (_ : IsProbabilityValuation ν)
      (fit : IsFitted X) (P : HullPlacement (base.observer.law ν) fit ν j),
      Random.IsFaithful ν ∧
      (let A := P.map limits
       let C := P.map (j away)
       A ⊔ C = ⊤ ∧
       (∃! S, minimalFor (binaryMenu A C) S) ∧
       ¬ ∃ S, IsLeast {T | Refinement _ fit T ∧ Binary T A C} S) := by
  obtain ⟨ν, prob, faith⟩ := probability Ω
  obtain ⟨fit, P, bij⟩ := realize faith
  have cov : P.map limits ⊔ P.map (j away) = ⊤ := by
    have full : limits ⊔ j away = ⊤ := by
      apply top_unique
      rintro (_ | ⟨k, m, l⟩) _
      · exact .inl trivial
      exact .inr (by intro h; cases h)
    rw [← P.map.map_sup, full, P.map.map_top]
  refine ⟨ν, prob, fit, P, faith, cov, (Allocation.unique_minimal_iff cov).mpr ?_, ?_⟩
  · have openC : P.map (j away) ∈ Set.range (embed (base.observer.law ν) fit) :=
      ⟨away, (P.over away).symm⟩
    exact (inf_le_right.trans (old_fixed.mpr openC).ge).trans le_sup_right
  rintro ⟨S, least⟩
  obtain ⟨rfl, _, solve⟩ := (least_trace_iff fit (either_lower _ _)).mp least
  exact (second_menu faith).2 (pull_binary_trace bij P.over solve)

end Atomic.Fan
end
end LocaleLean.Integration
