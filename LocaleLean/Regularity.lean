/-
Copyright (c) 2026 LocaleLean contributors. All rights reserved.
Released under Apache 2.0 license.
-/
import LocaleLean.Fitted
import Mathlib.Topology.Sets.Opens
import Mathlib.Topology.Separation.Regular
import Mathlib.Topology.Bases

/-!
# Regularity and fittedness

A regular σ-locale is fitted (Simpson, Prop 4.2). We prove this for `Opens α`
when `α` is a regular second-countable topological space.

## References

* [A. Simpson, *Measure, Randomness, and Sublocales*][simpson2011], Proposition 4.2
-/

universe u

open TopologicalSpace SigmaCompleteLattice

namespace SigmaCongr

variable {α : Type u} [SigmaFrame α]

/-! ### Algebraic lemma: closedSub ≤ openSub ↔ sup = ⊤ -/

/-- `U ⊔ W = ⊤ → closedSub W ≤ openSub U`: if `a ⊓ U = b ⊓ U` then `a ⊔ W = b ⊔ W`.
Uses the distributive law `a = (a ⊓ U) ⊔ (a ⊓ W)` from `U ⊔ W = ⊤`. -/
theorem closedSub_le_openSub_of_sup_eq_top {W U : α}
    (h : U ⊔ W = ⊤) : closedSub W ≤ openSub U := by
  intro a b hab
  -- hab : a ⊓ U = b ⊓ U. Goal: a ⊔ W = b ⊔ W.
  -- Frame law: a = (a ⊓ U) ⊔ (a ⊓ W), so a ⊔ W = (a ⊓ U) ⊔ W
  have key : ∀ x : α, x ⊔ W = (x ⊓ U) ⊔ W := by
    intro x
    have hx : x = (x ⊓ U) ⊔ (x ⊓ W) := by rw [← inf_sup_left, h, inf_top_eq]
    have : (x ⊓ W) ⊔ W = W := sup_eq_right.mpr inf_le_right
    calc x ⊔ W = ((x ⊓ U) ⊔ (x ⊓ W)) ⊔ W := by rw [← hx]
      _ = (x ⊓ U) ⊔ ((x ⊓ W) ⊔ W) := by grind
      _ = (x ⊓ U) ⊔ W := by rw [this]
  show a ⊔ W = b ⊔ W; rw [key a, key b, hab]

/-- `closedSub W ≤ openSub U → U ⊔ W = ⊤`: the forward direction.
Use `a = ⊤, b = U`: both have `a ⊓ U = b ⊓ U = U`, giving `⊤ ⊔ W = U ⊔ W`. -/
theorem sup_eq_top_of_closedSub_le_openSub {W U : α}
    (h : closedSub W ≤ openSub U) : U ⊔ W = ⊤ := by
  have h1 : (openSub U).rel ⊤ U := by
    change ⊤ ⊓ U = U ⊓ U; rw [top_inf_eq, inf_idem]
  have h2 := h ⊤ U h1
  change ⊤ ⊔ W = U ⊔ W at h2; rw [top_sup_eq] at h2; exact h2.symm

/-- `closedSub W ≤ openSub U ↔ U ⊔ W = ⊤`. -/
theorem closedSub_le_openSub_iff {W U : α} :
    closedSub W ≤ openSub U ↔ U ⊔ W = ⊤ :=
  ⟨sup_eq_top_of_closedSub_le_openSub, closedSub_le_openSub_of_sup_eq_top⟩

/-- From `V ⊓ C = ⊥`: `closedSub V` implies `openSub C`.
If `a ⊔ V = b ⊔ V` then `a ⊓ C = b ⊓ C` (by the frame law + `V ⊓ C = ⊥`). -/
theorem closedSub_rel_implies_openSub_rel {V C : α}
    (h : V ⊓ C = ⊥) {a b : α} (hab : (closedSub V).rel a b) :
    (openSub C).rel a b := by
  change a ⊔ V = b ⊔ V at hab; change a ⊓ C = b ⊓ C
  -- (a ⊔ V) ⊓ C = (a ⊓ C) ⊔ (V ⊓ C) = a ⊓ C [frame law + V ⊓ C = ⊥]
  have key : ∀ x : α, (x ⊔ V) ⊓ C = x ⊓ C := by
    intro x
    rw [inf_comm, inf_sup_left, inf_comm C x, inf_comm C V, h, sup_bot_eq]
  calc a ⊓ C = (a ⊔ V) ⊓ C := (key a).symm
    _ = (b ⊔ V) ⊓ C := by rw [hab]
    _ = b ⊓ C := key b

/-! ### Well-inside -/

/-- `V` is *well-inside* `W` if there exists `C` with `V ⊓ C = ⊥` and `W ⊔ C = ⊤`. -/
def WellInside (V W : α) : Prop := ∃ C, V ⊓ C = ⊥ ∧ W ⊔ C = ⊤

end SigmaCongr

/-! ### Regularity bridge -/

namespace RegularFitted

open SigmaCongr

variable {X : Type u} [TopologicalSpace X]

/-- In a regular space, for each `x ∈ W` (open), there exists `V` well-inside `W`
with `x ∈ V`. -/
theorem exists_wellInside_of_mem [RegularSpace X] (W : Opens X)
    {x : X} (hx : x ∈ W) :
    ∃ V : Opens X, x ∈ V ∧ WellInside V W := by
  have hW_nhds : (W : Set X) ∈ nhds x := W.2.mem_nhds hx
  obtain ⟨K, hK_nhds, hK_closed, hKW⟩ := exists_mem_nhds_isClosed_subset hW_nhds
  refine ⟨⟨interior K, isOpen_interior⟩, mem_interior_iff_mem_nhds.mpr hK_nhds, ?_⟩
  refine ⟨⟨Kᶜ, hK_closed.isOpen_compl⟩, ?_, ?_⟩
  · -- interior K ⊓ Kᶜ = ⊥
    apply Opens.ext
    simp only [Opens.coe_inf, Opens.coe_bot, Opens.coe_mk]
    exact Set.eq_empty_of_forall_notMem fun y ⟨h1, h2⟩ => h2 (interior_subset h1)
  · -- W ⊔ Kᶜ = ⊤
    apply Opens.ext
    simp only [Opens.coe_sup, Opens.coe_top, Opens.coe_mk]
    exact Set.eq_univ_of_forall fun y => by
      rcases em (y ∈ K) with hK | hK
      · exact Or.inl (hKW hK)
      · exact Or.inr hK

/-- **Condition 2** (Simpson Prop 4.2.2): In a regular second-countable space,
every closed sublocale equals the sInf of its open neighbourhoods.

Proof sketch: By regularity, write W = σSup Vₙ where each Vₙ is well-inside W
with witness Cₙ. Then closedSub W ≤ openSub Cₙ (since Cₙ ⊔ W = ⊤), and
sInf ≤ openSub Cₙ ≤ closedSub Vₙ (since Vₙ ⊓ Cₙ = ⊥). By `le_closedSub_σSup`,
sInf ≤ closedSub W. -/
theorem closedSub_eq_sInf_openNeighbours [RegularSpace X] [SecondCountableTopology X]
    (W : Opens X) :
    closedSub W =
      SigmaCongr.sInf { Y | ∃ U : Opens X, closedSub W ≤ openSub U ∧ Y = openSub U } := by
  sorry

/-- **Simpson Prop 4.2**: `Opens α` is fitted for any regular second-countable space. -/
theorem isFitted_of_regularSpace [RegularSpace X] [SecondCountableTopology X] :
    IsFitted (Opens X) := by
  sorry

end RegularFitted
