/-
Copyright (c) 2026 LocaleLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LocaleLean contributors
-/
import LocaleLean.Integration.NullMaps

/-! # Common Gδ envelopes for all dominated finite laws

Every region is contained in a Gδ with exactly the same outer
price. The same Gδ works simultaneously for all finite laws with
smaller random core. Faithfulness makes the latter condition automatic.
-/

open SigmaSublocale
open scoped ENNReal

namespace SigmaValuation
variable {X : Type*} [SigmaFrame X] (μ : SigmaValuation X)

/-- No countability assumption on X. -/
theorem gdelta_envelope (A : SigmaSublocale X) :
    ∃ G, IsGDelta G ∧ A ≤ G ∧ μ.outerSub G = μ.outerSub A := by
  let costs := {r | ∃ u, A ≤ openSub u ∧ μ u = r}
  have ne : costs.Nonempty := ⟨_,⊤,by rw [openSub_top]; exact le_top,rfl⟩
  obtain ⟨_,_,lim,mem⟩ := exists_seq_tendsto_sInf ne (OrderBot.bddBelow costs)
  choose u sub price using mem
  let G := SigmaSublocale.iInf (fun i => openSub (u i))
  have le : A ≤ G := SigmaSublocale.le_iInf _ _ sub
  refine ⟨G,⟨u,rfl⟩,le,le_antisymm ?_ (μ.outerSub_mono le)⟩
  have low : μ.outerSub G ≤ InfSet.sInf costs := by
    refine ge_of_tendsto' lim fun i => ?_
    rw [← price i]
    exact μ.outerSub_le_of_le (SigmaSublocale.iInf_le (fun j => openSub (u j)) i)
  exact _root_.le_iInf₂ fun v h => low.trans (_root_.sInf_le ⟨v,h,rfl⟩)

variable [IsFiniteValuation μ] (fit : IsFitted X) {A B : SigmaSublocale X}
include fit

/-- Equality of prices for nested regions is tested by the closed
parts of the larger region disjoint from the smaller. -/
theorem outer_eq_iff_cuts (le : A ≤ B) :
    μ.outerSub B = μ.outerSub A ↔
    ∀ u, A ≤ openSub u → μ.outerSub (B ⊓ closedSub u) = 0 := by
  constructor
  · intro eq u sub
    have d := (openSub_isCompl_closedSub u).disjoint.mono sub
      (inf_le_right (a := B))
    have e : μ.outerSub (A ⊔ B ⊓ closedSub u) =
        μ.outerSub A + μ.outerSub (B ⊓ closedSub u) :=
      (μ.outerSubValuation fit).map_sup_of_Disjoint d
    have cost : μ.outerSub A ≠ ⊤ :=
      ne_top_of_le_ne_top (μ.measure_ne_top _) (μ.outerSub_le_top _)
    apply (ENNReal.add_right_inj cost).mp
    rw [← e,add_zero]
    exact le_antisymm ((μ.outerSub_mono (sup_le le inf_le_left)).trans eq.le)
      (μ.outerSub_mono le_sup_left)
  intro cut
  refine le_antisymm (_root_.le_iInf₂ fun u h => ?_) (μ.outerSub_mono le)
  have d := (openSub_isCompl_closedSub u).disjoint.mono_right (inf_le_right (a := B))
  have e : μ.outerSub (openSub u ⊔ B ⊓ closedSub u) =
      μ.outerSub (openSub u) + μ.outerSub (B ⊓ closedSub u) :=
    (μ.outerSubValuation fit).map_sup_of_Disjoint d
  rw [cut u h,add_zero,μ.outerSub_openSub] at e
  exact (μ.outerSub_mono (show B ≤ openSub u ⊔ B ⊓ closedSub u by
    rw [sup_inf_left,(openSub_isCompl_closedSub u).sup_eq_top,inf_top_eq]
    exact le_sup_right)).trans e.le

theorem outer_eq_of_ran_le (le : A ≤ B) (eq : μ.outerSub B = μ.outerSub A)
    (ν : SigmaValuation X) [IsFiniteValuation ν] (dom : Random.ran ν ≤ Random.ran μ) :
    ν.outerSub B = ν.outerSub A :=
  (ν.outer_eq_iff_cuts fit le).mpr fun u h => (Random.ran_le_iff_null μ fit ν).mp dom _
    ((μ.outer_eq_iff_cuts fit le).mp eq u h)

theorem common_envelope (faith : Random.IsFaithful μ) (A : SigmaSublocale X) :
    ∃ G, IsGDelta G ∧ A ≤ G ∧
      ∀ ν : SigmaValuation X, [IsFiniteValuation ν] → ν.outerSub G = ν.outerSub A := by
  obtain ⟨G,g,le,eq⟩ := μ.gdelta_envelope A
  refine ⟨G,g,le,fun ν _ => μ.outer_eq_of_ran_le fit le eq ν ?_⟩
  rw [(Random.ran_eq_top_iff μ fit).mpr faith]
  exact le_top

end SigmaValuation
