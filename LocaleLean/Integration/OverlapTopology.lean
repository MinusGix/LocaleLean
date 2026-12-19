/-
Copyright (c) 2026 LocaleLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LocaleLean contributors
-/

import LocaleLean.Integration.Overlap

/-! # Two topological conditions behind universal leastness

Submaximality is stated for events in the given Boolean algebra.
Extremal disconnectedness can be tested using only the old opens.
On a powerset the two conditions have their ordinary topological meanings.
-/

namespace LocaleLean.Integration.EventTask
open SigmaCompleteLattice SigmaValuation Conditioning TailLaw ReportFamily
open SigmaSublocale (IsFitted)
noncomputable section
universe u
variable {X : Type u} [SigmaFrame X] {μ : SigmaValuation X} [IsFiniteValuation μ]
  {fit : IsFitted X}
local notation "H" => Hull μ fit
local notation "J" => embed μ fit
local notation "I" => oldInterior μ fit

/-- Every event with empty interior is closed, or equivalently
every dense event is open. -/
def Submaximal (μ : SigmaValuation X) [IsFiniteValuation μ] (fit : IsFitted X) : Prop :=
  ∀ E A : Hull μ fit, IsCompl E A → (oldInterior μ fit).box E = ⊥ →
    A ∈ Set.range (embed μ fit)

/-- Disjoint opens have disjoint closures. -/
def ExtremallyDisconnected (μ : SigmaValuation X) [IsFiniteValuation μ]
    (fit : IsFitted X) : Prop :=
  ∀ U V A C : Hull μ fit, U ∈ Set.range (embed μ fit) → V ∈ Set.range (embed μ fit) →
    Disjoint U V → IsCompl U A → IsCompl V C →
    (oldInterior μ fit).box A ⊔ (oldInterior μ fit).box C = ⊤

theorem CoversOverlap.submaximal (h : CoversOverlap μ fit) : Submaximal μ fit := by
  intro E A c zero
  exact h.closed le_rfl (by rw [zero]; exact disjoint_bot_right) c

theorem CoversOverlap.extremal (h : CoversOverlap μ fit) :
    ExtremallyDisconnected μ fit := by
  intro U V A C u v d a c
  have cov : A ⊔ C = ⊤ := by
    have pair := a.inf_sup c
    rw [disjoint_iff.mp d] at pair
    exact pair.right_unique isCompl_bot_top
  have sub : U ⊔ V ≤ (I).box A ⊔ (I).box C :=
    sup_le (le_sup_of_le_right (old_le u (c.disjoint_left_iff.mp d)))
      (le_sup_of_le_left (old_le v (a.disjoint_left_iff.mp d.symm)))
  exact top_unique ((a.sup_inf c).sup_eq_top.ge.trans (sup_le sub (h _ _ cov)))

theorem Submaximal.inside (h : Submaximal μ fit) {E A G : H} (c : IsCompl E A)
    (g : IsCompl ((I).box E) G) : A ⊓ (I).box G ≤ (I).box A := by
  have empty : (I).box (E ⊓ G) = ⊥ := by
    rw [(I).inf]
    exact bot_unique ((inf_le_inf_left _ ((I).le G)).trans g.inf_eq_bot.le)
  have old := h _ _ (c.inf_sup g.symm) empty
  have e : ((A ⊔ (I).box E) ⊓ (I).box G) = A ⊓ (I).box G := by
    rw [inf_sup_right, (g.disjoint.mono_right ((I).le G)).eq_bot, sup_bot_eq]
  apply old_le _ inf_le_left
  rw [← e]
  exact ((original fit μ).family fit).inf old (old_report G)

theorem overlap_topological_iff : CoversOverlap μ fit ↔
    Submaximal μ fit ∧ ExtremallyDisconnected μ fit := by
  refine ⟨fun h => ⟨h.submaximal, h.extremal⟩, ?_⟩
  rintro ⟨sub, ext⟩ A C cov
  obtain ⟨E, e⟩ := (hull_boolean fit).exists_isCompl A
  obtain ⟨F, f⟩ := (hull_boolean fit).exists_isCompl C
  obtain ⟨G, g⟩ := (hull_boolean fit).exists_isCompl ((I).box E)
  obtain ⟨K, k⟩ := (hull_boolean fit).exists_isCompl ((I).box F)
  have dis : Disjoint E F := by
    have c := e.sup_inf f
    rw [cov] at c
    exact disjoint_iff.mpr (c.right_unique isCompl_top_bot)
  have all := ext _ _ _ _ (old_report E) (old_report F)
    (dis.mono ((I).le E) ((I).le F)) g k
  refine (inf_top_eq (A ⊓ C)).ge.trans ?_
  rw [← all, inf_sup_left]
  exact sup_le_sup ((inf_le_inf_right _ inf_le_left).trans (sub.inside e.symm g))
    ((inf_le_inf_right _ inf_le_right).trans (sub.inside f.symm k))

end
end LocaleLean.Integration.EventTask
