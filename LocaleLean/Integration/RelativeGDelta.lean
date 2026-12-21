/-
Copyright (c) 2026 LocaleLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LocaleLean contributors
-/
import LocaleLean.Integration.NullDetection
import LocaleLean.Integration.IntrinsicGDelta

/-! # Relative Gδ tests

After restricting to Y, a countable open description is computed by
intersection with Y. When a Gδ conclusion follows, that implication
already holds on a Gδ neighborhood of Y. The part beside Y can be
arbitrary throughout the second statement.
-/

namespace SigmaSublocale
variable {X : Type*} [SigmaFrame X]

/-- Restrict a countable list of open tests to a sublocale. -/
theorem comap_gdelta (Y : SigmaSublocale X) (U : ℕ → X) :
    comap Y (SigmaSublocale.iInf (fun i => openSub (Quotient.mk Y (U i)))) =
      Y ⊓ SigmaSublocale.iInf (fun i => openSub (U i)) := by
  refine le_antisymm (le_inf (comap_le _ _) (SigmaSublocale.le_iInf _ _
    (fun i => (comap_le_open _ _ _).mpr (SigmaSublocale.iInf_le _ i)))) ?_
  let A := Y ⊓ SigmaSublocale.iInf (fun i => openSub (U i))
  have sub : A ≤ Y := inf_le_left
  change A ≤ _
  rw [← comap_pushforward sub, comap_le_comap_iff]
  apply SigmaSublocale.le_iInf
  intro i
  rw [← comap_le_open, comap_pushforward]
  exact inf_le_right.trans (SigmaSublocale.iInf_le _ i)

/-- A Gδ implication valid on a sublocale already holds on a
countable intersection of its open neighborhoods. -/
theorem IsGDelta.enlarge {Y A G : SigmaSublocale X} (h : IsGDelta G)
    (fit : IsFitted X) (le : Y ⊓ A ≤ G) :
    ∃ U : ℕ → X, (∀ i, Y ≤ openSub (U i)) ∧
      SigmaSublocale.iInf (fun i => openSub (U i)) ⊓ A ≤ G := by
  let S := {W | ∃ u : X, Y ≤ openSub u ∧ W = openSub u ⊓ A}
  have init : openSub ⊤ ⊓ A ∈ S := ⟨⊤, by rw [openSub_top]; exact le_top, rfl⟩
  have sub : SigmaSublocale.sInf S ≤ G := by
    refine le_trans (le_inf (fit Y _ fun u hu => ?_) ((SigmaSublocale.sInf_le init).trans
      inf_le_right)) le
    exact (SigmaSublocale.sInf_le (show openSub u ⊓ A ∈ S from ⟨u, hu, rfl⟩)).trans inf_le_left
  obtain ⟨T,inc,ct,cover⟩ := h.dual_lindelof (show Set (SigmaSublocale X)ᵒᵈ from S) sub
  let B : Set (SigmaSublocale X) := T
  let start := openSub ⊤ ⊓ A
  obtain ⟨f,hf⟩ := ((show B.Countable from ct).insert start).exists_eq_range
    (Set.insert_nonempty _ _)
  have each (i : ℕ) : f i ∈ S := (Set.insert_subset init (show B ⊆ S from inc))
    (by rw [hf]; exact Set.mem_range_self i)
  choose U hu he using each
  refine ⟨U,hu,le_trans ?_ (show SigmaSublocale.sInf B ≤ G from cover)⟩
  apply SigmaSublocale.le_sInf
  intro W hw
  have mem := Set.mem_insert_of_mem start hw
  rw [hf] at mem
  obtain ⟨i,rfl⟩ := mem
  rw [he]
  exact inf_le_inf_right _ (SigmaSublocale.iInf_le _ i)

end SigmaSublocale
