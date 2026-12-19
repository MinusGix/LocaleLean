/-
Copyright (c) 2026 LocaleLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LocaleLean contributors
-/

import LocaleLean.Integration.ExactException
import LocaleLean.SigmaSublocale.Lindelof

/-! # Empty inverse images have countable witnesses

On a fitted base any sublocale removed by any refinement is contained
in a removed Gδ sublocale. The witness can be chosen simultaneously
for a countable list of refinements.
-/

namespace SigmaSublocale
variable {X Y : Type*} [SigmaFrame X] [SigmaFrame Y]

theorem IsGDelta.iInf {G : ℕ → SigmaSublocale X} (h : ∀ n, (G n).IsGDelta) :
    (SigmaSublocale.iInf G).IsGDelta := by
  choose U e using h
  let V := fun n => U (Nat.pairEquiv.symm n).1 (Nat.pairEquiv.symm n).2
  refine ⟨V, le_antisymm ?_ ?_⟩
  · apply SigmaSublocale.le_iInf
    intro n
    exact (SigmaSublocale.iInf_le _ (Nat.pairEquiv.symm n).1).trans
      ((e _).le.trans (SigmaSublocale.iInf_le _ (Nat.pairEquiv.symm n).2))
  apply SigmaSublocale.le_iInf
  intro i
  rw [e]
  apply SigmaSublocale.le_iInf
  intro j
  simpa only [V, Equiv.symm_apply_apply] using
    SigmaSublocale.iInf_le (fun n => openSub (V n)) (Nat.pairEquiv (i,j))

/-- The pullback needs only countably many of the neighborhoods
of Z to identify bottom with top. -/
theorem removed_gdelta (fit : IsFitted X) (b : X →σ Y) {Z : SigmaSublocale X}
    (h : pullback b Z = ⊥) :
    ∃ G, IsGDelta G ∧ Z ≤ G ∧ pullback b G = ⊥ := by
  let S : Set (SigmaSublocale Y) := {W | ∃ U, Z ≤ openSub U ∧ W = openSub (b U)}
  have le : SigmaSublocale.sInf S ≤ ⊥ :=
    ((pullback_eq_sInf_openSub_of_fitted fit b Z).symm.trans h).le
  obtain ⟨T, sub, ct, t⟩ := isLindelof_sigmaSublocale_dual
    (α := Y) (show Set (SigmaSublocale Y)ᵒᵈ from S) le
  let W := openSub (b ⊤)
  have w : W ∈ S := ⟨⊤, by rw [openSub_top]; exact le_top, rfl⟩
  let T' : Set (SigmaSublocale Y) := T
  obtain ⟨f, ef⟩ := (Set.Countable.insert W (show T'.Countable from ct)).exists_eq_range
    (Set.insert_nonempty _ _)
  have all (i) : f i ∈ S := by
    have q : f i ∈ insert W T' := by rw [ef]; exact Set.mem_range_self i
    rcases Set.mem_insert_iff.mp q with a | a
    · rw [a]; exact w
    exact sub a
  choose U hu eq using all
  let G := SigmaSublocale.iInf fun n => openSub (U n)
  refine ⟨G, ⟨U, rfl⟩, SigmaSublocale.le_iInf _ _ hu, bot_unique ?_⟩
  have a : pullback b G ≤ SigmaSublocale.sInf T' := by
    apply SigmaSublocale.le_sInf
    intro A ha
    have mem := Set.mem_insert_of_mem W ha
    rw [ef] at mem
    obtain ⟨i, rfl⟩ := mem
    rw [eq, ← pullback_openSub]
    exact pullback_mono _ (SigmaSublocale.iInf_le _ i)
  exact a.trans t

/-- A countable list of potentially very different refinements all
removing Z also removes a single common Gδ enlargement of Z. -/
theorem removed_gdelta_family (fit : IsFitted X)
    {T : ℕ → Type*} [∀ i, SigmaFrame (T i)] (b : ∀ i, X →σ T i)
    {Z : SigmaSublocale X} (h : ∀ i, pullback (b i) Z = ⊥) :
    ∃ G, IsGDelta G ∧ Z ≤ G ∧ ∀ i, pullback (b i) G = ⊥ := by
  choose G g le e using fun n => removed_gdelta fit (b n) (h n)
  exact ⟨SigmaSublocale.iInf G, IsGDelta.iInf g, SigmaSublocale.le_iInf _ _ le,
    fun i => bot_unique ((pullback_mono _ (SigmaSublocale.iInf_le G i)).trans (e i).le)⟩

/-- The old sublocales with empty inverse image are precisely the
sublocales contained in Z. -/
def RemovesExactly (b : X →σ Y) (Z : SigmaSublocale X) : Prop :=
  ∀ A, pullback b A = ⊥ ↔ A ≤ Z

theorem RemovesExactly.isGDelta {b : X →σ Y} {Z : SigmaSublocale X}
    (h : RemovesExactly b Z) (fit : IsFitted X) : Z.IsGDelta := by
  obtain ⟨G, g, le, e⟩ := removed_gdelta fit b ((h Z).mpr le_rfl)
  exact le_antisymm le ((h G).mp e) ▸ g

end SigmaSublocale
