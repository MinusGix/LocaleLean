/-
Copyright (c) 2026 LocaleLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LocaleLean contributors
-/
import LocaleLean.Integration.MeasuredFit

/-! # The interior operator on measured events

Faithfulness lets a countable join attain the largest possible mass below
an event. This supplies the greatest marked lower bound, even though the
original σ-frame only specifies countable joins.
-/

namespace LocaleLean.Integration.Conditioning.Presentation
open SigmaCompleteLattice
noncomputable section
universe u
variable {X Y Z W : Type u} [SigmaFrame X] [SigmaFrame Y] [SigmaFrame Z] [SigmaFrame W]
  {μ : SigmaValuation X} {ν : SigmaValuation Y} {ρ : SigmaValuation Z} {τ : SigmaValuation W}
  (p : Presentation μ ν)

theorem exists_interior (A : Y) :
    ∃ I, IsGreatest {B | B ∈ p.marking ∧ B ≤ A} I := by
  obtain ⟨I, hi, greatest⟩ := greatest_of_σSup p.faithful
    (fun B => B ∈ p.marking ∧ B ≤ A) ⟨⊥, ⟨⊥, p.map.map_bot⟩, bot_le⟩ (by
      intro f hf
      choose U hu using fun n => (hf n).1
      exact ⟨⟨σSup U, by rw [p.map.map_σSup, funext hu]⟩, σSup_le _ _ fun n => (hf n).2⟩)
  exact ⟨I, hi, fun B => greatest B⟩

def interior (A : Y) : Y := (p.exists_interior A).choose

theorem interior_spec (A : Y) :
    IsGreatest {B | B ∈ p.marking ∧ B ≤ A} (p.interior A) :=
  (p.exists_interior A).choose_spec

theorem interior_mem (A : Y) : p.interior A ∈ p.marking := (p.interior_spec A).1.1

theorem interior_le (A : Y) : p.interior A ≤ A := (p.interior_spec A).1.2

theorem le_interior {B A : Y} (h : B ∈ p.marking) (le : B ≤ A) : B ≤ p.interior A :=
  (p.interior_spec A).2 ⟨h, le⟩

theorem interior_mono : Monotone p.interior :=
  fun A _ h => p.le_interior (p.interior_mem A) ((p.interior_le A).trans h)

theorem interior_eq_iff {A : Y} : p.interior A = A ↔ A ∈ p.marking :=
  ⟨fun e => e ▸ p.interior_mem A, fun h => le_antisymm (p.interior_le A) (p.le_interior h le_rfl)⟩

@[simp] theorem interior_idem (A : Y) : p.interior (p.interior A) = p.interior A :=
  p.interior_eq_iff.mpr (p.interior_mem A)

@[simp] theorem interior_top : p.interior ⊤ = ⊤ :=
  p.interior_eq_iff.mpr ⟨⊤, p.map.map_top⟩

theorem interior_inf (A B : Y) :
    p.interior (A ⊓ B) = p.interior A ⊓ p.interior B := by
  refine le_antisymm (le_inf (p.interior_mono inf_le_left) (p.interior_mono inf_le_right))
    (p.le_interior ?_ (inf_le_inf (p.interior_le A) (p.interior_le B)))
  obtain ⟨U, hu⟩ := p.interior_mem A
  obtain ⟨V, hv⟩ := p.interior_mem B
  exact ⟨U ⊓ V, by rw [map_inf, hu, hv]⟩

theorem mapsTo_iff (q : Presentation ρ τ) (k : Y →σ W) :
    Set.MapsTo k p.marking q.marking ↔ ∀ A, k (p.interior A) ≤ q.interior (k A) := by
  constructor
  · exact fun h A => q.le_interior (h (p.interior_mem A)) (k.monotone (p.interior_le A))
  intro h A ha
  apply q.interior_eq_iff.mp
  exact le_antisymm (q.interior_le _) (by simpa only [p.interior_eq_iff.mpr ha] using h A)

theorem marking_subset_iff (q : Presentation ρ ν) :
    p.marking ⊆ q.marking ↔ p.interior ≤ q.interior := by
  constructor
  · exact fun h A => q.le_interior (h (p.interior_mem A)) (p.interior_le A)
  intro h A ha
  exact q.interior_eq_iff.mp
    (le_antisymm (q.interior_le _) ((p.interior_eq_iff.mpr ha).ge.trans (h A)))

/-- After a full round every class is observable. -/
theorem full_interior [SigmaValuation.IsFiniteValuation μ] [SigmaValuation.IsFiniteValuation ν]
    (fit : SigmaSublocale.IsFitted X) (A : Y) :
    (p.refine fit (SignedLayer.event μ)).interior A = A :=
  (p.refine fit _).interior_eq_iff.mpr ((p.comparison_bijective fit).surjective A)

/-- Implication in the observable logic is the interior of Boolean implication.
Here C is any complement of the image of U. -/
theorem interior_implication {U : X} (V : X) {C : Y} (c : IsCompl (p.map U) C) :
    IsGreatest {B | B ∈ p.marking ∧ B ⊓ p.map U ≤ p.map V}
      (p.interior (C ⊔ p.map V)) := by
  have test (B : Y) : B ⊓ p.map U ≤ p.map V ↔ B ≤ C ⊔ p.map V := by
    constructor
    · intro h
      calc
        B = B ⊓ (p.map U ⊔ C) := by rw [c.sup_eq_top, inf_top_eq]
        _ ≤ C ⊔ p.map V := by
          rw [inf_sup_left]
          exact sup_le (h.trans le_sup_right) (inf_le_right.trans le_sup_left)
    · intro h
      refine (inf_le_inf_right _ h).trans ?_
      rw [inf_comm, inf_sup_left, c.inf_eq_bot, bot_sup_eq]
      exact inf_le_right
  simp only [test]
  exact p.interior_spec _

theorem interior_negation {U : X} {C : Y} (c : IsCompl (p.map U) C) :
    IsGreatest {B | B ∈ p.marking ∧ B ⊓ p.map U ≤ ⊥} (p.interior C) := by
  simpa only [SigmaFrameHom.map_bot, sup_bot_eq] using p.interior_implication ⊥ c

include p in
/-- In particular, implication always exists on a faithful report base. -/
theorem exists_implication (hμ : Random.IsFaithful μ) (U V : X) :
    ∃ T, IsGreatest {D | D ⊓ U ≤ V} T := by
  obtain ⟨C, c⟩ := p.boolean.exists_isCompl (p.map U)
  obtain ⟨T, e⟩ := p.interior_mem (C ⊔ p.map V)
  exact ⟨T, (p.implication_iff hμ U V T).mpr (e.symm ▸ p.interior_implication V c)⟩

end
end LocaleLean.Integration.Conditioning.Presentation
