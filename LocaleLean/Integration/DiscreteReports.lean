/-
Copyright (c) 2026 LocaleLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LocaleLean contributors
-/
import LocaleLean.Integration.ObserverLattice
import LocaleLean.Integration.ExactLaws

/-! # Asking for decisions or one integer

The old reports, together with arbitrary predicates on a single label,
give a special case of adjoining decisions.
-/

namespace LocaleLean.Integration
open SigmaValuation SigmaCompleteLattice Conditioning TailLaw ReportFamily
open SigmaSublocale (IsFitted)
noncomputable section
universe u v

namespace ReportFamily
variable {X : Type u} {B : Type v} [SigmaFrame X] [SigmaFrame B]
  (b : X →σ B) (S : Set B)

def twoSided : Set B := {A | A ∈ S ∧ ∃ D ∈ S, IsCompl A D}

def decisionCore := generated b (twoSided S)

def DecisionGenerated : Prop := ReportFamily b S ∧ S ⊆ decisionCore b S

theorem decisionCore_family : ReportFamily b (decisionCore b S) :=
  generated_family b _

theorem decisionCore_mem {A D : B} (a : A ∈ S) (d : D ∈ S) (c : IsCompl A D) :
    A ∈ decisionCore b S :=
  subset_generated b _ ⟨a, D, d, c⟩

theorem decisionCore_generated : DecisionGenerated b (decisionCore b S) := by
  refine ⟨decisionCore_family _ _, generated_le (decisionCore_family _ _) ?_⟩
  rintro A ⟨a, D, d, c⟩
  exact decisionCore_mem b _ (decisionCore_mem b S a d c) (decisionCore_mem b S d a c.symm) c

variable {b S} {T : Set B}

theorem decisionCore_subset (s : ReportFamily b S) : decisionCore b S ⊆ S :=
  generated_le s fun _ h => h.1

theorem decisionCore_mono (b : X →σ B) (le : S ⊆ T) :
    decisionCore b S ⊆ decisionCore b T := by
  apply generated_le (decisionCore_family _ _)
  rintro A ⟨a, D, d, c⟩
  exact decisionCore_mem b T (le a) (le d) c

theorem decisionCore_greatest (s : ReportFamily b S) :
    IsGreatest {T | DecisionGenerated b T ∧ T ⊆ S} (decisionCore b S) :=
  ⟨⟨decisionCore_generated _ _, decisionCore_subset s⟩,
    fun _ h => h.1.2.trans (decisionCore_mono b h.2)⟩

variable (b) (a : Set ℕ →σ B)

def labelReports := generated b (Set.range a)

theorem label_decisions : DecisionGenerated b (labelReports b a) := by
  refine ⟨generated_family _ _, generated_le (decisionCore_family _ _) ?_⟩
  rintro _ ⟨D, rfl⟩
  exact decisionCore_mem _ _ (subset_generated _ _ ⟨_, rfl⟩)
    (subset_generated _ _ ⟨Dᶜ, rfl⟩) (IsCompl.of_eq
      (by rw [← a.map_inf, inf_compl_eq_bot, a.map_bot])
      (by rw [← a.map_sup, sup_compl_eq_top, a.map_top]))

theorem label_mem (i : ℕ) : a {i} ∈ labelReports b a :=
  subset_generated _ _ ⟨_, rfl⟩

theorem label_cover : σSup (fun i => a {i}) = ⊤ := by
  have eq : σSup (fun i : ℕ => ({i} : Set ℕ)) = ⊤ :=
    top_unique fun i _ => le_σSup (fun j => ({j} : Set ℕ)) i (Set.mem_singleton i)
  rw [← a.map_σSup, eq, a.map_top]

theorem label_le (s : ReportFamily b S) (mem : ∀ n : ℕ, a {n} ∈ S) : labelReports b a ⊆ S := by
  classical
  apply generated_le s
  rintro _ ⟨A, rfl⟩
  let f := fun i : ℕ => if i ∈ A then ({i} : Set ℕ) else ∅
  have eq : σSup f = A := by
    refine le_antisymm (σSup_le _ _ ?_) ?_
    · intro i
      simp only [f]
      split
      · exact Set.singleton_subset_iff.mpr ‹_›
      exact Set.empty_subset _
    intro i hi
    exact le_σSup f i (by simp [f, hi])
  rw [← eq, a.map_σSup]
  apply s.join
  intro i
  dsimp [f]
  split
  · exact mem i
  change a ⊥ ∈ S
  rw [a.map_bot, ← b.map_bot]
  exact s.old _

end ReportFamily

variable {X : Type u} [SigmaFrame X]
  {μ : SigmaValuation X} [IsFiniteValuation μ]
  (fit : IsFitted X) {S : Set (Hull μ fit)}
local notation "H" => Hull μ fit
local notation "J" => embed μ fit

theorem decisionCore_refinement (S : Set H) : Refinement μ fit (decisionCore J S) := by
  apply generated_of_decisions fit
  rintro A ⟨a, D, d, c⟩
  exact ⟨D, decisionCore_mem J _ d a c.symm, c⟩

theorem ReportFamily.DecisionGenerated.refinement (d : DecisionGenerated J S) :
    Refinement μ fit S := by
  rw [le_antisymm d.2 (decisionCore_subset d.1)]
  exact decisionCore_refinement fit S

end
end LocaleLean.Integration
