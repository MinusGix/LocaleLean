/-
Copyright (c) 2026 LocaleLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LocaleLean contributors
-/
import LocaleLean.Integration.PatchUniqueness

/-! # Cutting by arbitrary intersections of closed sublocales

In a σ-sublocale lattice a fixed region distributes over countable
joins precisely when its disjoint regions are closed under countable
joins. Every meet of closed sublocales passes this test by the
Lindelöf property of the dual frame.
-/

open SigmaCompleteLattice
open SigmaSublocale (openSub closedSub openSub_mono)
noncomputable section
namespace SigmaValuation
variable {X : Type*} [SigmaFrame X] {A R : SigmaSublocale X}

def Distributes (R : SigmaSublocale X) :=
  ∀ f : ℕ → SigmaSublocale X, σSup f ⊓ R = σSup (fun i => f i ⊓ R)

theorem distributes_iff : Distributes R ↔
    ∀ f : ℕ → SigmaSublocale X, (∀ i, Disjoint (f i) R) → Disjoint (σSup f) R := by
  refine ⟨fun h f d => disjoint_iff.mpr ?_,fun h f => ?_⟩
  · rw [h]
    exact bot_unique (σSup_le _ _ fun i => (disjoint_iff.mp (d i)).le)
  apply le_antisymm _ (σSup_le _ _ fun i => inf_le_inf_right _ (le_σSup _ _))
  apply Order.BoundedJoinIdeal.complemented_separate
  rintro B ⟨C,k⟩ l
  apply k.le_left_iff.mpr
  have m (i) := k.le_left_iff.mp ((le_σSup (fun j => f j ⊓ R) i).trans l)
  have d : Disjoint (σSup f ⊓ C) R := by
    rw [cut_sup k.symm]
    apply h
    exact fun i => by rw [disjoint_iff,inf_right_comm]; exact disjoint_iff.mp (m i)
  rw [disjoint_iff,inf_right_comm]
  exact (disjoint_iff.mp d)

variable {ι : Type*} (v : ι → X)

def closedMeet := ⨅ i, closedSub (v i)

theorem meet_le_closed (i) : closedMeet v ≤ closedSub (v i) := iInf_le _ i

theorem disjoint_of_cover (f : ℕ → ι) (l : A ≤ openSub (σSup (v ∘ f))) :
    Disjoint A (closedMeet v) :=
  (openSub_isCompl_closedSub _).disjoint.mono l
    (SigmaSublocale.le_closedSub_σSup _ _ fun i => meet_le_closed v (f i))

theorem cover_of_disjoint [Nonempty ι] (d : Disjoint A (closedMeet v)) :
    ∃ f : ℕ → ι, A ≤ openSub (σSup (v ∘ f)) := by
  let g := fun i => A ⊓ closedSub (v i)
  have glb : IsGLB (Set.range g) ⊥ := by
    refine ⟨fun _ _ => bot_le,fun B h => ?_⟩
    obtain ⟨j⟩ := ‹Nonempty ι›
    have t (i) : B ≤ A ⊓ closedSub (v i) := h (Set.mem_range_self i)
    exact (le_inf ((t j).trans inf_le_left) (le_iInf fun i => (t i).trans inf_le_right)).trans
      (disjoint_iff.mp d).le
  obtain ⟨S,sub,c,k⟩ := SigmaSublocale.countableMeets_bot _ glb
  obtain ⟨j⟩ := ‹Nonempty ι›
  obtain ⟨w,e⟩ := (c.insert (g j)).exists_eq_range (Set.insert_nonempty _ _)
  have l (n) : ∃ i, g i = w n := (Set.insert_subset (Set.mem_range_self j) sub)
    (e.symm ▸ Set.mem_range_self n)
  choose f h using l
  refine ⟨f,(openSub_isCompl_closedSub _).le_left_iff.mpr (disjoint_iff.mpr (bot_unique ?_))⟩
  apply k.2
  intro B b
  obtain ⟨n,rfl⟩ := e.subset (Set.mem_insert_of_mem _ b)
  rw [← h]
  exact inf_le_inf_left _ (SigmaSublocale.closedSub_σSup_le _ n)

theorem closedMeet_distributes : Distributes (closedMeet v) := by
  cases isEmpty_or_nonempty ι with
  | inl h =>
    have k : closedMeet v = ⊤ := top_unique (le_iInf fun i => isEmptyElim i)
    exact fun f => by simp [k]
  | inr h =>
    apply distributes_iff.mpr
    intro f d
    choose u l using fun i => cover_of_disjoint v (d i)
    obtain ⟨w,e⟩ := exists_surjective_nat (ℕ × ℕ)
    let r n := u (w n).1 (w n).2
    apply disjoint_of_cover v r
    apply σSup_le
    intro i
    refine (l i).trans (openSub_mono (σSup_le _ _ fun j => ?_))
    obtain ⟨n,k⟩ := e (i,j)
    simpa only [Function.comp_apply,r,k] using le_σSup (v ∘ r) n

end SigmaValuation
end
