/-
Copyright (c) 2026 LocaleLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LocaleLean contributors
-/
import LocaleLean.Integration.InfiniteOutside

/-! # The regions covered by countably many finite-price opens

On these regions any extension is completely determined by its
restrictions to individual finite opens. This remains true when
the whole space has no such cover.
-/

open scoped ENNReal
open SigmaCompleteLattice
noncomputable section
namespace SigmaValuation
open SigmaSublocale (openSub closedSub openSub_inf openSub_mono openSub_bot openSub_top)
open FiniteLaw
variable {X : Type*} [SigmaFrame X] {μ : SigmaValuation X}
variable {A B : SigmaSublocale X}

/-- An observable with finite price. -/
abbrev Patch (μ : SigmaValuation X) := {u : X // μ u ≠ ∞}

def patchLawAt (μ : SigmaValuation X) (u : μ.Patch) : FiniteLaw X :=
  ⟨μ.restrict u.val,μ.restrict_isFiniteValuation _ u.property⟩

theorem patchLawAt_apply (u : μ.Patch) (x : X) : μ.patchLawAt u x = μ (u.val ⊓ x) := rfl

theorem patch_support (u : μ.Patch) : (μ.patchLawAt u).carrier ≤ openSub u.val := by
  apply carrier_le.mpr
  intro a b (e : a ⊓ u.val = b ⊓ u.val)
  rw [patchLawAt_apply,patchLawAt_apply,inf_comm,e,inf_comm]

theorem sup_finite {u v : X} (h : μ u ≠ ∞) (k : μ v ≠ ∞) : μ (u ⊔ v) ≠ ∞ :=
  ne_top_of_le_ne_top (ENNReal.add_ne_top.mpr ⟨h,k⟩) (μ.map_sup _ _)

theorem directed_patches (μ : SigmaValuation X) : IsDirectedOrder μ.Patch :=
  ⟨fun x y => ⟨⟨x.val ⊔ y.val,sup_finite x.property y.property⟩,le_sup_left,le_sup_right⟩⟩

def covered (μ : SigmaValuation X) : Set (SigmaSublocale X) :=
  Order.countableHull (openSub '' {x | μ x ≠ ∞})

theorem covered_lower (μ : SigmaValuation X) : IsLowerSet μ.covered :=
  Order.countableHull_lower _

theorem covered_closed (μ : SigmaValuation X) : Order.CountablyClosed μ.covered :=
  Order.countableHull_closed _

theorem covered_finite {u : X} (f : μ u ≠ ∞) : openSub u ∈ μ.covered :=
  Order.subset_countableHull _ (Set.mem_image_of_mem _ f)

theorem covered_seq (h : A ∈ μ.covered) :
    ∃ u : ℕ → X, Monotone u ∧ (∀ n, μ (u n) ≠ ∞) ∧ A ≤ openSub (σSup u) := by
  classical
  obtain ⟨S,sub,c,l⟩ := h
  obtain ⟨g,e⟩ := (c.insert ⊥).exists_eq_range (Set.insert_nonempty _ _)
  have m (i) : g i ∈ openSub '' {x | μ x ≠ ∞} := by
    have k : g i ∈ insert ⊥ S := by rw [e]; exact Set.mem_range_self _
    rcases Set.mem_insert_iff.mp k with r|r
    · rw [r]; exact ⟨⊥,by simp,openSub_bot⟩
    exact sub r
  choose u f r using m
  have z (n) : μ (partialSup u n) ≠ ∞ := by
    induction n with
    | zero => simp
    | succ n ih => rw [partialSup_succ]; exact sup_finite (f n) ih
  refine ⟨partialSup u,partialSup_mono _,z,?_⟩
  rw [← σSup_eq_σSup_partialSup]
  apply l.trans
  apply sSup_le
  intro C b
  obtain ⟨n,rfl⟩ := (show C ∈ Set.range g by rw [← e]; exact Set.mem_insert_of_mem _ b)
  rw [← r]
  exact openSub_mono (le_σSup _ _)

theorem covered_join {u : ℕ → X} (k : ∀ n, μ (u n) ≠ ∞) :
    openSub (σSup u) ∈ μ.covered := by
  rw [SigmaSublocale.openSub_σSup,SigmaSublocale.iSup_eq_sSup]
  exact μ.covered_closed _ (Set.range_subset_iff.mpr fun n => covered_finite (k n))
    (Set.countable_range _)

theorem covered_top_iff (μ : SigmaValuation X) :
    (⊤ : SigmaSublocale X) ∈ μ.covered ↔ μ.IsSigmaFiniteValuation := by
  refine ⟨fun h => ?_,fun h => ?_⟩
  · obtain ⟨u,m,f,l⟩ := covered_seq h
    exact ⟨u,m,top_unique (SigmaSublocale.openSub_le_openSub_iff.mp (openSub_top.le.trans l)),f⟩
  obtain ⟨u,_,e,f⟩ := h.exists_cover
  simpa only [e,openSub_top] using covered_join f

/-- The actual price of a covered region is the supremum of prices
after cutting by finite opens, for every compatible law on regions. -/
theorem covered_price (h : A ∈ μ.covered) (ρ : SigmaValuation (SigmaSublocale X)) :
    ρ A = ⨆ u : μ.Patch, ρ (A ⊓ openSub u.val) := by
  obtain ⟨u,m,f,l⟩ := covered_seq h
  have e := SigmaSublocale.inf_openSub_σSup A u
  rw [inf_eq_left.mpr l,SigmaSublocale.iSup_eq_sSup] at e
  have q := (congrArg ρ e).trans (ρ.σcontinuous (f := fun i => A ⊓ openSub (u i))
    (fun _ _ b => inf_le_inf_left _ (openSub_mono (m b))))
  exact le_antisymm (q.le.trans (iSup_le fun i =>
    le_iSup (fun v : μ.Patch => ρ (A ⊓ openSub v.val)) ⟨u i,f i⟩))
    (iSup_le fun _ => ρ.mono inf_le_left)

theorem covered_observable {x : X} (h : openSub x ∈ μ.covered) :
    μ x = ⨆ u : μ.Patch, μ (u.val ⊓ x) := by
  obtain ⟨u,m,f,l⟩ := covered_seq h
  have k := SigmaSublocale.openSub_le_openSub_iff.mp l
  have e : x = σSup (fun n => u n ⊓ x) := by
    rw [← SigmaFrame.σSup_inf_eq,inf_eq_right.mpr k]
  have q := (congrArg μ e).trans (μ.σcontinuous (f := fun n => u n ⊓ x)
    (fun _ _ b => inf_le_inf_right _ (m b)))
  exact le_antisymm (q.le.trans (iSup_le fun i =>
    le_iSup (fun v : μ.Patch => μ (v.val ⊓ x)) ⟨u i,f i⟩))
    (iSup_le fun _ => μ.mono inf_le_right)

end SigmaValuation
end
