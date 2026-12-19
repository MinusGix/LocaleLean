/-
Copyright (c) 2026 LocaleLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LocaleLean contributors
-/
import LocaleLean.Integration.OnePointTasks

/-! # A limit point and countably many layers of isolated reports

A filter on the labels describes how much of each sufficiently late
layer has to be seen in a neighbourhood of the limit point. Requiring
the whole layer gives a countably based zero-dimensional space. Requiring
a cofinite part of each late layer can destroy countable basing.
-/

namespace LocaleLean.Integration.Atomic.Layers
open Filter SigmaValuation Conditioning
noncomputable section
universe u
variable {α : Type u}

abbrev Space (α : Type u) := Option (ℕ × α)
abbrev point (n : ℕ) (a : α) : Space α := some (n, a)

/-- Neighbourhoods contain a filter-large set in every sufficiently
late layer. All points away from the limit are isolated. -/
def reports (F : Filter α) : Set (Set (Space α)) :=
  {U | none ∈ U → ∀ᶠ n in atTop, ∀ᶠ a in F, point n a ∈ U}

variable (F : Filter α)

theorem away {U : Set (Space α)} (h : none ∉ U) : U ∈ reports F :=
  fun e => (h e).elim

theorem singleton_compl (x : Space α) : {x}ᶜ ∈ reports F := by
  rcases x with _ | ⟨n, a⟩
  · exact away F (fun h => h rfl)
  intro _
  apply eventually_atTop.mpr
  exact ⟨n+1, fun m le => Eventually.of_forall (fun b => by simp [point, Nat.ne_of_gt le])⟩

theorem base : OnePointBase none (reports F) := by
  refine ⟨⟨fun _ => Eventually.of_forall fun _ => Eventually.of_forall fun _ => trivial,
    ?_, ?_, singleton_compl F, ?_⟩, fun h => away F h⟩
  · intro U V u v mem
    exact ((u mem.1).and (v mem.2)).mono fun _ h => h.1.and h.2
  · intro U h mem
    obtain ⟨V, v, hx, le⟩ := h none mem
    exact (v hx).mono fun _ all => all.mono fun _ x => le x
  intro U u x hx
  by_cases h : x = none
  · subst x
    exact ⟨U, u, away F (fun no => no hx), hx, Set.Subset.rfl⟩
  exact ⟨{x}, away F (fun e => h (Eq.symm e)), singleton_compl F x,
    rfl, Set.singleton_subset_iff.mpr hx⟩

/-- Whole late layers form the original neighbourhood basis for the
principal filter on the full set of labels. -/
def tail (k : ℕ) : Set (Space α) := Set.ofPred fun
  | none => True
  | some (n, _) => k ≤ n

theorem tail_open (k) : (tail k : Set (Space α)) ∈ reports F :=
  fun _ => eventually_atTop.mpr ⟨k, fun _ le => Eventually.of_forall fun _ => le⟩

variable {F}

theorem germ_iff {U V : Set (Space α)} (v : none ∈ V) :
    GermLE (reports F) none U V ↔
      ∀ᶠ n in atTop, ∀ᶠ a in F, point n a ∈ U → point n a ∈ V := by
  constructor
  · rintro ⟨W, w, mem, le⟩
    exact (w mem).mono fun n all => all.mono fun a h hx => le ⟨hx, h⟩
  intro h
  exact ⟨{x | x ∈ U → x ∈ V}, fun _ => h, fun _ => v, fun _ hx => hx.2 hx.1⟩

/-- The original observer requiring whole late layers is countably based. -/
theorem hasBasis [Countable α] :
    Certification.HasBasis (base (⊤ : Filter α)).observer.Reports := by
  let B : ℕ ⊕ (ℕ × α) → Set (Space α)
    | .inl k => tail k
    | .inr (n, a) => {point n a}
  apply (base (⊤ : Filter α)).hasBasis B
  · rintro (k | ⟨n, a⟩)
    · exact tail_open _ k
    exact away _ (by simp [B, point])
  rintro U u (_ | ⟨n, a⟩) hx
  · obtain ⟨k, all⟩ := eventually_atTop.mp (u hx)
    refine ⟨.inl k, trivial, ?_⟩
    rintro (_ | ⟨m, b⟩) h
    · exact hx
    exact eventually_top.mp (all m h) b
  exact ⟨.inr (n, a), rfl, Set.singleton_subset_iff.mpr hx⟩

/-- On every countable instance the base and every one-bit refinement
are represented over one and the same faithful probability. -/
theorem represented [Countable α] (F : Filter α) :
    ∃ ν : SigmaValuation (Set (Space α)), IsProbabilityValuation ν ∧
      Random.IsFaithful ν ∧ (base F).observer.Arises ν ∧
        ∀ U, ((base F).split U).observer.Arises ν := by
  obtain ⟨ν, prob, faithful⟩ := probability (Space α)
  let _ : IsProbabilityValuation ν := prob
  exact ⟨ν, prob, faithful, (base F).arises faithful, fun U => ((base F).split U).arises faithful⟩

end
end LocaleLean.Integration.Atomic.Layers
