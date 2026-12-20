/-
Copyright (c) 2026 LocaleLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LocaleLean contributors
-/
import LocaleLean.Integration.BoundaryExact
import LocaleLean.Integration.NoExactJoins

/-! # Recovering regions by their intersections with singular boundaries

Inside a rare region, countably many tests for a nonempty subpiece
can be split simultaneously by one probability event. Both sides of
the event then support the chosen subpiece. No infinite distribution
of intersections over joins of arbitrary regions is used.
-/

open scoped ENNReal
open SigmaCompleteLattice
noncomputable section
namespace SigmaValuation.FiniteLaw
variable {X : Type*} [SigmaFrame X]
  {μ ν ρ τ : FiniteLaw X} {A B : SigmaSublocale X}
open LocaleLean.Integration Order
namespace Band
variable {Y : Type*} [SigmaFrame Y] {a b : Clopen (SigmaSublocale X)}
  {g : CompleteLatticeHom (Band Y) (Band X)}
variable (f : Random.IsFaithful μ.val)
include f

/-- All tests meeting the chosen part can be split by one event. -/
theorem inside_boundary {D : SigmaSublocale X}
    (r : IsRare A) (u : D ≤ A)
    (W : ℕ → Clopen (SigmaSublocale X))
    (test : ∀ Y, D ≤ Y ↔ ∀ i, ¬ Disjoint Y (W i).elt) :
    ∃ U : Band X, D ≤ U.boundary := by
  obtain ⟨g,p,q,z⟩ := sequence_missing (basis_regions X) (complemented_ccc f) r
  have y : ∀ i, D ≤ (g i).compl := fun i => u.trans (z i)
  have t (i j : ℕ) : ∃ a ≥ j, ¬ Disjoint (g a).elt (W i).elt :=
    PartitionSum.frequently q le_top y (W i) ((test D).mp le_rfl i) j
  obtain ⟨S,h⟩ := split_infinite_rows _ t
  let U := ⨆ i ∈ S, mark X (g i)
  have l (i) (m : i ∈ S) : mark X (g i) ≤ U := le_iSup₂_of_le i m le_rfl
  have b (j) (m : j ∉ S) : mark X (g j) ≤ Uᶜ := by
    apply le_compl_iff_le_compl.mpr
    refine iSup₂_le fun i a => le_compl_iff_disjoint_right.mpr ?_
    exact (p (show i ≠ j from fun d => m (d ▸ a))).map (mark X)
  refine ⟨U,le_inf ((test _).mpr ?_) ((test _).mpr ?_)⟩
  · intro i s
    obtain ⟨j,m,o⟩ := (h i).1
    exact o (s.mono_left ((support_mark f _).ge.trans (support_mono (l j m))))
  intro i s
  obtain ⟨j,m,o⟩ := (h i).2
  exact o (s.mono_left ((support_mark f _).ge.trans (support_mono (b j m))))

theorem boundary_hits (basis : SigmaFrame.HasCountableBasis X) (r : IsRare A) (m : A ≠ ⊥) :
    ∃ U : Band X, ¬ Disjoint A U.boundary := by
  obtain ⟨D,u,n,W,k⟩ := hitTests_regions basis _ m
  obtain ⟨U,t⟩ := inside_boundary f r u W k
  exact ⟨U,fun h => n (bot_unique (h u t))⟩

/-- An element is recovered by cutting it with the family of boundaries
whenever the null regions detect nonemptiness. -/
theorem boundary_cuts (basis : SigmaFrame.HasCountableBasis X)
    (fit : SigmaSublocale.IsFitted X) (det : μ.val.NullDetects) (A : SigmaSublocale X) :
    (⨆ U : Band X, A ⊓ U.boundary) = A := by
  refine le_antisymm (iSup_le fun _ => inf_le_left) ((basis_regions X) _ _ ?_)
  rintro V ⟨C,k⟩ l
  apply k.le_left_iff.mpr
  rw [disjoint_iff]
  by_contra n
  obtain ⟨Z,s,m,z⟩ := det _ n
  obtain ⟨U,h⟩ := boundary_hits f basis ((Random.null_iff_rare _ fit f _).mp z) m
  exact h (disjoint_iff.mpr (bot_unique (k.disjoint
    ((inf_le_inf_right U.boundary (s.trans inf_le_left)).trans
      ((le_iSup _ U).trans l)) (inf_le_left.trans (s.trans inf_le_right)))))

end Band
end SigmaValuation.FiniteLaw
end
