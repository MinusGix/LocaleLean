/-
Copyright (c) 2026 LocaleLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LocaleLean contributors
-/
import LocaleLean.Integration.AtomicObservers
import LocaleLean.Integration.TaskRefinements

/-! # Comparing tests on a single region

For a countable atomic observer, retain the old topology on D and make
its complement discrete. This is the largest family restricting to old
reports on D. It still has a clopen basis.
-/

namespace LocaleLean.Integration.Atomic
open Conditioning EventTask
noncomputable section
universe u
variable {α : Type u} {S : Set (Set α)}

namespace ClopenBasis
variable (s : ClopenBasis S) (D : Set α)

theorem trace_iff {U : Set α} :
    U ∈ traces s.observer.incl {D} ↔
      ∀ x ∈ U, x ∈ D → ∃ V ∈ S, x ∈ V ∧ V ∩ D ⊆ U := by
  constructor
  · intro h x hx hd
    obtain ⟨V, eq⟩ := h D rfl
    change U ∩ D = V.val ∩ D at eq
    exact ⟨V.val, (s.fixed _).mp V.property,
      (show x ∈ V.val ∩ D from eq ▸ (show x ∈ U ∩ D from ⟨hx, hd⟩)).1,
      eq.ge.trans Set.inter_subset_left⟩
  intro h E he
  rw [show E = D from he]
  let A := U ∪ Dᶜ
  refine ⟨⟨_, s.observer.idem A⟩, ?_⟩
  change U ∩ D = s.observer.box A ∩ D
  ext x
  constructor
  · rintro ⟨mem, d⟩
    obtain ⟨V, v, hx, le⟩ := h x mem d
    refine ⟨⟨V, v, hx, ?_⟩, d⟩
    intro y hy
    by_cases hd : y ∈ D
    · exact .inl (le ⟨hy, hd⟩)
    exact .inr hd
  rintro ⟨inside, d⟩
  exact ⟨(s.observer.le _ inside).resolve_right (fun c => c d), d⟩

theorem trace_basis : ClopenBasis (traces s.observer.incl {D}) := by
  let T := traces s.observer.incl {D}
  have old : S ⊆ T := fun U u => (trace_family s.observer.incl {D}).old ⟨U, (s.fixed _).mpr u⟩
  refine ⟨old s.full, (trace_family s.observer.incl {D}).inf, ?_, fun x => old (s.singleton x), ?_⟩
  · intro U h
    apply (s.trace_iff D).mpr
    intro x hx hd
    obtain ⟨W, w, mem, sub⟩ := h x hx
    obtain ⟨V, v, hit, le⟩ := (s.trace_iff D).mp w x mem hd
    exact ⟨V, v, hit, le.trans sub⟩
  intro U u x hx
  by_cases d : x ∈ D
  · obtain ⟨W, w, hit, le⟩ := (s.trace_iff D).mp u x hx d
    obtain ⟨V, v, c, mem, sub⟩ := s.basis w hit
    refine ⟨V ∩ D, (s.trace_iff D).mpr ?_, (s.trace_iff D).mpr ?_,
      ⟨mem, d⟩, (Set.inter_subset_inter_left _ sub).trans le⟩
    · exact fun y hy _ => ⟨V, v, hy.1, Set.Subset.rfl⟩
    exact fun y hy hd => ⟨_, c, fun hv => hy ⟨hv, hd⟩, fun z hz h => hz.1 h.1⟩
  refine ⟨{x}, (s.trace_iff D).mpr ?_, old (s.singleton x), rfl,
    Set.singleton_subset_iff.mpr hx⟩
  rintro _ (rfl : _ = x) hd
  exact (d hd).elim

theorem trace_D : D ∈ traces s.observer.incl {D} :=
  (s.trace_iff D).mpr fun _ _ _ => ⟨_, s.full, trivial, Set.inter_subset_right⟩

theorem trace_away {U : Set α} (d : Disjoint U D) : U ∈ traces s.observer.incl {D} :=
  (s.trace_iff D).mpr fun _ hx hd => (Set.disjoint_left.mp d hx hd).elim

end ClopenBasis

end
end LocaleLean.Integration.Atomic
