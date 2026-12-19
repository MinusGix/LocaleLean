/-
Copyright (c) 2026 LocaleLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LocaleLean contributors
-/
import LocaleLean.Integration.AtomicObservers

/-! # Minimal and least solutions at one non-isolated point

Suppose every point except p is isolated and individually solvable.
Every solution contains the decision of some good region containing p.
Comparing such decisions reverses inclusion of the germs at p. This
classifies both minimal solutions and the existence of a least one.
-/

namespace LocaleLean.Integration.Atomic
open Conditioning SigmaValuation
noncomputable section
universe u
variable {α : Type u} {p : α} {S T : Set (Set α)} {P : Set α → Prop}

/-- A family of original reports with just one possibly non-isolated point. -/
structure OnePointBase (p : α) (S : Set (Set α)) : Prop extends ClopenBasis S where
  away {U} : p ∉ U → U ∈ S

/-- Local inclusion after restriction to some original neighbourhood of p. -/
def GermLE (S : Set (Set α)) (p : α) (U V : Set α) : Prop :=
  ∃ W ∈ S, p ∈ W ∧ U ∩ W ⊆ V

/-- A solving topology above the original reports. In the one-point
setting every finer topology has a clopen basis. -/
def Solver (S : Set (Set α)) (P : Set α → Prop) (T : Set (Set α)) : Prop :=
  S ⊆ T ∧ ClopenBasis T ∧ Covers T P

namespace OnePointBase

/-- Even an arbitrary observation interior above this base has a
clopen basis. It automatically passes both representation tests. -/
theorem finer (s : OnePointBase p S) (sub : S ⊆ T) (I : ObservationInterior (Set α))
    (fixed : ∀ V, I.box V = V ↔ V ∈ T) : ClopenBasis T := by
  refine ⟨(fixed _).mp I.top, fun {U V} u v => (fixed _).mp ?_, ?_,
    fun x => sub (s.singleton x), ?_⟩
  · exact (I.inf U V).trans (congrArg₂ (· ⊓ ·) ((fixed _).mpr u) ((fixed _).mpr v))
  · intro U h
    apply (fixed _).mp
    refine le_antisymm (I.le _) (fun x hx => ?_)
    obtain ⟨W, w, mem, le⟩ := h x hx
    exact I.greatest ((fixed _).mpr w) le mem
  intro U u x hx
  by_cases h : x = p
  · subst x
    exact ⟨U, u, sub (s.away (fun miss => miss hx)), hx, Set.Subset.rfl⟩
  exact ⟨{x}, sub (s.away (fun he => h (Eq.symm he))), sub (s.singleton x),
    rfl, Set.singleton_subset_iff.mpr hx⟩

theorem split_le_iff (s : OnePointBase p S) {U V : Set α} (u : p ∈ U) (v : p ∈ V) :
    splitBy S U ⊆ splitBy S V ↔ GermLE S p V U := by
  constructor
  · intro le
    obtain ⟨W, w, hx, sub⟩ := le (splitBy.yes s.toClopenBasis U) p u
    exact ⟨W, w, hx, fun y hy => sub y hy.2 (iff_of_true hy.1 v)⟩
  rintro ⟨W, w, mem, le⟩
  apply splitBy.least (s.split V) (splitBy.old V) _ (splitBy.old V (s.away (fun h => h u)))
  apply (s.split V).local_mem
  intro x hx
  by_cases h : x = p
  · subst x
    exact ⟨_, (s.split V).inter (splitBy.yes s.toClopenBasis V) (splitBy.old V w),
      ⟨v, mem⟩, le⟩
  exact ⟨{x}, splitBy.old V (s.away (fun e => h (Eq.symm e))), rfl,
    Set.singleton_subset_iff.mpr hx⟩

variable [Countable α] [Nonempty α]

/-- Each good neighbourhood gives a one-bit solution. -/
theorem split_solver (s : OnePointBase p S) (isolated : ∀ x, x ≠ p → P {x})
    {U : Set α} (u : p ∈ U) (ok : P U) : Solver S P (splitBy S U) := by
  refine ⟨splitBy.old U, s.split U, covers_iff.mpr (fun x => ?_)⟩
  by_cases h : x = p
  · subst x
    exact ⟨_, splitBy.yes s.toClopenBasis U, u, ok⟩
  exact ⟨{x}, splitBy.old U (s.away (fun e => h (Eq.symm e))), rfl, isolated x h⟩

/-- Every solution contains a one-bit solution, since the other side
of any reported neighbourhood of p was already open. -/
theorem contains_split (s : OnePointBase p S) (sol : Solver S P T) :
    ∃ U : Set α, p ∈ U ∧ P U ∧ splitBy S U ⊆ T := by
  obtain ⟨U, u, mem, ok⟩ := covers_iff.mp sol.2.2 p
  exact ⟨U, mem, ok, splitBy.least sol.2.1 sol.1 u (sol.1 (s.away (fun h => h mem)))⟩

/-- Minimal solutions are exactly the decisions of maximal good germs. -/
theorem minimal_iff (s : OnePointBase p S) (isolated : ∀ x, x ≠ p → P {x}) :
    Minimal (Solver S P) T ↔ ∃ U, p ∈ U ∧ P U ∧ T = splitBy S U ∧
      ∀ V, p ∈ V → P V → GermLE S p U V → GermLE S p V U := by
  constructor
  · intro h
    obtain ⟨U, u, good, le⟩ := s.contains_split h.1
    have eq : T = splitBy S U :=
      Set.Subset.antisymm (h.2 (s.split_solver isolated u good) le) le
    refine ⟨U, u, good, eq, fun V v ok sub => ?_⟩
    subst T
    exact (s.split_le_iff u v).mp (h.2 (s.split_solver isolated v ok)
      ((s.split_le_iff v u).mpr sub))
  rintro ⟨U, u, good, rfl, maximal⟩
  refine ⟨s.split_solver isolated u good, fun {R} r sub => ?_⟩
  obtain ⟨V, v, ok, le⟩ := s.contains_split r
  have larger := (s.split_le_iff v u).mp (le.trans sub)
  exact ((s.split_le_iff u v).mpr (maximal V v ok larger)).trans le

/-- A least solving refinement exists exactly when one good neighbourhood
contains every other good neighbourhood as a germ. -/
theorem least_iff (s : OnePointBase p S) (isolated : ∀ x, x ≠ p → P {x}) :
    (∃ T, IsLeast {T | Solver S P T} T) ↔
      ∃ U, p ∈ U ∧ P U ∧ ∀ V, p ∈ V → P V → GermLE S p V U := by
  constructor
  · rintro ⟨T, t, least⟩
    obtain ⟨U, u, ok, sub⟩ := s.contains_split t
    exact ⟨U, u, ok, fun V v good => (s.split_le_iff u v).mp
      (sub.trans (least (a := _) (s.split_solver isolated v good)))⟩
  rintro ⟨U, u, ok, largest⟩
  refine ⟨_, s.split_solver isolated u ok, ?_⟩
  intro T t
  obtain ⟨V, v, good, sub⟩ := s.contains_split t
  exact ((s.split_le_iff u v).mpr (largest V v good)).trans sub

/-- For finite-union-closed good regions, every minimal solution is least. -/
theorem minimal_isLeast (s : OnePointBase p S) (isolated : ∀ x, x ≠ p → P {x})
    (union : ∀ U V, P U → P V → P (U ∪ V)) (h : Minimal (Solver S P) T) :
    IsLeast {T | Solver S P T} T := by
  obtain ⟨U, u, ok, rfl, maximal⟩ := (s.minimal_iff isolated).mp h
  refine ⟨h.1, ?_⟩
  intro R sol
  obtain ⟨V, v, good, sub⟩ := s.contains_split sol
  apply Set.Subset.trans _ sub
  apply (s.split_le_iff u v).mpr
  obtain ⟨W, w, mem, le⟩ := maximal (U ∪ V) (.inl u) (union _ _ ok good)
    ⟨_, s.full, trivial, fun _ hx => .inl hx.1⟩
  exact ⟨W, w, mem, fun _ hx => le ⟨.inr hx.1, hx.2⟩⟩

end OnePointBase
end
end LocaleLean.Integration.Atomic
