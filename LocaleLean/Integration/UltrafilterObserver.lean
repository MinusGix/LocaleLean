/-
Copyright (c) 2026 LocaleLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LocaleLean contributors
-/

import LocaleLean.Integration.OverlapTopology
import LocaleLean.Integration.SplitBoundary
import LocaleLean.Integration.OppositeTests
import LocaleLean.Integration.OnePointTasks

/-! # Universal least observers without universal promotion

A countable probability space with a single non-isolated point
whose neighbourhoods are given by a free ultrafilter. This tests
the basis hypothesis in the equivalence between the two questions.
-/

namespace LocaleLean.Integration.Atomic
open SigmaValuation Conditioning EventTask Filter
open SigmaSublocale (IsFitted)
noncomputable section
universe u

theorem ClopenBasis.realize {α : Type u} [Countable α] [Nonempty α]
    {S : Set (Set α)} (s : ClopenBasis S)
    {ν : SigmaValuation (Set α)} [IsFiniteValuation ν] (faith : Random.IsFaithful ν) :
    ∃ (fit : IsFitted s.observer.Reports)
      (P : HullPlacement (s.observer.law ν) fit ν s.observer.incl), Function.Bijective P.map := by
  obtain ⟨dense, sep⟩ := (s.observer.arises_iff faith (by infer_instance)).mp (s.arises faith)
  let p := s.observer.presentation faith (by infer_instance) dense
  let fit := s.observer.fitted faith sep
  exact ⟨fit, p.toHull fit, p.toHull_bijective fit⟩

namespace Ultralimit

abbrev Ω := Option ℕ

def reports : Set (Set Ω) := {U | none ∈ U → {n | some n ∈ U} ∈ hyperfilter ℕ}

theorem singleton_compl (x : Ω) : {x}ᶜ ∈ reports := by
  cases x with
  | none => exact fun h => (h rfl).elim
  | some n =>
    intro _
    simp only [Set.mem_compl_iff, Set.mem_singleton_iff, Option.some.injEq]
    exact (Set.finite_singleton n).compl_mem_hyperfilter

theorem away {U : Set Ω} (h : none ∉ U) : U ∈ reports := fun mem => (h mem).elim

theorem base : OnePointBase none reports := by
  refine ⟨⟨fun _ => univ_mem, ?_, ?_, singleton_compl, ?_⟩, fun h => away h⟩
  · intro U V u v p
    exact inter_mem (u p.1) (v p.2)
  · intro U h p
    obtain ⟨V, v, mem, sub⟩ := h none p
    exact mem_of_superset (v mem) fun _ e => sub e
  intro U u x hx
  by_cases h : x = none
  · subst x
    exact ⟨U, u, away (fun e => e hx), hx, Set.Subset.rfl⟩
  exact ⟨{x}, away (fun e => h (Eq.symm e)), singleton_compl x,
    rfl, Set.singleton_subset_iff.mpr hx⟩

theorem missing : ({none} : Set Ω) ∉ reports := by
  intro h
  have bad : ∅ ∈ hyperfilter ℕ := by simpa using h rfl
  exact (Set.finite_empty.notMem_hyperfilter bad).elim

theorem one_open {A C : Set Ω} (cov : A ⊔ C = ⊤) : A ∈ reports ∨ C ∈ reports := by
  rcases (hyperfilter ℕ).mem_or_compl_mem {n | some n ∈ A} with yes | no
  · exact .inl fun _ => yes
  refine .inr fun _ => mem_of_superset no fun n h => ?_
  have mem : some n ∈ A ∪ C := cov.ge (Set.mem_univ _)
  exact mem.resolve_left h

abbrev X := base.observer.Reports
abbrev j : X →σ Set Ω := base.observer.incl

theorem example_law :
    ∃ (ν : SigmaValuation (Set Ω)) (_ : IsProbabilityValuation ν) (fit : IsFitted X),
      Random.IsFaithful ν ∧ CoversOverlap (base.observer.law ν) fit ∧
        ¬ Function.Surjective (embed (base.observer.law ν) fit) ∧
        ¬ Certification.BinaryPromotion X ∧ ¬ Certification.HasBasis X := by
  obtain ⟨ν, prob, faith⟩ := probability Ω
  obtain ⟨fit, P, bij⟩ := base.toClopenBasis.realize faith
  let b := embed (base.observer.law ν) fit
  have old (U : Set Ω) (u : U ∈ reports) : P.map U ∈ Set.range b :=
    ⟨⟨U, (base.fixed _).mpr u⟩, (P.over _).symm⟩
  have overlap : CoversOverlap (base.observer.law ν) fit := by
    intro A C cov
    obtain ⟨U, rfl⟩ := bij.2 A
    obtain ⟨V, rfl⟩ := bij.2 C
    have full : U ⊔ V = ⊤ := bij.1 (by rw [P.map.map_sup, cov, P.map.map_top])
    rcases one_open full with u | v
    · exact (inf_le_left.trans (old_fixed.mpr (old _ u)).ge).trans le_sup_left
    exact (inf_le_right.trans (old_fixed.mpr (old _ v)).ge).trans le_sup_right
  have no : ¬ Function.Surjective b := by
    intro onto
    obtain ⟨U, eq⟩ := onto (P.map {none})
    have e : U.val = {none} := bij.1 ((P.over U).trans eq)
    exact missing (e ▸ ((base.fixed _).mp U.property))
  refine ⟨ν, prob, fit, faith, overlap, no, fun p => no ?_, fun basis =>
    no ((overlap_iff_onto basis).mp overlap)⟩
  exact Certification.openAtoms_onto b
    ((Certification.measured_binary_iff fit (base.observer.faithful faith)).mp p)

end Ultralimit
end
end LocaleLean.Integration.Atomic
