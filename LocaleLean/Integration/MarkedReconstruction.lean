/-
Copyright (c) 2026 LocaleLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LocaleLean contributors
-/
import LocaleLean.Integration.EventIdeals
import LocaleLean.Integration.SeparationTest

/-! # Equivalent tests for reconstruction from the marked probabilities

A trace identifies a region with its ideal of avoided marks. A map
test with the single countable discrete space gives precisely the
conditions for this reconstruction formula to work.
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

theorem trace_compl (a : Clopen (SigmaSublocale X)) :
    trace a.compl = {U | U ∈ marks X ∧ U ≤ mark X a} := by
  ext U
  refine ⟨?_,?_⟩
  · rintro ⟨c,t,rfl⟩
    have h : aᶜ ≤ cᶜ := t
    exact ⟨Set.mem_range_self _,OrderHomClass.mono _ (compl_le_compl_iff_le.mp h)⟩
  rintro ⟨⟨c,rfl⟩,l⟩
  have k : aᶜ ≤ (c ⊓ a)ᶜ := compl_le_compl_iff_le.mpr inf_le_right
  exact ⟨_,k,by rw [map_inf,inf_eq_left.mpr l]⟩

theorem separates_iff_trace : Separates X ↔ Function.Injective (trace (X := X)) := by
  refine ⟨fun s _ _ e => le_antisymm ((trace_le s).mp e.ge) ((trace_le s).mp e.le),fun h =>
    separates_iff_mark.mpr fun c d e => ?_⟩
  apply compl_injective
  apply Clopen.ext
  change c.compl = d.compl
  apply h
  rw [trace_compl,trace_compl,e]

/-- Existence, uniqueness and the trace formula, with no hypotheses. -/
theorem reconstruction_iff :
    (Function.Injective (trace (X := X)) ∧
      ∀ A : SigmaSublocale X, IsEventIdeal (marks X) (trace A)) ↔
    ProbabilityLaw.RepresentsMarked X (TopologicalSpace.Opens ℕ) := by
  rw [ProbabilityLaw.represents_discrete_iff,← separates_iff_trace]
  exact and_congr_right fun s => ⟨reflection_of_traces s,trace_ideal s⟩

theorem ofRegion_bot_iff : ofRegion A = ⊥ ↔ ¬ CarriesProbability A := by
  rw [carries_iff_price,not_exists]
  refine ⟨fun e ν h => h ?_,fun k => ext_mass fun ν => ?_⟩
  · rw [← region_price,e,SigmaValuation.map_bot]
  rw [region_price,SigmaValuation.map_bot]
  exact not_not.mp (k ν)

/-- The remainder of a formal partition. It is always rare. -/
def gap (a : Clopen (SigmaSublocale X)) (w : ℕ → Clopen (SigmaSublocale X)) :=
  a.elt ⊓ ⨅ i, (w i).compl

variable {w : ℕ → Clopen (SigmaSublocale X)}

theorem gap_rare (h : IsLUB (Set.range w) a) : IsRare (gap a w) := by
  apply (basis_regions X).rare_iff.mpr
  rintro V l ⟨U,c⟩
  have t : a ≤ (⟨U,V,c.symm⟩ : Clopen (SigmaSublocale X)) := by
    apply h.2
    rintro _ ⟨i,rfl⟩
    change (w i).elt ≤ U
    exact c.le_right_iff.mpr (((w i).isCompl'.le_right_iff.mp
      (l.trans (inf_le_right.trans (iInf_le _ i)))).symm)
  exact c.disjoint.eq_bot_of_le ((l.trans inf_le_left).trans t)

theorem gap_empty (h : IsLUB (Set.range w) a) : gap a w = ⊥ ↔ RegionsCover w a := by
  refine ⟨fun z Y => ⟨fun l i => l.trans (show aᶜ ≤ (w i)ᶜ from
    compl_le_compl_iff_le.mpr (h.1 (Set.mem_range_self i))),fun k => ?_⟩,fun g => ?_⟩
  · exact a.isCompl'.le_right_iff.mpr ((disjoint_iff.mpr z).symm.mono_left (le_iInf k))
  rw [gap,RegionsCover.iff_meet.mp g,a.isCompl'.inf_eq_bot]

theorem gap_invisible (h : IsLUB (Set.range w) a) :
    ¬ CarriesProbability (gap a w) ↔ mark X a = ⨆ i, mark X (w i) := by
  rw [← ofRegion_bot_iff,gap,region_inf,region_map.map_iInf]
  have e : (⨅ i, ofRegion (w i).compl) = (⨆ i, mark X (w i))ᶜ := by
    rw [compl_iSup]
    exact iInf_congr fun i => (region_map.isCompl (w i).isCompl').symm.eq_compl
  rw [e,← disjoint_iff,← le_compl_iff_disjoint_right,compl_compl,← mark_apply]
  exact ⟨fun l => le_antisymm l (iSup_le fun i =>
    OrderHomClass.mono _ (h.1 (Set.mem_range_self i))),fun l => l.le⟩

theorem reflects_iff_gaps : ReflectsPartitions X ↔
    ∀ w : ℕ → Clopen (SigmaSublocale X), ∀ a, PartitionSum w a →
      gap a w ≠ ⊥ → CarriesProbability (gap a w) := by
  refine ⟨fun t _ _ p h => by_contra fun z =>
    h ((gap_empty p.lub).mpr (t p ((gap_invisible p.lub).mp z))),?_⟩
  intro k w a p e
  exact (gap_empty p.lub).mp (by_contra fun n =>
    (gap_invisible p.lub).mpr e (k w a p n))

end Band
end SigmaValuation.FiniteLaw
end
