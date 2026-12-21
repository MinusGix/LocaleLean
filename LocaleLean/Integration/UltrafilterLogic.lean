/-
Copyright (c) 2026 LocaleLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LocaleLean contributors
-/
import LocaleLean.Integration.FilterPartitions
import LocaleLean.Integration.FilterPrices

/-! # Probability distinguishes formal and genuine partitions

For a free ultrafilter the complemented order is the whole powerset.
Its singleton partition misses a point that carries a probability.
Consequently marked reconstruction succeeds and reconstruction from
the bare order of complemented regions fails.
-/

open TopologicalSpace SigmaValuation SigmaValuation.FiniteLaw SigmaCompleteLattice
open LocaleLean.Integration Order SpatialRegions SpatialRegions.FilterOpens
open scoped ENNReal
noncomputable section
namespace FreeUltrafilterLogic

abbrev Free := {u : Ultrafilter ℕ // (u : Filter ℕ) ≤ Filter.cofinite}

def exampleFree : Free := ⟨Filter.hyperfilter ℕ,Filter.hyperfilter_le_cofinite⟩

variable (u : Free)

abbrev base := (u.val : Filter ℕ)
abbrev space := topology (base u)
abbrev Logic := @Opens ℕ (space u)
abbrev Region := SigmaSublocale (Logic u)
abbrev Part := Clopen (Region u)

theorem spec : @Presents ℕ (space u) (base u) := instance_topology _

theorem t1 : @T1Space ℕ (space u) := by
  let : TopologicalSpace ℕ := space u
  exact ⟨fun n => ⟨((spec u) _).mpr (Or.inr
    (Filter.le_cofinite_iff_compl_singleton_mem.mp u.property n))⟩⟩

theorem local_sets (S : Set ℕ) : @IsLocallyClosed ℕ (space u) S := by
  let : TopologicalSpace ℕ := space u
  rcases u.val.mem_or_compl_mem S with k | k
  · exact (((spec u) _).mpr (Or.inr k)).isLocallyClosed
  exact (show IsClosed S from ⟨((spec u) _).mpr (Or.inr k)⟩).isLocallyClosed

def parts : Part u ≃o Set ℕ := by
  let : TopologicalSpace ℕ := space u
  exact pointsIso (local_sets u)

def extra : Region u := by
  let : TopologicalSpace ℕ := space u
  exact limit (spec u)

def bands : Band (Logic u) ≃o Set (Option ℕ) := by
  let : TopologicalSpace ℕ := space u
  let := t1 u
  exact events (spec u)

def dot (x : ℕ) : Region u := @atom ℕ (space u) x

theorem extra_character {A : Region u} :
    (IsAtom A ∧ ¬ IsComplemented A) ↔ A = extra u := by
  let : TopologicalSpace ℕ := space u
  let := t1 u
  exact dot_limit (spec u)

theorem parts_apply (c : Part u) (x : ℕ) : x ∈ parts u c ↔ dot u x ≤ c.elt := Iff.rfl

theorem extra_le (c : Part u) : extra u ≤ c.elt ↔ parts u c ∈ u.val := by
  let : TopologicalSpace ℕ := space u
  refine ⟨fun l => (clopen_large (spec u) _).mp ⟨c,l,rfl⟩,fun m => ?_⟩
  exact large_forces (spec u) (A := c.elt) (fun n => Ultrafilter.compl_mem_iff_notMem.mp n m)

theorem dot_event (x : ℕ) :
    bands u (Band.ofRegion (dot u x)) = {some x} := by
  let : TopologicalSpace ℕ := space u
  let := t1 u
  ext i
  change i ∈ events (spec u) (Band.ofRegion (dot u x)) ↔ i = some x
  rw [events_mem]
  exact ⟨fun l => option_injective (spec u) (Point.atomEquiv.injective (Subtype.ext
    (((minimal x).le_iff.mp l).resolve_left (option (spec u) i).kernel_ne_bot))),
    by rintro rfl; exact le_rfl⟩

theorem extra_event :
    bands u (Band.ofRegion (extra u)) = {none} := by
  let : TopologicalSpace ℕ := space u
  let := t1 u
  ext i
  change i ∈ events (spec u) (Band.ofRegion (extra u)) ↔ i = none
  rw [events_mem]
  exact ⟨fun l => option_injective (spec u) (Point.atomEquiv.injective (Subtype.ext
    (((limit_atom (spec u)).le_iff.mp l).resolve_left (option (spec u) i).kernel_ne_bot))),
    by rintro rfl; exact le_rfl⟩

theorem strict : ∃ μ : FiniteLaw (Logic u), Random.IsFaithful μ.val := by
  let : TopologicalSpace ℕ := space u
  exact faithful

theorem unsound : ¬ PartitionSound (Region u) := by
  let : TopologicalSpace ℕ := space u
  exact unsound_of_free ⟨id,Filter.le_cofinite_iff_compl_singleton_mem.mp u.property,
    fun S => u.val.mem_or_compl_mem S⟩ (spec u)

theorem no_basis : ¬ SigmaFrame.HasCountableBasis (Logic u) :=
  fun a => unsound u (hitTests_regions a).sound

theorem all_carry : Band.Detects (Logic u) := by
  let : TopologicalSpace ℕ := space u
  let := t1 u
  exact detects (spec u)

theorem gap_test :
    ProbabilityLaw.RepresentsMarked (Logic u) (Opens ℕ) ∧
      ¬ PartitionSound (Region u) ∧ ¬ UniversalExtension (Logic u) :=
  ⟨(all_carry u).represents _,unsound u,fun t =>
    unsound u ((Band.reflects_iff t).mp (all_carry u).reflects)⟩

theorem ordinary (p : ProbabilityLaw (Logic u)) (c : Part u) :
    p.val.outerSub c.elt =
      p.onBands ((bands u).symm (code (parts u c) (parts u c ≠ ∅))) := by
  let : TopologicalSpace ℕ := space u
  let := t1 u
  exact ordinary_complemented (spec u) p.finite c

theorem is_strict (p : ProbabilityLaw (Logic u)) :
    Random.IsFaithful p.val ↔ ∀ x, p.onBands ((bands u).symm {some x}) ≠ 0 := by
  let : TopologicalSpace ℕ := space u
  let := t1 u
  refine (strict_iff p.finite).trans (forall_congr' fun x => ?_)
  rw [← dot_event u,(bands u).symm_apply_apply,ProbabilityLaw.onBands_apply,Band.region_price]
  rfl

theorem extends_iff_extra (p : ProbabilityLaw (Logic u)) :
    (∃ ρ : SigmaValuation (Region u), ρ.onOpens = p.val) ↔
      p.onBands ((bands u).symm {none}) = 0 := by
  let : TopologicalSpace ℕ := space u
  let := t1 u
  rw [← extra_event u,(bands u).symm_apply_apply,ProbabilityLaw.onBands_apply,Band.region_price]
  exact extends_iff (spec u) p.finite

end FreeUltrafilterLogic
end
