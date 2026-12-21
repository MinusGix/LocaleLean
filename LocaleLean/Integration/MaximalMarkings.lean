/-
Copyright (c) 2026 LocaleLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LocaleLean contributors
-/
import LocaleLean.Integration.MarkingSize
import LocaleLean.Integration.ManyUpperIntervals

/-! # The unmarked order detects whether a maximal marking exists -/

open scoped ENNReal
open Order SigmaValuation SigmaSublocale LocaleLean.Integration
noncomputable section
namespace CantorSpace.NullPieces
open NoAlarm
local notation "X" => RandomOpens
local notation "L" => SigmaSublocale RandomOpens
local notation "μ" => randomValuation
local notation "p" => randomValuation.outerSub
namespace Separation
variable {R S T U V : SigmaSublocale RandomOpens}
open IntervalWitness UpperRecovery
local notation "P" => randomValuation.nullAbove
local notation "Q" => randomValuation.exactAbove
local notation "faith" => randomValuation_faithful
local notation "fit" => random_fitted
local notation "gen" => random_clopen_cover
local notation "basis" => random_basis
open Quotients
variable {M : Type*} [Coframe M] {D E H : Set (Clopen M)}

theorem maximal_exists_iff (w : D ∈ Markings L M) :
    (∃ E, Maximal (· ∈ Markings L M) E) ↔
      Nonempty (ComplementedOrder L ≃o ComplementedOrder M) := by
  obtain ⟨A,-,e,-⟩ := w
  rw [← interval_recognition le_top e]
  have m : (∃ E, Maximal (· ∈ Markings L M) E) ↔ Set.univ ∈ Markings L M := by
    refine ⟨fun ⟨_,h⟩ => (maximal_iff h.1).mp h ▸ h.1,fun h =>
      ⟨_,(maximal_iff h).mpr rfl⟩⟩
  rw [m,Markings.full]
  simp only [FiniteLaw.withoutPairs_iff gen basis faithful,and_assoc]

theorem no_maximal (w : D ∈ Markings L M)
    (n : ¬ Nonempty (ComplementedOrder L ≃o ComplementedOrder M)) :
    ∃ F : Set ℕ → Set (Clopen M), (∀ i, F i ∈ Markings L M ∧ D ⊂ F i) ∧
      ∀ i j, F i ⊆ F j ↔ i = j := by
  obtain ⟨E,k,l⟩ : ∃ E ∈ Markings L M, D ⊂ E := by
    by_contra t
    apply n
    exact (maximal_exists_iff w).mp ⟨_,w,fun _ h a =>
      Classical.byContradiction fun b => t ⟨_,h,a,b⟩⟩
  obtain ⟨F,m,d⟩ := antichain_between w k l
  exact ⟨F,fun i => ⟨(m i).1,(m i).2.1⟩,d⟩

open Spectra in
theorem examples_no_maximal {B : SigmaSublocale RandomOpens}
    {W : Set (Set ℕ) → SigmaSublocale RandomOpens} (v : Examples B W) (i : Set (Set ℕ))
    (e : Set.Icc (W i) ⊤ ≃o M) :
    (Markings L M).Nonempty ∧ ¬ ∃ E, Maximal (· ∈ Markings L M) E := by
  have h : decisions e ∈ Markings L M :=
    ⟨_,(Random.null_iff_rare μ fit faith _).mp (v.zero i),e,rfl⟩
  refine ⟨⟨_,h⟩,fun g => v.noCopy i ?_⟩
  obtain ⟨x⟩ := (maximal_exists_iff h).mp g
  exact ⟨x.trans (ComplementedOrder.congr e.symm)⟩

end Separation
end CantorSpace.NullPieces
end
