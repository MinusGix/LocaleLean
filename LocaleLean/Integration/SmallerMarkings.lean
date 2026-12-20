/-
Copyright (c) 2026 LocaleLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LocaleLean contributors
-/
import LocaleLean.Integration.StackMarkings
import LocaleLean.Integration.BeyondGDelta
import LocaleLean.Integration.FiniteMarkings
import LocaleLean.Integration.WholeBoundaries

/-! # Every coin marking admits a strictly smaller marking at the same prices -/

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

theorem delete_exact (g : S.IsGDelta) (s : p S = 0) :
    ∃ e : Set.Icc S ⊤ ≃o L, ∀ x, p (quotient le_top e x) = p x := by
  have t : p ⊤ = 1 := (μ).outerSub_top.trans IsProbabilityValuation.measure_top
  have k : S < ⊤ := lt_of_le_of_ne le_top fun z => zero_ne_one (s.symm.trans (z ▸ t))
  have h : CopyInterval S ⊤ := ⟨k,(tests_top fit _).mpr g,by
    rw [hnot_top,hnot_bot,sup_top_eq]⟩
  obtain ⟨_,e,-,q⟩ := h.priced
  refine ⟨e,fun x => ?_⟩
  rw [quotient,Function.comp_apply,q,s,t,tsub_zero,tsub_zero,div_one,proj_price s]

/-- The new base contains any prescribed exact null exception. -/
theorem shrink_by (g : S.IsGDelta) (s : p S = 0) (n : S ≠ ⊥)
    (t : p T = 0) (y : Set.Icc T ⊤ ≃o M) :
    ∃ A, S ≤ A ∧ p A = 0 ∧ ∃ e : Set.Icc A ⊤ ≃o M,
      decisions e ⊂ decisions y ∧ ∀ x, p (e.symm x).val = p (y.symm x).val := by
  obtain ⟨z,k⟩ := delete_exact g s
  have r := (Random.null_iff_rare μ fit faith _).mp s
  have v := (Random.null_iff_rare μ fit faith _).mp t
  have h : decisions z ≠ Set.univ := fun d =>
    n (zero_of_noBoundary basis r ((full_iff z r).mp d) ((tests_top fit _).mpr g))
  refine ⟨_,(z.symm T).property.1,
    (Random.null_iff_rare μ fit faith _).mpr (stack_rare z r v),stack z y,
    stack_strict z y v h,fun x => ?_⟩
  let a := (stack z y).symm x
  have l := (stack_apply z y a.val).symm
  change y (intervalProjection le_top (quotient le_top z a.val)) =
    stack z y (intervalProjection le_top a.val) at l
  rw [intervalProjection_fixed,
    show stack z y a = x from (stack z y).apply_symm_apply x] at l
  rw [← y.eq_symm_apply.mpr l]
  exact (k _).symm.trans (proj_price t _).symm

theorem smaller (w : D ∈ Markings L M) : ∃ E ∈ Markings L M, E ⊂ D := by
  obtain ⟨T,r,e,rfl⟩ := w
  obtain ⟨G,k,g⟩ := null_gdelta_envelope μ ⟨_,densest_null⟩
  have n : G.val ≠ ⊥ := fun x => densest_nonempty (bot_unique (le_trans k x.le))
  obtain ⟨A,-,l,y,h,-⟩ := shrink_by g G.property n
    ((Random.null_iff_rare μ fit faith _).mpr r) e
  exact ⟨_,⟨A,(Random.null_iff_rare μ fit faith _).mp l,y,rfl⟩,h⟩

end Separation
end CantorSpace.NullPieces
end
