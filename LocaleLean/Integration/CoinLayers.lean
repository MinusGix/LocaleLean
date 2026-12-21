/-
Copyright (c) 2026 LocaleLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LocaleLean contributors
-/
import LocaleLean.Integration.CoinIntervals
import LocaleLean.Integration.RelativeNulls

/-! # Coin intervals and their two intrinsic orders of zero increments

Even intervals with no σ-frame presentation can be reconstructed.
The two orders are copies of the original null orders precisely
when the interval is a copy of the original region lattice.
-/

open Order Order.IsCoframeMap SigmaCompleteLattice SigmaValuation SigmaSublocale
open LocaleLean.Integration
open scoped ENNReal
noncomputable section
namespace CantorSpace.NullPieces
open NoAlarm FiniteLaw
local notation "X" => RandomOpens
local notation "L" => SigmaSublocale RandomOpens
local notation "μ" => randomValuation
open Quotients
variable {A B : SigmaSublocale RandomOpens}


theorem subtraction_price (l : A ≤ B) :
    (μ).outerSub (B \ A) = (μ).outerSub B - (μ).outerSub A := by
  rw [← difference_cost l l le_rfl,inf_eq_left.mpr sdiff_le]

theorem samePrice_iff (l : A ≤ B) :
    (μ).outerSub B = (μ).outerSub A ↔ IsRare (B \ A) := by
  rw [← Random.null_iff_rare μ random_fitted randomValuation_faithful _,subtraction_price l,
    tsub_eq_zero_iff_le]
  exact ⟨Eq.le,fun m => le_antisymm m ((μ).outerSub_mono l)⟩

theorem samePrice_eq (A B : L) :
    (μ).samePrice A B = RelativeParts (μ).nullPieces A B := by
  refine Set.Subset.antisymm ?_ ((μ).relativeParts_samePrice A B)
  rintro z ⟨l,h⟩
  refine ⟨l,?_⟩
  change (μ).outerSub (z \ A) = 0
  rw [subtraction_price l.1,h,tsub_self]

def intervalIdeals (l : A ≤ B) :
    Set.Icc A B ≃o BoundedJoinIdeal ((μ).samePrice A B) :=
  (μ).samePriceIdeals l reconstruction mem_reconstruction

def intervalFromExact (l : A ≤ B) :
    Set.Icc A B ≃o BoundedJoinIdeal (SigmaFilter ((μ).relativeExact A B)) :=
  (intervalIdeals l).trans (BoundedJoinIdeal.congr ((μ).relativeFilters A B))

theorem intervalFromExact_apply (l : A ≤ B) (z : Set.Icc A B) (p : (μ).samePrice A B) :
    (μ).relativeFilters A B p ∈ (intervalFromExact l z).val ↔ p.val ≤ z.val := by
  let e := (μ).relativeFilters A B
  change e.symm (e p) ∈ (intervalIdeals l z).val ↔ _
  rw [e.symm_apply_apply]
  rfl

theorem CopyInterval.null_orders (h : CopyInterval A B) :
    ∃ (b : X →σ X) (e : Set.Icc A B ≃o L) (s : (μ).samePrice A B ≃o Piece)
      (t : (μ).relativeExact A B ≃o Exact),
      (∀ z, e z = pullback b z.val) ∧ (∀ z, (s z).val = pullback b z.val) ∧
      (∀ q, (t q).val = s q.val) := by
  obtain ⟨b,e,k,p⟩ := h.priced
  have d : (μ).outerSub B - (μ).outerSub A ≠ ∞ :=
    ENNReal.sub_ne_top (ne_top_of_le_ne_top ((μ).measure_ne_top _) ((μ).outerSub_le_top _))
  have r (z) : (μ).outerSub (e z) = 0 ↔ (μ).outerSub z.val = (μ).outerSub A := by
    rw [p,ENNReal.div_eq_zero_iff,or_iff_left d,tsub_eq_zero_iff_le]
    exact ⟨fun l => le_antisymm l ((μ).outerSub_mono z.property.1),Eq.le⟩
  let s := restrictSamePrice («μ» := μ) (ν := μ) e r
  exact ⟨b,e,s,((μ).samePrice_basis A B).restrict ((μ).exactBasis random_fitted) s,
    k,fun z => k ⟨_,z.property.1⟩,fun _ => rfl⟩

theorem samePrice_copy_iff (A B : L) :
    Nonempty ((μ).samePrice A B ≃o Piece) ↔ CopyInterval A B := by
  constructor
  · rintro ⟨s⟩
    have l := (μ).samePrice_nulls_necessary s
    exact copy_necessary
      ((intervalIdeals l.le).trans ((BoundedJoinIdeal.congr s).trans reconstruction.symm))
  intro h
  obtain ⟨_,_,s,_⟩ := h.null_orders
  exact ⟨s⟩

theorem relativeExact_copy_iff (A B : L) :
    Nonempty ((μ).relativeExact A B ≃o Exact) ↔ CopyInterval A B := by
  rw [← samePrice_copy_iff]
  exact ((μ).samePrice_basis A B).isoEquiv ((μ).exactBasis random_fitted) |>.nonempty_congr

end CantorSpace.NullPieces
end
