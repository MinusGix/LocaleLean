/-
Copyright (c) 2026 LocaleLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LocaleLean contributors
-/
import LocaleLean.Integration.CutSpectrum

/-! # An exact superset can disturb only countably many product coordinates -/

open Order Cardinal
universe u
noncomputable section
namespace Order.CutFamily
section
variable {L : Type u} [Coframe L] {Y Z : L} {ι : Type u}
  (f : CutFamily Y ι) {κ : Cardinal.{u}}

def missed (Z : L) := {i | ¬ f.piece i ≤ Z}

theorem omit_iff {S : Set ι} (h : f.rest ≤ Z) : f.omitSet S ≤ Z ↔ f.missed Z ⊆ S := by
  rw [f.contained S Z h]
  exact ⟨fun r i p => Classical.byContradiction fun k => p (r i k),
    fun r i p => Classical.byContradiction fun k => p (r k)⟩

theorem missed_omit (S : Set ι) : f.missed (f.omitSet S) = S := by
  ext i
  exact (not_congr (f.keeps S i)).trans not_not

theorem support_project (x : Set.Icc f.rest Y) :
    {i | f.project x i ≠ ⊤} = f.missed x.val := by
  ext i
  apply not_congr
  constructor
  · intro h
    exact (show f.piece i ≤ (f.project x i).val from
      congrArg Subtype.val h.symm |>.le).trans inf_le_left
  exact fun h => top_unique (show f.piece i ≤ x.val ⊓ (f.test i).elt from
    le_inf h inf_le_right)

/-- The relative test size is bounded exactly when both the support
and the relative test size of each coordinate are bounded. -/
theorem coordinate_bound (x : Set.Icc f.rest Y) (a : ℵ₀ ≤ κ) :
    IntervalBound κ x.val Y ↔
      #(f.missed x.val) ≤ κ ∧ ∀ i, IntervalBound κ (f.project x i).val (f.piece i) := by
  rw [interval_at x,← MeetBound.map_iff f.product,MeetBound.product_at a]
  simp only [← f.support_project x,interval_iic]
  rfl

theorem missed_bound (z : MeetBound κ Z) (r : f.rest ≤ Z) : #(f.missed Z) ≤ κ := by
  let x : Set.Icc f.rest Y := ⟨_,le_inf f.rest_le r,inf_le_left⟩
  have a : f.missed x.val = f.missed Z := by
    ext i
    exact not_congr ⟨fun k => k.trans inf_le_right,fun k => le_inf inf_le_left k⟩
  rw [← a,← support_project]
  have h : MeetBound κ x := z.cut rfl
  exact (h.map f.product).support

end

open SigmaSublocale
variable {X : Type u} [SigmaFrame X] {Y Z : SigmaSublocale X} {ι : Type u}
  (f : CutFamily Y ι)

theorem countable_missed (z : Z.IsGDelta) (r : f.rest ≤ Z) : (f.missed Z).Countable :=
  mk_le_aleph0_iff.mp (f.missed_bound (MeetBound.countable.mpr
    (HasCountableMeetWitness.of_dual z.dual_lindelof)) r)

theorem gdelta_iff (fit : IsFitted X) : Y.IsGDelta ↔ MeetBound ℵ₀ Y := by
  rw [← top_bound,bound_countable,witness_iff_presentable,← tests_iff_presentable,
    SigmaValuation.tests_top fit]

theorem omit_exact_iff (fit : IsFitted X) (y : Y.IsGDelta) (S : Set ι) :
    (f.omitSet S).IsGDelta ↔ S.Countable := by
  rw [gdelta_iff fit]
  exact ((f.reindex (Function.Embedding.subtype (· ∈ S))).absolute_bound
    y le_rfl).trans mk_le_aleph0_iff

end Order.CutFamily
end
