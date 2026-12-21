/-
Copyright (c) 2026 LocaleLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LocaleLean contributors
-/
import LocaleLean.Integration.StreamLaws

/-! # The ordinary action of region symmetries is faithful

For a pair of complemented regions, even the weaker almost-everywhere
inclusion of representatives forces region inclusion. Thus a stream
symmetry known modulo ordinary null sets determines the entire action,
including on the nonempty null regions.
-/

namespace CantorSpace.ClosedNull
open TopologicalSpace MeasureTheory Filter NoAlarm NullPieces SigmaSublocale
noncomputable section
local notation "Ω" => ℕ → Bool
local notation "V" => Opens Ω
local notation "X" => RandomOpens
local notation "L" => SigmaSublocale RandomOpens
local notation "m" => cantorMeasure
local notation "μ" => randomValuation

open LocaleLean.Integration SigmaValuation
open scoped ENNReal

namespace Rep
variable {A B : Set Ω} {Z W : L}

theorem le_ae_iff (a : Rep A Z) (b : Rep B W)
    (z : IsComplemented Z) (w : IsComplemented W) : Z ≤ W ↔ A ≤ᵐ[m] B := by
  refine ⟨fun le => ((a.le_iff b).mp le).filter_mono ae_le_large, fun le => ?_⟩
  obtain ⟨D,c⟩ := w
  have null : (μ).outerSub (Z ⊓ D) = 0 := by
    rw [(a.inter (b.compl c)).mass,← Set.sdiff_eq]
    exact ae_subset.mp le
  exact c.le_left_iff.mpr (disjoint_iff.mpr
    ((Random.null_iff_no_complemented μ random_fitted randomValuation_faithful _).mp
      null _ le_rfl (z.inf ⟨_,c.symm⟩)))

theorem eq_ae_iff (a : Rep A Z) (b : Rep B W) (z : IsComplemented Z) (w : IsComplemented W) :
    Z = W ↔ A =ᵐ[m] B :=
  ⟨fun eq => ((a.eq_iff b).mp eq).filter_mono ae_le_large,fun eq =>
    le_antisymm ((a.le_ae_iff b z w).mpr eq.subset)
      ((b.le_ae_iff a w z).mpr eq.symm.subset)⟩

end Rep

namespace Pulls
variable {f g : Ω → Ω} {e d : L → L}

theorem eq_ae_iff (h : Pulls f e) (k : Pulls g d) : e = d ↔ f =ᵐ[m] g := by
  refine ⟨fun eq => ((h.eq_iff k).mp eq).filter_mono ae_le_large,fun eq => (h.eq_iff k).mpr ?_⟩
  have all : ∀ᶠ x in large, ∀ i, f x i = g x i := by
    apply eventually_countable_forall.mpr
    intro i
    have t := ((h.coord i).eq_ae_iff (k.coord i) ⟨_,h.coframe.isCompl (openSub_isCompl_closedSub _)⟩
      ⟨_,k.coframe.isCompl (openSub_isCompl_closedSub _)⟩).mpr (eq.preimage {x : Ω | x i = true})
    exact (((h.coord i).eq_iff (k.coord i)).mp t).mem_iff.mono fun _ hi => Bool.eq_iff_iff.mpr hi
  exact all.mono fun _ a => funext a

/-- Every representative preserves the ordinary outer null ideal,
even if its values have been altered on a nonmeasurable small set. -/
theorem preimage_null (h : Pulls f e) {A : Set Ω} (z : m A = 0) : m (f ⁻¹' A) = 0 := by
  obtain ⟨t,mt,r⟩ := coframe_borel h.coframe
  have eq := ((h.eq_ae_iff r).mp rfl).preimage A
  rw [measure_congr eq]
  apply measure_mono_null (Set.preimage_mono (subset_toMeasurable m A))
  rw [← Measure.map_apply mt (measurableSet_toMeasurable m A)]
  exact r.ac mt ((measure_toMeasurable _).trans z)

theorem tendsto_ae (h : Pulls f e) : Tendsto f (ae m) (ae m) :=
  fun _ hA => mem_ae_iff.mpr (h.preimage_null (mem_ae_iff.mp hA))

end Pulls

namespace Represents
variable {f g : Ω → Ω} {e d : L ≃o L}

theorem eq_ae_iff (h : Represents f e) (k : Represents g d) : e = d ↔ f =ᵐ[m] g :=
  (h.eq_iff k).trans ((h.pulls.eq_iff k.pulls).symm.trans (h.pulls.eq_ae_iff k.pulls))

theorem id_iff (h : Represents f e) : e = OrderIso.refl _ ↔ f =ᵐ[m] id :=
  h.eq_ae_iff identity

theorem preimage_null (h : Represents f e) {A : Set Ω} (z : m A = 0) : m (f ⁻¹' A) = 0 :=
  h.pulls.preimage_null z

theorem tendsto_ae (h : Represents f e) : Tendsto f (ae m) (ae m) := h.pulls.tendsto_ae

end Represents
end
end CantorSpace.ClosedNull
