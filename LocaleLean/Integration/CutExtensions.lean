/-
Copyright (c) 2026 LocaleLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LocaleLean contributors
-/
import LocaleLean.Integration.CutReconstruction

/-! # Local cut isomorphisms extend uniquely -/

open Order LocaleLean.Integration
noncomputable section
namespace Order
variable {L M : Type*} [Coframe L] [Coframe M]
namespace CutBasis
variable (B : CutBasis L) (C : CutBasis M) (s : PartitionSound L) (t : PartitionSound M)
variable (e : B.Cuts ≃o C.Cuts)

def extend : L ≃o M :=
  ((B.recover s).trans (PartitionIdeal.congr e).dual).trans (C.recover t).symm

theorem test_extend (x : L) (c : C.Cuts) :
    B.extend C s t e x ≤ (C.val c).compl ↔ x ≤ (B.val (e.symm c)).compl :=
  C.region_le (PartitionIdeal.congr e (B.trace s x)) c

theorem test_map (x : L) (c : B.Cuts) :
    B.extend C s t e x ≤ (C.val (e c)).compl ↔ x ≤ (B.val c).compl := by
  rw [test_extend,e.symm_apply_apply]

theorem extend_compl (c : B.Cuts) :
    B.extend C s t e (B.val c).compl = (C.val (e c)).compl := by
  apply le_antisymm ((B.test_map C s t e _ c).mpr le_rfl)
  apply (B.extend C s t e).symm_apply_le.mp
  apply (B.test_map C s t e _ c).mp
  rw [OrderIso.apply_symm_apply]

theorem extend_elt (c : B.Cuts) :
    B.extend C s t e (B.val c).elt = (C.val (e c)).elt := by
  apply ((IsCoframeMap.of_iso (B.extend C s t e)).isCompl (B.val c).isCompl').left_unique
  rw [extend_compl]
  exact (C.val (e c)).isCompl'

include s in
theorem determines {F G : L → M} (m : IsCoframeMap F) (n : IsCoframeMap G)
    (k : ∀ c : B.Cuts, F (B.val c).elt = G (B.val c).elt) : F = G := by
  have w (c : B.Cuts) : F (B.val c).compl = G (B.val c).compl :=
    (m.isCompl (B.val c).isCompl').right_unique
      (by rw [k]; exact n.isCompl (B.val c).isCompl')
  funext x
  rw [← B.region_trace s x,region,m.map_iInf,n.map_iInf]
  exact iInf_congr fun c => w c.val

include s t in
theorem unique_extension :
    ∃! f : L ≃o M, ∀ c : B.Cuts, f (B.val c).elt = (C.val (e c)).elt := by
  refine ⟨_,B.extend_elt C s t e,fun f k => ?_⟩
  exact OrderIso.ext (B.determines s (IsCoframeMap.of_iso f) (IsCoframeMap.of_iso _)
    fun c => (k c).trans (B.extend_elt C s t e c).symm)

end CutBasis
end Order
end
