/-
Copyright (c) 2026 LocaleLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LocaleLean contributors
-/
import LocaleLean.Integration.PartitionIntersections

/-! # Paired closed pieces for an order isomorphism

Refine the two partitions of continuity against each other. Each
refined piece is closed in its own logic, and the isomorphism of
regions respects all relative opens in both directions.
-/

open LocaleLean.Integration Order SigmaValuation SigmaCompleteLattice
noncomputable section
namespace SigmaSublocale
variable {X Y : Type*} [SigmaFrame X] [SigmaFrame Y]
local notation "L" => SigmaSublocale X
local notation "B" => Clopen (SigmaSublocale X)
variable {μ : SigmaValuation X} [IsFiniteValuation μ]
  {F : SigmaSublocale Y → SigmaSublocale X} {A D : SigmaSublocale X}
variable {ι : Type*} {s : ι → SigmaSublocale X}
variable (e : SigmaSublocale Y ≃o SigmaSublocale X) {C : SigmaSublocale Y}

theorem matched_partition [IsRegularσFrame X] [IsRegularσFrame Y]
    (faith : Random.IsFaithful μ) (bx : SigmaFrame.HasCountableBasis X)
    (by' : SigmaFrame.HasCountableBasis Y) :
    ∃ (u : ℕ → X) (v : ℕ → Y), ClosedPartition u ∧ ClosedPartition v ∧
      ∀ i, e (closedSub (v i)) = closedSub (u i) ∧
        VisibleOn e (closedSub (u i)) ∧ VisibleOn e.symm (closedSub (v i)) := by
  have fx := Conditioning.fitted_of_clopens faith.clopen_generated
  have ny := SigmaValuation.along_strict fx faith e
  have fy := Conditioning.fitted_of_clopens ny.clopen_generated
  obtain ⟨a,r,h⟩ := continuous_partition fx faith bx (IsCoframeMap.of_iso e)
  obtain ⟨b,s,k⟩ := continuous_partition fy ny by' (IsCoframeMap.of_iso e.symm)
  let z := Nat.pairEquiv.symm
  let p := fun i => closedSub (a (z i).1) ⊓ e (closedSub (b (z i).2))
  have t : RegionPartition p := (r.regions.inter (s.regions.map e)).reindex z
  have d (i) : e.symm (p i) = closedSub (b (z i).2) ⊓ e.symm (closedSub (a (z i).1)) := by
    unfold p
    rw [e.symm.map_inf,e.symm_apply_apply,inf_comm]
  obtain ⟨u,m,l⟩ := t.closed (fun i =>
    (h _).closed_inter (IsCoframeMap.of_iso e) (b (z i).2))
  obtain ⟨v,n,q⟩ := (t.map e.symm).closed (fun i => by
    rw [d]
    exact (k _).closed_inter (IsCoframeMap.of_iso _) _)
  refine ⟨u,v,m,n,fun i => ?_⟩
  rw [l,q,e.apply_symm_apply]
  exact ⟨rfl,(h _).down inf_le_left,(k _).down ((d i).le.trans inf_le_left)⟩

end SigmaSublocale
end
