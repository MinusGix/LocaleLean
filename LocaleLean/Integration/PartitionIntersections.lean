/-
Copyright (c) 2026 LocaleLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LocaleLean contributors
-/
import LocaleLean.Integration.PiecewiseMaps

/-! # Refining covers simultaneously on the two sides of an isomorphism -/

open LocaleLean.Integration Order SigmaValuation SigmaCompleteLattice
noncomputable section
namespace SigmaSublocale
variable {X Y : Type*} [SigmaFrame X] [SigmaFrame Y]
local notation "L" => SigmaSublocale X
local notation "B" => Clopen (SigmaSublocale X)
variable {μ : SigmaValuation X} [IsFiniteValuation μ]
  {F : SigmaSublocale Y → SigmaSublocale X} {A D : SigmaSublocale X}
variable {ι : Type*} {s : ι → SigmaSublocale X}

theorem VisibleOn.closed_inter (h : IsCoframeMap F) {u : X}
    (r : VisibleOn F (closedSub u)) (v : Y) :
    ∃ w, closedSub w = closedSub u ⊓ F (closedSub v) := by
  obtain ⟨x,k⟩ := r v
  have eq : openSub u ⊔ F (openSub v) = openSub u ⊔ openSub x := by
    have l (Z : L) : openSub u ⊔ Z = openSub u ⊔ Z ⊓ closedSub u := by
      rw [sup_inf_left,openSub_sup_closedSub,inf_top_eq]
    rw [l,k,← l]
  refine ⟨u ⊔ x,?_⟩
  have e := (closedSub_isCompl_openSub u).inf_sup (h.isCompl (closedSub_isCompl_openSub v))
  rw [eq,← openSub_sup] at e
  exact (closedSub_isCompl_openSub _).left_unique e

namespace RegionPartition
variable {κ : Type*} {t : κ → SigmaSublocale X}

theorem map (h : RegionPartition s) (e : L ≃o SigmaSublocale Y) :
    RegionPartition (fun i => e (s i)) where
  complemented i := by
    obtain ⟨_,k⟩ := h.complemented i
    exact ⟨_,e.isCompl_iff.mp k⟩
  disjoint := by
    intro i j r
    exact disjoint_iff.mpr ((e.map_inf _ _).symm.trans
      ((congrArg e (h.disjoint r).eq_bot).trans e.map_bot))
  join Z := by
    obtain ⟨D,rfl⟩ := e.surjective Z
    simpa only [e.map_iSup,e.map_inf] using congrArg e (h.join D)

theorem inter (h : RegionPartition s) (k : RegionPartition t) :
    RegionPartition (fun p : ι × κ => s p.1 ⊓ t p.2) where
  complemented p := (h.complemented _).inf (k.complemented _)
  disjoint := by
    intro i j l
    by_cases m : i.1 = j.1
    · exact (k.disjoint (show i.2 ≠ j.2 from fun e => l (Prod.ext m e))).mono
        inf_le_right inf_le_right
    exact (h.disjoint m).mono inf_le_left inf_le_left
  join Z := by
    refine le_antisymm ?_ (_root_.iSup_le fun _ => inf_le_left)
    refine (h.join Z).le.trans (_root_.iSup_le fun i => (k.join _).le.trans ?_)
    exact _root_.iSup_le fun j => _root_.le_iSup_of_le (i,j) (inf_assoc _ _ _).le

theorem reindex (h : RegionPartition s) (e : κ ≃ ι) :
    RegionPartition (fun i => s (e i)) where
  complemented i := h.complemented (e i)
  disjoint := fun _ _ m => h.disjoint (fun eq => m (e.injective eq))
  join Z := (h.join Z).trans e.iSup_comp.symm

theorem closed {f : ℕ → L} (h : RegionPartition f) (m : ∀ i, ∃ u, closedSub u = f i) :
    ∃ u : ℕ → X, ClosedPartition u ∧ ∀ i, closedSub (u i) = f i := by
  choose u k using m
  refine ⟨u,⟨fun i j l => ?_,?_⟩,k⟩
  · change Disjoint (closedSub (u i)) (closedSub (u j))
    rw [k,k]
    exact h.disjoint l
  let Z := ⨅ i, openSub (u i)
  refine bot_unique ((h.join Z).le.trans (_root_.iSup_le fun i => ?_))
  rw [← k]
  exact ((openSub_isCompl_closedSub (u i)).disjoint.mono_left (_root_.iInf_le _ i)).le_bot

end RegionPartition
end SigmaSublocale
end
