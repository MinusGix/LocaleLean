/-
Copyright (c) 2026 LocaleLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LocaleLean contributors
-/
import LocaleLean.Integration.RelativeIsomorphism

/-! # Isomorphisms of region lattices are exactly piecewise logic isomorphisms

The hypotheses for decomposing an isomorphism are regularity and a countable
basis for both logics, and a faithful finite law on just one of them.
Assembling an isomorphism needs only the indicated partitions and maps.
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

namespace RegionPartition
variable {t : ι → SigmaSublocale Y}
  (p : RegionPartition s) (q : RegionPartition t)
  (f : ∀ i, (t i).Quotient ≃o (s i).Quotient)

def act : (∀ i, SigmaSublocale (t i).Quotient) ≃o
    (∀ i, SigmaSublocale (s i).Quotient) where
  toFun z i := (f i).sublocales (z i)
  invFun z i := (f i).sublocales.symm (z i)
  left_inv := fun _ => funext fun i => (f i).sublocales.symm_apply_apply _
  right_inv := fun _ => funext fun i => (f i).sublocales.apply_symm_apply _
  map_rel_iff' := ⟨fun h i => (f i).sublocales.le_iff_le.mp (h i),
    fun h i => (f i).sublocales.monotone (h i)⟩

def pasteIso : SigmaSublocale Y ≃o L :=
  q.product.trans ((act f).trans p.product.symm)

theorem pasteIso_project (Z : SigmaSublocale Y) (i : ι) :
    project s i (p.pasteIso q f Z) = (f i).sublocales (project t i Z) :=
  p.project_assemble _ i

theorem pasteIso_iff :
    p.pasteIso q f = e ↔
      ∀ i Z, project s i (e Z) = (f i).sublocales (project t i Z) := by
  constructor
  · rintro rfl i Z
    exact p.pasteIso_project _ _ _ _
  intro k
  exact OrderIso.ext (funext fun Z => p.ext fun i =>
    (p.pasteIso_project q f Z i).trans (k i Z).symm)

theorem piece_unique (g : ∀ i, (t i).Quotient ≃o (s i).Quotient)
    (h : p.pasteIso q f = p.pasteIso q g) : f = g := by
  funext i
  apply sublocales_injective
  apply OrderIso.ext
  funext Z
  let V := comap (t i) Z
  have r : project t i V = Z := by
    apply comap_inj
    rw [project,comap_pullback,inf_eq_left.mpr (comap_le _ _)]
  rw [← r,← p.pasteIso_project q,← p.pasteIso_project q,h]

end RegionPartition

theorem piecewise_iso [IsRegularσFrame X] [IsRegularσFrame Y] (faith : Random.IsFaithful μ)
    (bx : SigmaFrame.HasCountableBasis X) (by' : SigmaFrame.HasCountableBasis Y) :
    ∃ (u : ℕ → X) (v : ℕ → Y) (p : ClosedPartition u) (q : ClosedPartition v),
      ∃! f : ∀ i, (closedSub (v i)).Quotient ≃o (closedSub (u i)).Quotient,
        p.regions.pasteIso q.regions f = e := by
  obtain ⟨u,v,p,q,l⟩ := matched_partition e faith bx by'
  have fit := Conditioning.fitted_of_clopens faith.clopen_generated
  have ny := SigmaValuation.along_strict fit faith e
  have fy := Conditioning.fitted_of_clopens ny.clopen_generated
  choose f m _ using fun i =>
    relative_iso e fy (l i).1 (l i).2.1 (l i).2.2
  have h : p.regions.pasteIso q.regions f = e := by
    apply (RegionPartition.pasteIso_iff e _ _ _).mpr
    intro i Z
    rw [m]
    exact (intervalMap_project e _ _).symm
  exact ⟨u,v,p,q,f,h,fun g r => p.regions.piece_unique _ _ _ (r.trans h.symm)⟩

end SigmaSublocale
end
