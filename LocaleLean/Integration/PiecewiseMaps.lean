/-
Copyright (c) 2026 LocaleLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LocaleLean contributors
-/
import LocaleLean.Integration.PartitionProduct

/-! # Coframe maps as countable pastings of locale maps

The criterion for a function on regions uses a disjoint closed
partition of the domain and one map of logics per piece. The pieces
may be chosen independently for the reverse construction.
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

namespace RegionPartition

def paste (s : ι → L) (f : ∀ i, Y →σ (s i).Quotient) (Z : SigmaSublocale Y) : L :=
  assemble s (fun i => pullback (f i) Z)

variable (h : RegionPartition s)
include h

theorem on_piece (f : ∀ i, Y →σ (s i).Quotient) (i : ι) :
    project s i ∘ paste s f = pullback (f i) :=
  funext fun _ => h.project_assemble _ i

theorem coframe_paste (f : ∀ i, Y →σ (s i).Quotient) : IsCoframeMap (paste s f) := by
  apply h.coframe_iff.mpr
  intro i
  rw [h.on_piece]
  exact coframe_pullback _

theorem paste_iff (f : ∀ i, Y →σ (s i).Quotient) :
    paste s f = F ↔ ∀ i, pullback (f i) = project s i ∘ F := by
  constructor
  · rintro rfl i
    exact (h.on_piece _ i).symm
  intro e
  exact funext fun Z => h.ext fun i => congrFun ((h.on_piece f i).trans (e i)) Z

theorem paste_unique (k : IsCoframeMap F) :
    (∀ i, VisibleOn F (s i)) ↔ ∃! f : ∀ i, Y →σ (s i).Quotient, paste s f = F := by
  simp_rw [visible_iff k,h.paste_iff]
  constructor
  · intro r
    choose f t u using r
    exact ⟨f,t,fun g q => funext fun i => u i _ (q i)⟩
  rintro ⟨f,t,-⟩ i
  exact ⟨f i,t i,fun _ e => pullback_injective (e.trans (t i).symm)⟩

end RegionPartition

theorem coframe_iff_piecewise [IsRegularσFrame X] [IsRegularσFrame Y]
    (faith : Random.IsFaithful μ) (basis : SigmaFrame.HasCountableBasis X)
    (F : SigmaSublocale Y → L) :
    IsCoframeMap F ↔ ∃ u : ℕ → X, ClosedPartition u ∧
      ∃ f : ∀ i, Y →σ (closedSub (u i)).Quotient,
        RegionPartition.paste (fun i => closedSub (u i)) f = F := by
  constructor
  · intro k
    obtain ⟨u,s,p⟩ := continuous_partition (Conditioning.fitted_of_clopens faith.clopen_generated)
      faith basis k
    exact ⟨u,s,((s.regions.paste_unique k).mp p).exists⟩
  rintro ⟨u,s,f,rfl⟩
  exact s.regions.coframe_paste f

end SigmaSublocale
end
