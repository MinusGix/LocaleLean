/-
Copyright (c) 2026 LocaleLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LocaleLean contributors
-/
import LocaleLean.Integration.DetectingCovers

/-! # Piecewise continuity of arbitrary coframe maps

From a countably based fitted domain with a faithful finite law
to any regular σ-frame, a coframe map is a locale map on countably
many locally closed pieces covering in every restriction. For a
regular domain the pieces can be taken closed.
-/

open LocaleLean.Integration Order SigmaValuation SigmaCompleteLattice
noncomputable section
namespace SigmaSublocale
variable {X Y : Type*} [SigmaFrame X] [SigmaFrame Y]
local notation "L" => SigmaSublocale X
local notation "B" => Clopen (SigmaSublocale X)
variable {μ : SigmaValuation X} [IsFiniteValuation μ]
  {F : SigmaSublocale Y → SigmaSublocale X} {A D : SigmaSublocale X}

theorem VisibleOn.empty (F : SigmaSublocale Y → L) : VisibleOn F ⊥ :=
  fun _ => ⟨⊥,by rw [inf_bot_eq,inf_bot_eq]⟩

variable [IsRegularσFrame Y] (fit : IsFitted X) (faith : Random.IsFaithful μ)
    (basis : SigmaFrame.HasCountableBasis X) (h : IsCoframeMap F)
include fit faith basis h

theorem locally_closed_patch (n : D ≠ ⊥) :
    ∃ v w, VisibleOn F (openSub v ⊓ closedSub w) ∧ D ≤ closedSub w ∧
      ¬ Disjoint D (openSub v) := by
  obtain ⟨w,l,k⟩ := closed_hull_hits basis.principalIdeals D
  have m := noRareFactor_of_complemented (show IsComplemented (closedSub w) from
    ⟨_,closedSub_isCompl_openSub w⟩)
  obtain ⟨v,b,p⟩ := relative_patch fit faith basis h m (ne_bot_of_le_ne_bot n l)
  exact ⟨v,w,p,l,fun d => b (k v d).symm.eq_bot⟩

theorem locally_closed_cover :
    ∃ v w : ℕ → X, (∀ n, VisibleOn F (openSub (v n) ⊓ closedSub (w n))) ∧
      (⨅ n, closedSub (v n) ⊔ openSub (w n)) = ⊥ ∧
      ∀ Z : L, Z = ⨆ n, Z ⊓ (openSub (v n) ⊓ closedSub (w n)) := by
  let I := {p : X × X // VisibleOn F (openSub p.1 ⊓ closedSub p.2)}
  let a : I := ⟨(⊥,⊥),by
    change VisibleOn F (openSub ⊥ ⊓ closedSub ⊥)
    rw [openSub_bot,bot_inf_eq]
    exact VisibleOn.empty _⟩
  have hit (Z : L) (n : Z ≠ ⊥) :
      ∃ i : I, ¬ Disjoint Z (openSub i.val.1 ⊓ closedSub i.val.2) := by
    obtain ⟨v,w,t,l,k⟩ := locally_closed_patch fit faith basis h n
    exact ⟨⟨(v,w),t⟩,fun d => k (fun _ b e => d b (le_inf e (b.trans l)))⟩
  obtain ⟨f,e,k⟩ := select_hits countableMeets_bot _ _ (fun i : I =>
    (openSub_isCompl_closedSub i.val.1).inf_sup (closedSub_isCompl_openSub i.val.2)) a hit
  exact ⟨fun i => (f i).val.1,fun i => (f i).val.2,fun i => (f i).property,e,k⟩

variable [IsRegularσFrame X]

theorem closed_patch (n : D ≠ ⊥) :
    ∃ u, VisibleOn F (closedSub u) ∧ ¬ Disjoint D (closedSub u) := by
  obtain ⟨_,_,t,l,k⟩ := locally_closed_patch fit faith basis h n
  obtain ⟨u,s,r⟩ := closed_refinement faith.clopen_generated l k
  exact ⟨u,t.down s,r⟩

theorem closed_cover :
    ∃ u : ℕ → X, (∀ n, VisibleOn F (closedSub (u n))) ∧
      (⨅ n, openSub (u n)) = ⊥ ∧ ∀ Z : L, Z = ⨆ n, Z ⊓ closedSub (u n) := by
  let I := {x : X // VisibleOn F (closedSub x)}
  let a : I := ⟨⊤,by
    rw [← openSub_eq_closedSub isCompl_bot_top,openSub_bot]
    exact VisibleOn.empty _⟩
  have hit (Z : L) (n : Z ≠ ⊥) : ∃ i : I, ¬ Disjoint Z (closedSub i.val) := by
    obtain ⟨u,t,k⟩ := closed_patch fit faith basis h n
    exact ⟨⟨u,t⟩,k⟩
  obtain ⟨f,e,k⟩ := select_hits countableMeets_bot _ _
    (fun i : I => closedSub_isCompl_openSub i.val) a hit
  exact ⟨fun i => (f i).val,fun i => (f i).property,e,k⟩

end SigmaSublocale
end
