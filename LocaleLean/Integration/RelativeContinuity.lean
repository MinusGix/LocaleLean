/-
Copyright (c) 2026 LocaleLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LocaleLean contributors
-/
import LocaleLean.Integration.RegularPatches
import LocaleLean.Integration.SimultaneousTests
import LocaleLean.Integration.NullEnvelope

/-! # Continuity on a region

Restricting the domain to a sublocale means pulling back along
the quotient. A nonempty region supporting a faithful finite law
contains a nonempty relatively open part on which a given coframe
map to a regular logic is continuous.
-/

open LocaleLean.Integration Order SigmaValuation SigmaCompleteLattice
noncomputable section
namespace SigmaSublocale
variable {X Y : Type*} [SigmaFrame X] [SigmaFrame Y]
local notation "L" => SigmaSublocale X
local notation "B" => Clopen (SigmaSublocale X)
variable {μ : SigmaValuation X} [IsFiniteValuation μ]
  {F : SigmaSublocale Y → SigmaSublocale X} {A D : SigmaSublocale X}

theorem comap_pullback (A D : L) :
    comap A (pullback (Quotient.mkHom A) D) = D ⊓ A := by
  let q := Quotient.mkHom A
  have h := gc_directImage_pullback q
  refine le_antisymm (le_inf (h.l_u_le D) (comap_le _ _)) ?_
  let R : Set.Iic A := ⟨D ⊓ A,show D ⊓ A ≤ A from inf_le_right⟩
  obtain ⟨Z,e⟩ := (comapOrderIso A).surjective R
  have r : comap A Z = D ⊓ A := congrArg Subtype.val e
  rw [← r]
  exact comap_mono _ ((h Z D).mp (r.le.trans inf_le_left))

/-- Every incoming observation is relatively open on this region. -/
def VisibleOn (F : SigmaSublocale Y → L) (A : L) :=
  ∀ y, ∃ x, F (openSub y) ⊓ A = openSub x ⊓ A

theorem VisibleOn.down (m : VisibleOn F A) (l : D ≤ A) : VisibleOn F D := by
  intro y
  obtain ⟨x,k⟩ := m y
  exact ⟨x,by rw [← inf_eq_right.mpr l,← inf_assoc,k,inf_assoc,inf_eq_right.mpr l]⟩

theorem visible_iff (h : IsCoframeMap F) :
    VisibleOn F A ↔ ∃! f : Y →σ A.Quotient, pullback f = pullback (Quotient.mkHom A) ∘ F := by
  rw [pullback_iff_opens (h.comp (coframe_pullback _))]
  constructor
  · intro m y
    obtain ⟨x,k⟩ := m y
    refine ⟨Quotient.mk A x,(comapOrderIso A).injective (Subtype.ext ?_)⟩
    change comap A (openSub (Quotient.mk A x)) =
      comap A (pullback (Quotient.mkHom A) (F (openSub y)))
    rw [comap_open,comap_pullback,k]
  intro m y
  obtain ⟨v,r⟩ := m y
  induction v using SigmaSublocale.Quotient.inductionOn
  rename_i x
  refine ⟨x,?_⟩
  rw [← comap_pullback,← comap_open]
  exact congrArg (comap A) r.symm

theorem relative_patch [IsRegularσFrame Y] (fit : IsFitted X) (faith : Random.IsFaithful μ)
    (basis : SigmaFrame.HasCountableBasis X) (h : IsCoframeMap F)
    (m : NoRareFactor A) (n : A ≠ ⊥) :
    ∃ u, openSub u ⊓ A ≠ ⊥ ∧ VisibleOn F (openSub u ⊓ A) := by
  let G := pullback (Quotient.mkHom A) ∘ F
  have k : IsCoframeMap G := h.comp (coframe_pullback _)
  have z : (⊤ : A.Quotient) ≠ ⊥ := fun p => n (bot_unique
    ((le_open_iff_top_rel _ _).mpr (Quotient.mk_eq_mk.mp p) |>.trans_eq openSub_bot))
  obtain ⟨v,-,l,t⟩ := (Observable.laws_of_coframe k).regular_patch
    (Conditioning.fitted_quotient fit A)
    ((Random.onSublocale_faithful_iff μ fit A faith).mpr m)
    (basis.quotient A) (fun y => ⟨_,k.isCompl (openSub_isCompl_closedSub y)⟩) z
  induction v using SigmaSublocale.Quotient.inductionOn
  rename_i u
  refine ⟨u,fun e => l (openSub_injective ?_),fun y => ?_⟩
  · rw [openSub_bot,← comap_bot_iff A,comap_open,e]
  obtain ⟨x,r⟩ := t y
  induction x using SigmaSublocale.Quotient.inductionOn
  rename_i w
  refine ⟨w,?_⟩
  have d := congrArg (comap A) r
  change comap A (openSub (Quotient.mk A w)) = comap A (openSub (Quotient.mk A u) ⊓
    pullback (Quotient.mkHom A) (F (openSub y))) at d
  rw [comap_open,show openSub (Quotient.mk A u) =
    pullback (Quotient.mkHom A) (openSub u) from (pullback_openSub (Quotient.mkHom A) u).symm,
    ← (coframe_pullback _).map_inf,comap_pullback,inf_comm (openSub u),inf_assoc] at d
  rw [inf_comm (openSub u) A,← inf_assoc (openSub w),d,inf_comm A (openSub u),
    inf_assoc,inf_right_comm (openSub u),inf_idem]

end SigmaSublocale
end
