/-
Copyright (c) 2026 LocaleLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LocaleLean contributors
-/
import LocaleLean.Integration.MatchedPartition
import LocaleLean.Integration.StreamHomeomorphism

/-! # The logic on a matched pair of sublocales -/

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

theorem comap_inj (A : L) : Function.Injective (comap A) :=
  fun _ _ h => (comapOrderIso A).injective (Subtype.ext h)

def intervalMap (m : e C = A) :
    SigmaSublocale C.Quotient ≃o SigmaSublocale A.Quotient := by
  subst A
  exact (comapOrderIso C).trans ((e.Iic C).trans (comapOrderIso (e C)).symm)

theorem intervalMap_apply (m : e C = A) (Z : SigmaSublocale C.Quotient) :
    comap A (intervalMap e m Z) = e (comap C Z) := by
  subst A
  exact congrArg Subtype.val ((comapOrderIso (e C)).apply_symm_apply
    (e.Iic C (comapOrderIso C Z)))

theorem intervalMap_symm (m : e C = A) (D : SigmaSublocale A.Quotient) :
    comap C ((intervalMap e m).symm D) = e.symm (comap A D) := by
  apply e.injective
  rw [← intervalMap_apply e m,OrderIso.apply_symm_apply,e.apply_symm_apply]

theorem intervalMap_project (m : e C = A) (Z : SigmaSublocale Y) :
    intervalMap e m (pullback (Quotient.mkHom C) Z) = pullback (Quotient.mkHom A) (e Z) := by
  apply comap_inj
  rw [intervalMap_apply,comap_pullback,comap_pullback,e.map_inf,m]

theorem relative_iso (fit : IsFitted Y) (m : e C = A) (a : VisibleOn e A)
    (c : VisibleOn e.symm C) :
    ∃! r : C.Quotient ≃o A.Quotient, r.sublocales = intervalMap e m := by
  apply (logic_iso_iff (Conditioning.fitted_quotient fit C) _).mpr
  apply Set.Subset.antisymm
  · rintro _ ⟨v,rfl⟩
    induction v using SigmaSublocale.Quotient.inductionOn
    rename_i y
    obtain ⟨x,k⟩ := a y
    refine ⟨Quotient.mk A x,comap_inj A ?_⟩
    rw [Function.comp_apply,intervalMap_apply,comap_open,comap_open,e.map_inf,m,k]
  rintro _ ⟨v,rfl⟩
  induction v using SigmaSublocale.Quotient.inductionOn
  rename_i x
  obtain ⟨y,k⟩ := c x
  refine ⟨Quotient.mk C y,comap_inj A ?_⟩
  rw [Function.comp_apply,intervalMap_apply,comap_open,comap_open,← k,e.map_inf,
    e.apply_symm_apply,m]

end SigmaSublocale
end
