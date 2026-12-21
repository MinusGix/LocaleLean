/-
Copyright (c) 2026 LocaleLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LocaleLean contributors
-/
import LocaleLean.Integration.PrincipalAgreement
import LocaleLean.Integration.SimultaneousTests
import LocaleLean.SigmaSublocale.DisjointSum

/-! # Making a complemented region observable

Splitting the logic at a complementary pair preserves the region
lattice and includes all old opens. It preserves principal agreement
exactly when each side is an arbitrary join of old opens.
-/

open SigmaSublocale (openSub closedSub IsFitted openSub_inf openSub_sup openSub_bot openSub_top)
open LocaleLean.Integration
noncomputable section
namespace Observable
variable {X : Type*} [SigmaFrame X] {A B : SigmaSublocale X}

abbrev SplitLogic (A B : SigmaSublocale X) := SumOpens A.Quotient B.Quotient

namespace SplitLogic

variable (h : IsCompl A B)
def regions : SigmaSublocale (SplitLogic A B) ≃o SigmaSublocale X :=
  SumOpens.regions.symm.trans (SigmaSublocale.splitAt h).symm

theorem fitted (fit : IsFitted X) : IsFitted (SplitLogic A B) :=
  SumOpens.fitted (Conditioning.fitted_quotient fit _) (Conditioning.fitted_quotient fit _)

theorem prices (fit : IsFitted X) (μ : SigmaValuation X) [μ.IsFiniteValuation]
    (Z : SigmaSublocale (SplitLogic A B)) :
    (μ.along fit (regions h)).outerSub Z = μ.outerSub (regions h Z) :=
  μ.along_outer fit _ (fitted fit) Z

def family := Set.range (regions h ∘ openSub)

theorem form (x y : X) :
    regions h (openSub (α := SplitLogic A B)
      (SigmaSublocale.Quotient.mk A x,SigmaSublocale.Quotient.mk B y)) =
    openSub x ⊓ A ⊔ openSub y ⊓ B := by
  rw [← SumOpens.pair_open]
  change (SigmaSublocale.splitAt h).symm (SumOpens.regions.symm
    (SumOpens.regions (openSub (SigmaSublocale.Quotient.mk A x),
      openSub (SigmaSublocale.Quotient.mk B y)))) = _
  rw [OrderIso.symm_apply_apply]
  change A.comap (openSub (SigmaSublocale.Quotient.mk A x)) ⊔
    B.comap (openSub (SigmaSublocale.Quotient.mk B y)) = _
  rw [SigmaSublocale.comap_open,SigmaSublocale.comap_open]

theorem mem_iff {Z} :
    Z ∈ family h ↔ ∃ x y : X, openSub x ⊓ A ⊔ openSub y ⊓ B = Z := by
  constructor
  · rintro ⟨⟨x,y⟩,rfl⟩
    induction x using SigmaSublocale.Quotient.inductionOn
    induction y using SigmaSublocale.Quotient.inductionOn
    exact ⟨_,_,(form h _ _).symm⟩
  rintro ⟨x,y,rfl⟩
  exact ⟨_,form h x y⟩

theorem contains : Set.range openSub ⊆ family h := by
  rintro _ ⟨x,rfl⟩
  exact (mem_iff h).mpr ⟨x,x,by rw [← inf_sup_left,h.sup_eq_top,inf_top_eq]⟩

theorem left : A ∈ family h :=
  (mem_iff h).mpr ⟨⊤,⊥,by rw [openSub_top,openSub_bot,top_inf_eq,bot_inf_eq,sup_bot_eq]⟩

theorem right : B ∈ family h :=
  (mem_iff h).mpr ⟨⊥,⊤,by rw [openSub_top,openSub_bot,top_inf_eq,bot_inf_eq,bot_sup_eq]⟩

theorem same_iff : family h = Set.range openSub ↔
    A ∈ Set.range openSub ∧ B ∈ Set.range openSub := by
  refine ⟨fun e => ⟨e ▸ left h,e ▸ right h⟩,fun ⟨a,b⟩ => Set.Subset.antisymm ?_ (contains h)⟩
  intro Z m
  obtain ⟨x,y,rfl⟩ := (mem_iff h).mp m
  obtain ⟨u,e⟩ := a
  obtain ⟨v,d⟩ := b
  exact ⟨(x ⊓ u) ⊔ (y ⊓ v),by rw [openSub_sup,openSub_inf,openSub_inf,e,d]⟩

end SplitLogic

def Joined (A : SigmaSublocale X) :=
  ∀ C D, PrincipalAgreement (Set.range openSub) C D → (A ≤ C ↔ A ≤ D)

theorem joined_iff :
    Joined A ↔ ∃ S ⊆ Set.range openSub, sSup S = A := by
  refine ⟨fun h => recovered_principal.mp fun B e => (h A B e).mp le_rfl,?_⟩
  rintro ⟨s,k,rfl⟩ C D e
  exact ⟨fun l => sSup_le fun _ m => (principal_iff.mp e _ (k m)).mp ((le_sSup m).trans l),
    fun l => sSup_le fun _ m => (principal_iff.mp e _ (k m)).mpr ((le_sSup m).trans l)⟩

theorem joined_open (x : X) : Joined (openSub x) :=
  fun _ _ e => principal_iff.mp e _ (Set.mem_range_self x)

private theorem cut_le (C D : SigmaSublocale X) (u : X) :
    openSub u ⊓ C ≤ D ↔ C ≤ D ⊔ closedSub u := by
  have k := openSub_isCompl_closedSub u
  constructor
  · intro l
    calc
      C = openSub u ⊓ C ⊔ closedSub u ⊓ C := by rw [← inf_sup_right,k.sup_eq_top,top_inf_eq]
      _ ≤ _ := sup_le_sup l inf_le_left
  intro l
  refine (inf_le_inf_left (openSub u) l).trans ?_
  rw [inf_sup_left,k.inf_eq_bot,sup_bot_eq]
  exact inf_le_right

theorem Joined.cut (a : Joined A) (u : X) : Joined (openSub u ⊓ A) := by
  intro C D e
  rw [cut_le,cut_le]
  apply a
  apply principal_iff.mpr
  rintro _ ⟨x,rfl⟩
  rw [← cut_le,← cut_le,← openSub_inf]
  exact principal_iff.mp e _ (Set.mem_range_self _)

theorem SplitLogic.principal_iff_same (h : IsCompl A B) :
    PrincipalAgreement (family h) = PrincipalAgreement (Set.range openSub) ↔
    Joined A ∧ Joined B := by
  constructor
  · intro eq
    have k {Z} (m : Z ∈ family h) : Joined Z := by
      intro C D e
      rw [← eq] at e
      exact principal_iff.mp e _ m
    exact ⟨k (left h),k (right h)⟩
  rintro ⟨a,b⟩
  funext C D
  apply propext
  refine ⟨fun e _ m => e (contains h m),fun e => principal_iff.mpr ?_⟩
  intro Z m
  obtain ⟨x,y,rfl⟩ := (mem_iff h).mp m
  rw [sup_le_iff,sup_le_iff,a.cut x C D e,b.cut y C D e]

end Observable
end
