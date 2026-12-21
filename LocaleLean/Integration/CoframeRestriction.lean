/-
Copyright (c) 2026 LocaleLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LocaleLean contributors
-/
import LocaleLean.Integration.RegularQuotients

/-! # Restricting finite laws along arbitrary coframe maps

The receiving coframe need have no observable logic. The image of any
region can cut the images of opens, since their countable joins remain
stable under arbitrary restrictions. This forces a price bound. If the
resulting law has Boolean continuity and complemented tests satisfy the
countable chain condition, the bound is an equality everywhere.
-/

open scoped ENNReal
open Order Order.IsCoframeMap SigmaCompleteLattice
noncomputable section
namespace SigmaValuation
open SigmaSublocale (openSub openSub_top openSub_bot openSub_mono openSub_sup openSub_inf)

/-- Finite σ-valuations on an abstract region order, compared pointwise. -/
structure RegionLaw (K : Type*) [CompleteLattice K] where
  val : SigmaValuation K
  finite : val.IsFiniteValuation

attribute [instance] RegionLaw.finite

instance {K : Type*} [CompleteLattice K] : CoeFun (RegionLaw K) (fun _ => K → ℝ≥0∞) :=
  ⟨fun ρ => ρ.val⟩

@[ext] theorem RegionLaw.ext {K : Type*} [CompleteLattice K] {ρ τ : RegionLaw K}
    (h : ∀ z, ρ z = τ z) : ρ = τ := by
  obtain ⟨ρ,_⟩ := ρ
  obtain ⟨τ,_⟩ := τ
  have e : ρ = τ := SigmaValuation.ext h
  subst τ
  rfl

instance {K : Type*} [CompleteLattice K] : PartialOrder (RegionLaw K) :=
  PartialOrder.lift (fun ρ => (ρ : K → ℝ≥0∞))
    (fun _ _ h => RegionLaw.ext (congrFun h))

namespace RegionLaw
open FiniteLaw
variable {X K : Type*} [SigmaFrame X] [Coframe K] {F : SigmaSublocale X → K}
  (m : IsCoframeMap F) (o : Function.Surjective F) (ρ : RegionLaw K)
local notation "L" => SigmaSublocale X

def cutPrice (m : IsCoframeMap F) (ρ : SigmaValuation K) (z : K) :
    SigmaValuation X where
    toFun u := ρ (z ⊓ F (openSub u))
    map_bot' := by rw [openSub_bot,m.map_bot,inf_bot_eq,ρ.map_bot]
    monotone' := fun _ _ l => ρ.mono (inf_le_inf_left z (m.mono (openSub_mono l)))
    modular' x y := by
      rw [openSub_sup,openSub_inf,m.map_sup,m.map_inf,inf_sup_left,ρ.modular,
        inf_inf_inf_comm,inf_idem]
    σcontinuous' u h := by
      have j := (Observable.laws_of_coframe m).join z u
      simp only [Function.comp_apply] at j
      rw [j]
      exact ρ.σcontinuous (f := fun i => z ⊓ F (openSub (u i)))
        (fun _ _ l => inf_le_inf_left _ (m.mono (openSub_mono (h l))))

theorem cutPrice_top (p : SigmaValuation K) (z : K) : cutPrice m p z ⊤ = p z := by
  change p (z ⊓ F (openSub ⊤)) = p z
  rw [openSub_top,m.map_top,inf_top_eq]

def finiteCut (m : IsCoframeMap F) (p : SigmaValuation K) (z : K)
    (fin : p z ≠ ∞) : FiniteLaw X :=
  ⟨cutPrice m p z,⟨(cutPrice_top m p z).trans_ne fin⟩⟩

def cut (m : IsCoframeMap F) (ρ : RegionLaw K) (z : K) : FiniteLaw X :=
  finiteCut m ρ.val z (ρ.val.measure_ne_top z)

theorem cut_apply (z : K) (u : X) :
    cut m ρ z u = ρ (z ⊓ F (openSub u)) := rfl

theorem cut_top (z : K) : cut m ρ z ⊤ = ρ z := by
  rw [cut_apply,openSub_top,m.map_top,inf_top_eq]

theorem finiteCut_carrier (p : SigmaValuation K) (z : K) (fin : p z ≠ ∞) :
    (finiteCut m p z fin).carrier ≤ leastLift F z := by
  apply carrier_le.mpr
  intro u v h
  have e := congrArg F ((SigmaSublocale.rel_iff_restrictions _ _ _).mp h)
  rw [m.map_inf,m.map_inf] at e
  apply congrArg p
  rw [← inf_eq_left.mpr (m.gc_lift.le_u_l z),inf_assoc,e,inf_assoc]

theorem cut_carrier (z : K) : (cut m ρ z).carrier ≤ leastLift F z :=
  finiteCut_carrier m _ _ _

theorem cut_mono : Monotone (cut m ρ) := by
  intro x y l a b k
  simp only [cut_apply]
  rw [ρ.val.modular,inf_inf_inf_comm,inf_eq_left.mpr l,
    inf_eq_right.mpr (m.mono (openSub_mono k))]
  exact add_le_add_left (ρ.val.mono (sup_le (inf_le_inf_right _ l)
    (inf_le_inf_left _ (m.mono (openSub_mono k))))) _

def restrict (m : IsCoframeMap F) (ρ : RegionLaw K) := cut m ρ ⊤

theorem restrict_apply (u : X) : restrict m ρ u = ρ (F (openSub u)) := by
  rw [restrict,cut_apply,top_inf_eq]

theorem restrict_top : restrict m ρ ⊤ = ρ ⊤ := cut_top _ _ _

theorem restrict_carrier : (restrict m ρ).carrier ≤ support F := cut_carrier _ _ _

theorem le_price (Z : L) : ρ (F Z) ≤ (restrict m ρ).price Z := by
  have l : cut m ρ (F Z) ≤ (restrict m ρ).part Z :=
    le_part.mpr ⟨ρ.cut_mono m le_top,(ρ.cut_carrier m _).trans (m.gc_lift.l_u_le _)⟩
  rw [← ρ.cut_top m]
  exact eval_le l ⊤

theorem price_eq_of_boundary (Z : L) (b : (restrict m ρ).price (Z ⊓ ￢Z) = 0) :
    (restrict m ρ).price Z = ρ (F Z) := by
  refine le_antisymm ?_ (ρ.le_price m Z)
  apply (ENNReal.add_le_add_iff_right (ρ.val.measure_ne_top (F (￢Z)))).mp
  refine (add_le_add le_rfl (ρ.le_price m (￢Z))).trans ?_
  rw [price_modular,b,add_zero,sup_hnot_self,price_top,restrict_top,← m.map_top,
    ← sup_hnot_self Z,m.map_sup]
  exact ρ.val.map_sup _ _

theorem price_eq (cc : ComplementedCCC (SigmaSublocale X))
    (b : (restrict m ρ).BooleanContinuity) (Z : L) :
    (restrict m ρ).price Z = ρ (F Z) :=
  ρ.price_eq_of_boundary m Z ((boolean_iff_rare cc _).mp b _ (rare_boundary Z))

end RegionLaw
end SigmaValuation
end
