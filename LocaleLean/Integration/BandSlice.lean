/-
Copyright (c) 2026 LocaleLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LocaleLean contributors
-/
import LocaleLean.Integration.BandGeneration
import LocaleLean.Integration.BandKernel
import LocaleLean.Integration.IntervalCharge

/-! # The probability algebra supported by a finite law

The band measure is faithful on the interval below its principal
band. It is faithful on all bands exactly for a control law.
-/

open scoped ENNReal
open SigmaCompleteLattice
noncomputable section
namespace SigmaValuation.FiniteLaw
variable {X : Type*} [SigmaFrame X]
  {μ ν ρ τ : FiniteLaw X} {A B : SigmaSublocale X}
namespace Band
variable {U V : Band X}

instance (V : Band X) : CompleteBooleanAlgebra (Set.Iic V) :=
  { (inferInstance : CompleteLattice (Set.Iic V)),
    DistribLattice.booleanAlgebraOfComplemented (Set.Iic V) with }

def below (U V : Band X) : Set.Iic U := ⟨U ⊓ V,Set.mem_Iic.mpr inf_le_left⟩

theorem le_below {W : Set.Iic U} : W ≤ below U V ↔ W.val ≤ V :=
  ⟨fun k => (show W.val ≤ U ⊓ V from k).trans inf_le_right,fun k => le_inf W.property k⟩

theorem below_mono (U : Band X) : Monotone (below U) :=
  fun _ _ l => le_below.mpr (inf_le_right.trans l)

def cut (U : Band X) : CompleteLatticeHom (Band X) (Set.Iic U) where
  toFun := below U
  map_sInf' S := by
    apply eq_of_forall_le_iff
    intro W
    simp only [le_sInf_iff,le_below,Set.forall_mem_image]
  map_sSup' S := by
    apply Subtype.ext
    rw [Set.Iic.coe_sSup,Set.image_image,sSup_image]
    exact inf_sSup_eq

theorem cut_apply (U V : Band X) : (cut U V).val = U ⊓ V := rfl

theorem cut_onto (U : Band X) : Function.Surjective (cut U) :=
  fun W => ⟨W.val,Subtype.ext (inf_eq_right.mpr W.property)⟩

theorem principal_restrict_eq (l : U ≤ principal μ) :
    principal (U.restrictLaw μ) = U := (principal_restrict _ _).trans (inf_eq_left.mpr l)

theorem faithful_below (v : V ≤ principal μ) (l : U ≤ V)
    (e : μ.bandLaw U = μ.bandLaw V) : U = V := by
  have t := eq_of_total (monotone μ l) e
  exact (principal_restrict_eq (l.trans v)).symm.trans
    ((congrArg principal t).trans (principal_restrict_eq v))

theorem control_iff : μ.Controls ↔ principal μ = ⊤ := by
  refine ⟨fun c => top_unique (fun ν _ => mem_principal.mpr (c ν)),fun e ν => ?_⟩
  exact mem_principal.mp (e.symm ▸ mem_top _)

theorem band_faithful : Random.IsFaithful μ.bandLaw.val ↔ μ.Controls := by
  rw [control_iff]
  refine ⟨fun f => f _ _ le_top ?_,fun e U V l t => faithful_below (e.symm ▸ le_top) l t⟩
  rw [bandLaw_top]
  exact bandLaw_full.mpr (principal_le.mp le_rfl)

def measureBelow (μ : FiniteLaw X) : SigmaValuation (Set.Iic (principal μ)) :=
  μ.bandLaw.val.interval _

@[simp] theorem measure_apply (μ : FiniteLaw X) (U : Set.Iic (principal μ)) :
    measureBelow μ U = μ.bandLaw U.val := rfl

theorem measure_cut (μ : FiniteLaw X) (U : Band X) :
    measureBelow μ (cut (principal μ) U) = μ.bandLaw U := by
  rw [measure_apply,cut_apply,inf_comm,bandLaw_apply,restrict_inf,
    restrict_eq.mpr (principal_le.mp le_rfl),bandLaw_apply]

theorem measure_faithful (μ : FiniteLaw X) : Random.IsFaithful (measureBelow μ) :=
  fun _ V l t => Subtype.ext (faithful_below V.property l t)

instance (μ : FiniteLaw X) : (measureBelow μ).IsFiniteValuation :=
  ⟨μ.bandLaw.ne_top _⟩

end Band
end SigmaValuation.FiniteLaw
end
