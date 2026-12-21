/-
Copyright (c) 2026 LocaleLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LocaleLean contributors
-/
import LocaleLean.Integration.BandAlgebra

/-! # Normal finite measures on the complete Boolean algebra of bands

Project a finite law onto a band and take the total. This preserves
nonempty directed joins, even for an arbitrary σ-frame of observations.
-/

open scoped ENNReal
open SigmaCompleteLattice
noncomputable section
namespace SigmaValuation.FiniteLaw
variable {X : Type*} [SigmaFrame X]
  {μ ν ρ τ : FiniteLaw X} {A B : SigmaSublocale X}

namespace Band
variable {U V W : Band X}

def restrictLaw (U : Band X) (μ : FiniteLaw X) := proj U.carrier μ

theorem belongs (U : Band X) (μ : FiniteLaw X) : U.restrictLaw μ ∈ U := in_proj _ _

theorem le_restrictLaw : ν ≤ U.restrictLaw μ ↔ ν ≤ μ ∧ ν ∈ U := by
  rw [restrictLaw,le_proj,U.fixed]
  rfl

theorem restrict_le (U : Band X) (μ : FiniteLaw X) : U.restrictLaw μ ≤ μ := proj_le _ _

theorem monotone (μ : FiniteLaw X) : Monotone (fun U : Band X => U.restrictLaw μ) :=
  fun _ _ h => le_restrictLaw.mpr ⟨restrict_le _ _,h (belongs _ _)⟩

theorem restrict_eq : U.restrictLaw μ = μ ↔ μ ∈ U := by
  rw [restrictLaw,proj_iff,U.fixed]
  rfl

theorem restrict_zero : U.restrictLaw μ = 0 ↔ μ ∈ Uᶜ := proj_zero_iff

theorem split (U : Band X) (μ : FiniteLaw X) :
    U.restrictLaw μ + Uᶜ.restrictLaw μ = μ := sum _ _

theorem restrict_add (U : Band X) (μ ν : FiniteLaw X) :
    U.restrictLaw (μ + ν) = U.restrictLaw μ + U.restrictLaw ν := proj_add _ _ _

theorem restrict_inf (U V : Band X) (μ : FiniteLaw X) :
    (U ⊓ V).restrictLaw μ = U.restrictLaw (V.restrictLaw μ) := by
  apply eq_of_forall_le_iff
  intro ρ
  rw [le_restrictLaw,le_restrictLaw,le_restrictLaw,mem_inf,and_assoc]
  exact and_congr_right' and_comm

theorem restrict_sup (U V : Band X) (μ : FiniteLaw X) :
    (U ⊔ V).restrictLaw μ = U.restrictLaw μ + (Uᶜ ⊓ V).restrictLaw μ := by
  rw [inf_comm,restrict_inf]
  conv_lhs => rw [← split U μ,restrict_add,restrict_eq.mpr
    ((show U ≤ U ⊔ V from le_sup_left) (belongs _ _))]
  congr 1
  apply le_antisymm _ (monotone _ le_sup_right)
  refine le_restrictLaw.mpr ⟨restrict_le _ _,?_⟩
  have h := remainder ((U ⊔ V).belongs (Uᶜ.restrictLaw μ))
  change Uᶜ.restrictLaw _ ∈ V at h
  rwa [restrict_eq.mpr (down (belongs Uᶜ _) (restrict_le _ _))] at h

theorem modular (U V : Band X) (μ : FiniteLaw X) :
    U.restrictLaw μ + V.restrictLaw μ =
    (U ⊔ V).restrictLaw μ + (U ⊓ V).restrictLaw μ := by
  rw [restrict_sup,restrict_inf,restrict_inf,add_assoc,
    add_comm (Uᶜ.restrictLaw _),split]

theorem filter {ι : Type*} [Nonempty ι] {f : ι → Band X} (d : Directed (· ≥ ·) f)
    (μ : FiniteLaw X) (x : X) :
    (⨅ i, f i).restrictLaw μ x = ⨅ i, (f i).restrictLaw μ x := by
  let g i := (f i).restrictLaw μ
  have h : Directed (· ≥ ·) g := fun i j => by
    obtain ⟨k,l,u⟩ := d i j
    exact ⟨k,monotone _ l,monotone _ u⟩
  apply le_antisymm (le_iInf fun i => eval_le (monotone μ (iInf_le f i)) x)
  have l (i) : filtered g h ≤ (f i).restrictLaw μ := filtered_le h i
  have m : filtered g h ∈ ⨅ i, f i :=
    single_le.mp (le_iInf fun i => single_le.mpr (le_restrictLaw.mp (l i)).2)
  exact eval_le (le_restrictLaw.mpr
    ⟨(le_restrictLaw.mp (l (Classical.arbitrary ι))).1,m⟩) _

theorem diff (U : Band X) (μ : FiniteLaw X) (x : X) :
    μ x - Uᶜ.restrictLaw μ x = U.restrictLaw μ x := by
  have e := congrArg (fun ν : FiniteLaw X => ν x) (split U μ)
  change U.restrictLaw μ x + Uᶜ.restrictLaw μ x = μ x at e
  exact e ▸ ENNReal.add_sub_cancel_right ((Uᶜ.restrictLaw μ).ne_top x)

theorem directed {ι : Type*} [Nonempty ι] {f : ι → Band X} (d : Directed (· ≤ ·) f)
    (μ : FiniteLaw X) (x : X) :
    (⨆ i, f i).restrictLaw μ x = ⨆ i, (f i).restrictLaw μ x := by
  have h : Directed (· ≥ ·) (fun i => (f i)ᶜ) := fun i j => by
    obtain ⟨k,l,u⟩ := d i j
    exact ⟨k,compl_le_compl l,compl_le_compl u⟩
  rw [← diff,compl_iSup,filter h,ENNReal.sub_iInf]
  exact iSup_congr fun i => diff _ _ _

end Band

def bandLaw (μ : FiniteLaw X) : FiniteLaw (Band X) where
  val := {
    toFun U := U.restrictLaw μ ⊤
    map_bot' := by rw [Band.mem_bot.mp (Band.belongs ⊥ _),zero_apply]
    monotone' := fun _ _ l => eval_le (Band.monotone _ l) _
    modular' := fun U V => congrArg (fun ν : FiniteLaw X => ν ⊤) (Band.modular U V μ)
    σcontinuous' := fun _ m => Band.directed m.directed_le _ _ }
  finite := ⟨(Band.restrictLaw ⊤ μ).ne_top _⟩

theorem bandLaw_apply (μ : FiniteLaw X) (U : Band X) :
    μ.bandLaw U = U.restrictLaw μ ⊤ := rfl

@[simp] theorem bandLaw_top (μ : FiniteLaw X) : μ.bandLaw ⊤ = μ ⊤ := by
  rw [bandLaw_apply,Band.restrict_eq.mpr (Band.mem_top _)]

theorem bandLaw_zero : μ.bandLaw U = 0 ↔ μ ∈ Uᶜ := by
  rw [bandLaw_apply,← Band.restrict_zero]
  exact ⟨eq_zero_of_top,fun e => by rw [e,zero_apply]⟩

theorem bandLaw_full : μ.bandLaw U = μ ⊤ ↔ μ ∈ U := by
  rw [bandLaw_apply,← Band.restrict_eq]
  exact ⟨eq_of_total (Band.restrict_le _ _),fun e => by rw [e]⟩

theorem bandLaw_add (μ ν : FiniteLaw X) : (μ + ν).bandLaw = μ.bandLaw + ν.bandLaw :=
  ext fun U => by rw [bandLaw_apply,Band.restrict_add]; rfl

theorem bandLaw_continuous (μ : FiniteLaw X) : μ.bandLaw.val.IsContinuous := by
  intro D d ne
  have := ne.to_subtype
  rw [sSup_eq_iSup',iSup_subtype']
  exact Band.directed d.directed_val μ ⊤

end SigmaValuation.FiniteLaw
end
