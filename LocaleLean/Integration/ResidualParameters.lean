/-
Copyright (c) 2026 LocaleLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LocaleLean contributors
-/
import LocaleLean.Integration.IntervalCharge

/-! # Parameterizing the whole space of extensions

If the σ-ideals of opens are principal, choose a compatible family
of laws on the finite patches and, independently, a valuation on
the remaining interval with prescribed infinities. Together these
data specify an extension uniquely, even at infinite prices.
The construction always gives an injection.
-/

open scoped ENNReal
open SigmaCompleteLattice
noncomputable section
namespace SigmaValuation
open SigmaSublocale (openSub closedSub openSub_inf openSub_mono openSub_bot openSub_top)
open FiniteLaw
variable {X : Type*} [SigmaFrame X] {μ : SigmaValuation X}
variable {A B : SigmaSublocale X}

def localValue (μ : SigmaValuation X) (x : X) : ℝ≥0∞ :=
  ⨆ u : μ.Patch, μ (u.val ⊓ x)

/-- The test restricted to the residual interval. -/
def residualCut (μ : SigmaValuation X) (A : SigmaSublocale X) : Set.Iic μ.remainder :=
  ⟨A ⊓ μ.remainder,show A ⊓ μ.remainder ≤ μ.remainder from inf_le_right⟩

def Residual (μ : SigmaValuation X) :=
  {ν : SigmaValuation (Set.Iic μ.remainder) // ∀ x,
    μ x = ∞ → μ.localValue x ≠ ∞ → ν (μ.residualCut (openSub x)) = ∞}

theorem cut_bot_of_covered (l : A ∈ μ.covered) : μ.residualCut A = ⊥ :=
  Subtype.ext (covered_iff_disjoint.mp l).eq_bot

namespace PatchFamily

@[ext] theorem ext {F G : PatchFamily μ} (h : ∀ u A, F.law u A = G.law u A) :
    F = G := by
  have e : F.law = G.law := funext fun u => SigmaValuation.ext (h u)
  cases F
  cases G
  congr

variable (F : PatchFamily μ)

theorem sum_zero (k : A ≤ μ.remainder) : F.sum A = 0 := by
  rw [sum_apply]
  apply bot_unique
  apply iSup_le
  intro u
  have d := (covered_iff_disjoint.mp (covered_finite u.property)).symm.mono_left k
  rw [← F.sum_cut u A,d.eq_bot,F.sum.map_bot]
  exact le_rfl

def glue (ν : μ.Residual) : Extensions μ where
  val := F.sum.plus ((pad ν.val).slice μ.remainder_distributes)
  property := by
    refine SigmaValuation.ext fun x => ?_
    change F.sum (openSub x) + pad ν.val (openSub x ⊓ μ.remainder) = μ x
    rw [pad_on _ inf_le_right]
    change F.sum (openSub x) + ν.val (μ.residualCut (openSub x)) = μ x
    by_cases k : μ x = ∞
    · rw [k,F.sum_opens]
      change μ.localValue x + _ = ∞
      by_cases t : μ.localValue x = ∞
      · rw [t,top_add]
      rw [ν.property x k t,add_top]
    rw [cut_bot_of_covered (covered_finite k),ν.val.map_bot,add_zero,
      F.sum_covered (covered_finite k)]

theorem glue_apply (ν : μ.Residual) (A) :
    (F.glue ν).val A = F.sum A + ν.val (μ.residualCut A) :=
  congrArg (F.sum A + ·) (pad_on ν.val inf_le_right)

theorem glue_matches (ν : μ.Residual) : F.Matches (F.glue ν) := by
  intro u A
  rw [glue_apply,F.sum_cut,cut_bot_of_covered
    (μ.covered_lower inf_le_right (covered_finite u.property)),ν.val.map_bot,add_zero]

theorem glue_patch (ν : μ.Residual) : ofExtension (F.glue ν) = F :=
  ext (F.glue_matches ν)

theorem glue_residual (ν : μ.Residual) :
    (F.glue ν).val.interval μ.remainder = ν.val := by
  refine SigmaValuation.ext fun A => ?_
  change (F.glue ν).val A.val = _
  have e : μ.residualCut A.val = A := Subtype.ext (inf_eq_left.mpr A.property)
  rw [F.glue_apply,F.sum_zero A.property,zero_add,e]

end PatchFamily

def parameters (μ : SigmaValuation X) :
    (PatchFamily μ × Residual μ) ↪ Extensions μ where
  toFun t := t.1.glue t.2
  inj' := by
    rintro ⟨F,p⟩ ⟨G,q⟩ (e : F.glue p = G.glue q)
    have h : F = G := by rw [← F.glue_patch p,e,G.glue_patch]
    have k : p = q := Subtype.ext (by rw [← F.glue_residual p,e,G.glue_residual])
    exact Prod.ext h k

variable (pr : SigmaFrame.HasPrincipalIdeals X)
include pr

def residue (ρ : Extensions μ) : Residual μ where
  val := ρ.val.interval μ.remainder
  property x k t := by
    have b : ρ.val (openSub x) = μ x := DFunLike.congr_fun ρ.property x
    rw [split_remainder pr ρ,PatchFamily.sum_opens,k,ENNReal.add_eq_top] at b
    exact b.resolve_left t

theorem recover_extension (ρ : Extensions μ) :
    (PatchFamily.ofExtension ρ).glue (residue pr ρ) = ρ :=
  Subtype.ext (SigmaValuation.ext fun A => by
    rw [PatchFamily.glue_apply]; exact (split_remainder pr ρ A).symm)

def parameterEquiv (μ : SigmaValuation X) :
    (PatchFamily μ × Residual μ) ≃ Extensions μ where
  toFun := parameters μ
  invFun ρ := (PatchFamily.ofExtension ρ,residue pr ρ)
  left_inv t := (parameters μ).injective (recover_extension pr (parameters μ t))
  right_inv := recover_extension pr

end SigmaValuation
end
