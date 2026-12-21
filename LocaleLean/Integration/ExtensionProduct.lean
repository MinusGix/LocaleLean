/-
Copyright (c) 2026 LocaleLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LocaleLean contributors
-/
import LocaleLean.Integration.Exhaustion

/-! # All extensions of a σ-finite observable law

The extension space is a product over the finite increments of any
exhaustion. No compatibility conditions are needed. The bijection
preserves and reflects pointwise comparison and cocontinuity on
filtered sets with a finite member.
-/

open scoped ENNReal
open SigmaCompleteLattice
noncomputable section
namespace SigmaValuation
open SigmaSublocale (openSub closedSub openSub_inf openSub_mono openSub_bot openSub_top)
open FiniteLaw
variable {X : Type*} [SigmaFrame X] {μ : SigmaValuation X}

section Series
variable {Y : Type*} [SigmaCompleteLattice Y] (ν : ℕ → SigmaValuation Y)

def series : SigmaValuation Y where
  toFun x := ∑' n, ν n x
  map_bot' := by simp
  monotone' := fun _ _ l => tsum_le_tsum fun n => (ν n).mono l
  modular' x y := by
    rw [← tsum_add,← tsum_add]
    exact tsum_congr fun n => (ν n).modular x y
  σcontinuous' f m := by
    have mono (n) : Monotone (fun i => ν n (f i)) := fun _ _ l => (ν n).mono (m l)
    simp_rw [fun n => (ν n).σcontinuous m,tsum_eq_iSup_sum,
      ENNReal.finsetSum_iSup_of_monotone mono]
    exact iSup_comm

theorem series_apply (x : Y) : series ν x = ∑' n, ν n x := rfl

end Series

abbrev Extensions (μ : SigmaValuation X) :=
  {ρ : SigmaValuation (SigmaSublocale X) // ρ.onOpens = μ}

namespace Exhaustion
variable (E : Exhaustion μ) {ρ τ : SigmaValuation (SigmaSublocale X)}

theorem restricted (h : ρ.onOpens = μ) (n) :
    (ρ.cut (openSub_isCompl_closedSub (E.u n))).onOpens = (E.stage n).val := by
  rw [cut_opens,h]
  rfl

theorem component (h : ρ.onOpens = μ) (n) :
    (ρ.cut (E.comp n)).onOpens = (E.incrementLaw n).val := by
  apply SigmaValuation.ext
  intro x
  have k := (closedSub_isCompl_openSub (E.u n)).inf_sup (openSub_isCompl_closedSub x)
  have e := agree_compl (E.restricted h (n+1)) k
  rw [price_cut,cut_apply] at e
  change ρ (openSub x ⊓ (openSub (E.u (n+1)) ⊓ closedSub (E.u n))) = _
  rwa [inf_comm (closedSub (E.u n)),inf_right_comm,inf_assoc] at e

theorem finite_shell (h : ρ.onOpens = μ) (n) : ρ (E.shell n) ≠ ∞ :=
  ne_top_of_le_ne_top (show ρ (openSub (E.u (n+1))) ≠ ∞ from
    (DFunLike.congr_fun h _).trans_ne (E.fin (n+1))) (ρ.mono inf_le_left)

theorem slice_add (ρ : SigmaValuation (SigmaSublocale X)) (n) (Z : SigmaSublocale X) :
    ρ (Z ⊓ openSub (E.u n)) + ρ (Z ⊓ E.shell n) = ρ (Z ⊓ openSub (E.u (n+1))) := by
  have le := openSub_mono (E.mono (Nat.le_succ n))
  have t := ρ.cut_add (openSub_isCompl_closedSub (E.u n)) (Z ⊓ openSub (E.u (n+1)))
  simpa only [cut_apply,inf_assoc,inf_eq_right.mpr le,shell] using t

theorem sum_shells (ρ : SigmaValuation (SigmaSublocale X)) (n) (Z : SigmaSublocale X) :
    ∑ i ∈ Finset.range n, ρ (Z ⊓ E.shell i) = ρ (Z ⊓ openSub (E.u n)) := by
  induction n with
  | zero => simp [E.start,openSub_bot]
  | succ n ih => rw [Finset.sum_range_succ,ih,E.slice_add]

theorem tsum_shells (ρ : SigmaValuation (SigmaSublocale X)) (Z : SigmaSublocale X) :
    ∑' i, ρ (Z ⊓ E.shell i) = ρ Z := by
  rw [ENNReal.tsum_eq_iSup_nat]
  simp only [E.sum_shells]
  exact (ρ.open_exhaustion E.mono E.full Z).symm

abbrev Factors := ∀ n, Extensions (E.incrementLaw n).val

def components (r : Extensions μ) : E.Factors :=
  fun n => ⟨r.val.cut (E.comp n),E.component r.property n⟩

def assemble (s : E.Factors) : Extensions μ :=
  ⟨series fun n => (s n).val,SigmaValuation.ext fun x =>
    (tsum_congr fun n => DFunLike.congr_fun (s n).property x).trans (E.tsum_increments x)⟩

theorem factor_supported (s : E.Factors) (i) (Z) :
    (s i).val (Z ⊓ E.shell i) = (s i).val Z :=
  finite_supported (s i).property (E.comp i) (E.carrier_le_shell i) _

theorem recover (s : E.Factors) : E.components (E.assemble s) = s := by
  funext n
  apply Subtype.ext
  apply SigmaValuation.ext
  intro Z
  change ∑' i, (s i).val (Z ⊓ E.shell n) = (s n).val Z
  rw [tsum_eq_single n,E.factor_supported]
  intro i ne
  rw [← E.factor_supported s i,inf_assoc,(E.apart ne.symm).eq_bot,inf_bot_eq,map_bot]

def product : Extensions μ ≃ E.Factors where
  toFun := E.components
  invFun := E.assemble
  left_inv r := Subtype.ext (SigmaValuation.ext (E.tsum_shells r.val))
  right_inv := E.recover

theorem order_iff :
    (∀ A, ρ A ≤ τ A) ↔ ∀ n A, ρ.cut (E.comp n) A ≤ τ.cut (E.comp n) A := by
  refine ⟨fun h _ _ => h _,fun h A => ?_⟩
  rw [← E.tsum_shells ρ A,← E.tsum_shells τ A]
  exact tsum_le_tsum fun i => h i A

theorem exists_iff : Nonempty (Extensions μ) ↔
    ∀ n, Nonempty (Extensions (E.incrementLaw n).val) :=
  ⟨fun ⟨r⟩ n => ⟨E.components r n⟩,fun h => ⟨E.assemble fun n => (h n).some⟩⟩


theorem cocontinuous_iff (h : ρ.onOpens = μ) :
    ρ.IsCocontinuousOnFinite ↔ ∀ n, (ρ.cut (E.comp n)).IsCocontinuous := by
  refine ⟨fun d n => ρ.cut_cocontinuous d _ (E.finite_shell h n),fun d => ?_⟩
  refine ρ.cocontinuous_of_cuts (fun i => openSub_isCompl_closedSub (E.u i))
    (ρ.open_exhaustion E.mono E.full) (fun n => ?_)
  induction n with
  | zero =>
    intro S _ ne
    have : Nonempty S := ne.to_subtype
    unfold IsCocontinuousOn
    simp only [cut_apply,E.start,openSub_bot,inf_bot_eq,map_bot,iInf_subtype',iInf_const]
  | succ n ih =>
    exact cocontinuous_sum _ (ν := ρ.cut (openSub_isCompl_closedSub (E.u n)))
      (τ := ρ.cut (E.comp n)) (fun Z => (E.slice_add ρ n Z).symm) ih (d n)

theorem product_cocontinuous (r : Extensions μ) :
    r.val.IsCocontinuousOnFinite ↔ ∀ n, (E.product r n).val.IsCocontinuous :=
  E.cocontinuous_iff r.property

include E in
theorem unique (s : ρ.onOpens = μ) (t : τ.onOpens = μ)
    (h : ρ.IsCocontinuousOnFinite) (k : τ.IsCocontinuousOnFinite) : ρ = τ := by
  have left := (E.cocontinuous_iff s).mp h
  have right := (E.cocontinuous_iff t).mp k
  apply SigmaValuation.ext
  intro Z
  rw [← E.tsum_shells ρ Z,← E.tsum_shells τ Z]
  refine tsum_congr fun n => ?_
  have a := (FiniteLaw.cocontinuous_iff (E.component s n)).mp (left n) Z
  have b := (FiniteLaw.cocontinuous_iff (E.component t n)).mp (right n) Z
  exact a.trans b.symm

end Exhaustion

end SigmaValuation
end
