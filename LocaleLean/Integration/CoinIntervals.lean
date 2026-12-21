/-
Copyright (c) 2026 LocaleLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LocaleLean contributors
-/
import LocaleLean.Integration.CoinQuotients

/-! # Which intervals are copies of the whole coin lattice?

There are three conditions. The interval is nontrivial, its
bottom is relatively Gδ, and the regular part of the upper
endpoint together with the lower endpoint covers the upper one.
There is a normalized realization by a coin endomorphism.
-/

open Order Order.IsCoframeMap SigmaCompleteLattice SigmaValuation SigmaSublocale
open LocaleLean.Integration
open scoped ENNReal
noncomputable section
namespace CantorSpace.NullPieces
open NoAlarm FiniteLaw
local notation "X" => RandomOpens
local notation "L" => SigmaSublocale RandomOpens
local notation "μ" => randomValuation
open Quotients
variable {A B : SigmaSublocale RandomOpens}

structure CopyInterval (A B : L) : Prop where
  proper : A < B
  countable : RelativeTests A B
  regular : B ≤ A ⊔ ￢￢B

theorem copy_necessary (e : Set.Icc A B ≃o L) : CopyInterval A B := by
  have h := (IntervalWitness.of_iso e).tests (basis_regions X)
  refine ⟨lt_of_le_not_ge h.le ?_,h,
    (faithful_presentation_iff_regular e universal faithful).mp ⟨reference,faithful⟩⟩
  intro l
  have n : (⊤ : L) = ⊥ := e.symm.injective (Subtype.ext (le_antisymm
    ((e.symm ⊤).property.2.trans (l.trans (e.symm ⊥).property.1))
    ((e.symm ⊥).property.2.trans (l.trans (e.symm ⊤).property.1))))
  have p := (μ).outerSub_top
  rw [n,outerSub_bot,IsProbabilityValuation.measure_top] at p
  exact zero_ne_one p

theorem difference_cost (a : A ≤ B) {Z : L} (l : A ≤ Z) (h : Z ≤ B) :
    (μ).outerSub ((B \ A) ⊓ Z) = (μ).outerSub Z - (μ).outerSub A := by
  have v : A ⊔ (B \ A) ⊓ Z = Z := by
    rw [sup_inf_left,sup_eq_right.mpr l,sup_comm,sdiff_sup_cancel a,inf_eq_right.mpr h]
  have z : (μ).outerSub (A ⊓ ((B \ A) ⊓ Z)) = 0 := by
    apply (Random.null_iff_rare μ random_fitted randomValuation_faithful _).mpr
    intro W k
    exact rare_boundary A W (k.trans (sup_le_sup
      (inf_le_inf le_rfl (inf_le_left.trans sdiff_le_hnot)) le_rfl))
  have e := (μ).outerSub_modular random_fitted A ((B \ A) ⊓ Z)
  rw [v,z,add_zero] at e
  rw [← e,ENNReal.add_sub_cancel_left
    (ne_top_of_le_ne_top ((μ).measure_ne_top _) ((μ).outerSub_le_top _))]

namespace CopyInterval
variable (h : CopyInterval A B)
include h

theorem positive : (μ).outerSub A < (μ).outerSub B := by
  have n : B \ A ≠ ⊥ := fun e => h.proper.not_ge (sdiff_eq_bot_iff.mp e)
  have k := Random.positive_of_noRareFactor μ random_fitted _
    randomValuation_faithful n (noRareFactor_regular (sdiff_regular_iff.mpr h.regular))
  have v := difference_cost h.proper.le h.proper.le le_rfl
  rw [inf_eq_left.mpr sdiff_le] at v
  exact tsub_pos_iff_lt.mp (pos_iff_ne_zero.mpr (v.symm.trans_ne k))

theorem realize :
    ∃ c : X →σ X, IntervalComparison A B (pullback c) ∧ Function.Surjective (pullback c) ∧
      ∀ Z, (μ).outerSub (pullback c Z) = (μ).outerSub ((B \ A) ⊓ Z) / (μ).outerSub (B \ A) := by
  obtain ⟨Y,_,b,k,o,_,v,g⟩ := interval_logic h.countable
  have eq := k.support_eq (coframe_pullback b)
  have n : support (pullback b) ≠ ⊥ :=
    fun e => h.proper.not_ge (sdiff_eq_bot_iff.mp (eq.symm.trans e))
  have r : ￢￢(support (pullback b)) = support (pullback b) := by
    rw [eq,sdiff_regular_iff]
    exact h.regular
  obtain ⟨e,p⟩ := as_coin b o (g random_clopen_cover) (v random_basis) n r
  refine ⟨e.toSigmaFrameHom.comp b,?_,?_,?_⟩
  · intro x y
    rw [action,action,e.sublocales.le_iff_le,k]
  · intro z
    obtain ⟨x,rfl⟩ := e.sublocales.surjective z
    obtain ⟨y,rfl⟩ := o x
    exact ⟨y,action b e y⟩
  intro Z
  rw [action,p,eq]

theorem priced :
    ∃ (b : X →σ X) (e : Set.Icc A B ≃o L),
      (∀ Z, e Z = pullback b Z.val) ∧
      ∀ Z, (μ).outerSub (e Z) =
        ((μ).outerSub Z.val - (μ).outerSub A) / ((μ).outerSub B - (μ).outerSub A) := by
  obtain ⟨b,k,o,p⟩ := h.realize
  refine ⟨b,k.iso h.proper.le o,fun _ => rfl,fun Z => ?_⟩
  have v := difference_cost h.proper.le h.proper.le le_rfl
  rw [inf_eq_left.mpr sdiff_le] at v
  rw [k.iso_apply,p,difference_cost h.proper.le Z.property.1 Z.property.2,v]

end CopyInterval

theorem copy_iff (A B : L) : Nonempty (Set.Icc A B ≃o L) ↔ CopyInterval A B := by
  refine ⟨fun ⟨e⟩ => copy_necessary e,fun h => ?_⟩
  obtain ⟨_,e,_⟩ := h.priced
  exact ⟨e⟩


theorem copy_iff_relative (A B : L) :
    Nonempty (Set.Icc A B ≃o L) ↔
      A < B ∧ (∃ G, IsGDelta G ∧ A = B ⊓ G) ∧ B ≤ A ⊔ ￢￢B := by
  rw [copy_iff,← relative_iff_gdelta random_fitted]
  exact ⟨fun h => ⟨h.proper,h.countable,h.regular⟩,fun h => ⟨h.1,h.2.1,h.2.2⟩⟩

theorem copy_of_faithful {Y : Type*} [SigmaFrame Y] (e : Set.Icc A B ≃o SigmaSublocale Y)
    {ν : FiniteLaw Y} (k : Random.IsFaithful ν.val) (p : A < B) :
    Nonempty (Set.Icc A B ≃o L) :=
  (copy_iff _ _).mpr ⟨p,(IntervalWitness.of_iso e).tests (basis_regions X),
    (faithful_presentation_iff_regular e universal faithful).mp ⟨ν,k⟩⟩

def add_top (A : L) : Set.Ici A ≃o Set.Icc A ⊤ where
  toFun z := ⟨z.val,z.property,le_top⟩
  invFun z := ⟨z.val,z.property.1⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_rel_iff' := Iff.rfl

theorem upper_interval_iff (A : L) :
    Nonempty (Set.Ici A ≃o L) ↔ A ≠ ⊤ ∧ IsGDelta A := by
  have e : Nonempty (Set.Ici A ≃o L) ↔ Nonempty (Set.Icc A ⊤ ≃o L) :=
    ⟨fun ⟨f⟩ => ⟨(add_top A).symm.trans f⟩,fun ⟨f⟩ => ⟨(add_top A).trans f⟩⟩
  rw [e,copy_iff_relative,lt_top_iff_ne_top,hnot_top,hnot_bot,sup_top_eq]
  simp only [top_inf_eq,le_refl,and_true,exists_eq_right']

end CantorSpace.NullPieces
end
