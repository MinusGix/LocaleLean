/-
Copyright (c) 2026 LocaleLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LocaleLean contributors
-/
import LocaleLean.Integration.IntervalProjection
import LocaleLean.Integration.FaithfulRegions
import LocaleLean.Integration.RegularKernel

/-! # Regularity of the co-Heyting difference

The least D with B ≤ A ∨ D is regular precisely when the regular
part of B suffices in this inequality. A nonregular part always
exhibits a nonempty complemented relative summand rare in the
ambient lattice. This obstructs faithful targets.
-/

open Order
noncomputable section
namespace Order
variable {L : Type*} [Coframe L] {A B D : L}

theorem sdiff_regular_iff : ￢￢(B \ A) = B \ A ↔ B ≤ A ⊔ ￢￢B := by
  constructor
  · intro e
    apply sdiff_le_iff.mp
    exact e.ge.trans (hnot_le_hnot (hnot_le_hnot sdiff_le))
  intro h
  have c : ￢(B \ A) ≤ ￢B ⊔ A := by
    apply hnot_le_iff_codisjoint_right.mpr
    rw [codisjoint_iff]
    apply top_unique
    refine (hnot_sup_self B).ge.trans (sup_le (le_sup_of_le_right le_sup_left) ?_)
    refine (sdiff_le_iff.mp (le_refl (B \ A))).trans (sup_le ?_ le_sup_left)
    exact le_sup_of_le_right le_sup_right
  have v : ￢￢B ≤ A ⊔ ￢￢(B \ A) := by
    apply hnot_le_iff_codisjoint_right.mpr
    rw [codisjoint_iff,← sup_assoc]
    exact top_unique ((sup_hnot_self (￢(B \ A))).ge.trans (sup_le_sup c le_rfl))
  exact le_antisymm hnot_hnot_le (sdiff_le_iff.mpr
    (h.trans (sup_le le_sup_left v)))

theorem noRareFactor_regular (e : ￢￢D = D) : NoRareFactor D := by
  rintro b ⟨d,k⟩ r
  have f : b.val ⊔ d.val = D := congrArg Subtype.val k.sup_eq_top
  have t : ￢￢D ≤ d.val := by
    apply hnot_le_iff_codisjoint_right.mpr
    rw [codisjoint_iff,sup_comm]
    exact top_unique (r _ (by rw [← sup_assoc,f,sup_hnot_self]))
  have z : d = ⊤ := Subtype.ext (le_antisymm d.property (e.ge.trans t))
  exact k.left_unique (z.symm ▸ isCompl_bot_top)

variable (b : ComplementedBasis L)
include b

theorem cut_rare {U V : L} (l : ￢￢D ≤ U) (k : IsCompl U V) : IsRare (D ⊓ V) := by
  apply rare_iff_double.mpr
  apply bot_unique
  have t : ￢￢(D ⊓ V) ≤ ￢￢⊥ := by
    apply b.regular_le.mpr
    intro C m w
    have a := ((double_le_iff w).mpr (m.trans inf_le_left)).trans l
    exact (le_inf a (m.trans inf_le_right)).trans k.inf_eq_bot.le
  rwa [hnot_bot,hnot_top] at t

theorem noRareFactor_iff_double : NoRareFactor D ↔ ￢￢D = D := by
  refine ⟨fun h => le_antisymm hnot_hnot_le ?_,noRareFactor_regular⟩
  apply b
  rintro U ⟨V,k⟩ l
  let p : Set.Iic D := ⟨D ⊓ V,show D ⊓ V ≤ D from inf_le_left⟩
  let q : Set.Iic D := ⟨D ⊓ U,show D ⊓ U ≤ D from inf_le_left⟩
  have m : IsCompl p q := by
    apply IsCompl.of_eq <;> apply Subtype.ext
    · exact (k.symm.disjoint.mono inf_le_right inf_le_right).eq_bot
    change D ⊓ V ⊔ D ⊓ U = D
    rw [← inf_sup_left,k.symm.sup_eq_top,inf_top_eq]
  exact k.le_left_iff.mpr (disjoint_iff.mpr (congrArg Subtype.val
    (h p ⟨q,m⟩ (cut_rare b l k))))

theorem IntervalComparison.support {M : Type*} [Coframe M] {F : L → M}
    (h : IntervalComparison A B F) (m : IsCoframeMap F)
    (r : ∀ Z, IsRare Z → IsComplemented (F Z) → F Z = ⊥) :
    B ≤ A ⊔ ￢￢B := by
  apply b
  rintro U ⟨V,k⟩ l
  have top : F B = ⊤ := top_unique (m.map_top.ge.trans
    ((h _ _).mpr (inf_le_right.trans le_sup_right)))
  have a : F (B ⊓ V) = F V := by rw [m.map_inf,top,top_inf_eq]
  have z : F (B ⊓ V) = ⊥ := r _ (cut_rare b (le_sup_right.trans l) k)
    (by rw [a]; exact ⟨_,m.isCompl k.symm⟩)
  have d : B ⊓ V ≤ A := by
    have t := (h V ⊥).mp (a.ge.trans (z.le.trans m.map_bot.ge))
    rwa [sup_bot_eq,inf_comm] at t
  exact k.le_left_iff.mpr (disjoint_iff.mpr
    (bot_unique ((le_inf (d.trans (le_sup_left.trans l)) inf_le_right).trans k.inf_eq_bot.le)))

end Order
end
