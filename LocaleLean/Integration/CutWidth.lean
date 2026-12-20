/-
Copyright (c) 2026 LocaleLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LocaleLean contributors
-/
import LocaleLean.Integration.MeetBound
import LocaleLean.Integration.CutProduct
import LocaleLean.Integration.IntervalSlices

/-! # Exact size of a meet witness at the bottom of a product interval -/

open Cardinal
universe u
namespace Order
variable {L : Type u} [Coframe L] {A B : L} {κ : Cardinal.{u}} {ι : Type u}

/-- An intrinsic cardinal bound at the bottom of the interval. -/
def IntervalBound (κ : Cardinal.{u}) (A B : L) : Prop :=
  ∃ a : Set.Icc A B, a.val = A ∧ MeetBound κ a

theorem bound_countable : IntervalBound ℵ₀ A B ↔ IntervalWitness A B := by
  simp only [IntervalBound,IntervalWitness,MeetBound.countable]

namespace CutFamily
variable (f : CutFamily B ι)

theorem width (h : ∀ i, HasCountableMeetWitness (⊥ : Set.Iic (f.piece i))) (a : ℵ₀ ≤ κ) :
    IntervalBound κ f.rest B ↔ #ι ≤ κ := by
  let x : Set.Icc f.rest B := ⟨_,le_rfl,f.rest_le⟩
  have e : f.product x = ⊥ := by
    apply bot_unique
    intro i
    change f.rest ⊓ (f.test i).elt ≤ ⊥
    exact (f.test i).isCompl'.symm.disjoint (inf_le_left.trans (f.misses _)) inf_le_right
  have n (i : ι) : (⊤ : Set.Iic (f.piece i)) ≠ ⊥ := fun l => f.nonzero i (congrArg Subtype.val l)
  rw [← MeetBound.product_iff n h a,← e,MeetBound.map_iff]
  refine ⟨?_,fun l => ⟨x,rfl,l⟩⟩
  rintro ⟨z,k,m⟩
  exact (show z = x from Subtype.ext k) ▸ m

variable {X : Type u} [SigmaFrame X] {Y : SigmaSublocale X} (c : CutFamily Y ι)

theorem interval_bound (a : ℵ₀ ≤ κ) : IntervalBound κ c.rest Y ↔ #ι ≤ κ := by
  apply c.width _ a
  intro i
  let e := SigmaSublocale.comapOrderIso (c.piece i)
  rw [← e.map_bot]
  exact HasCountableMeetWitness.map e
    (HasCountableMeetWitness.of_dual SigmaSublocale.isLindelof_sigmaSublocale_dual)

theorem presentation_iff :
    (∃ (Z : Type u) (_ : SigmaFrame Z), Nonempty (Set.Icc c.rest Y ≃o SigmaSublocale Z)) ↔
      Countable ι := by
  rw [← SigmaSublocale.witness_iff_presentable,← bound_countable,
    c.interval_bound le_rfl,Cardinal.mk_le_aleph0_iff]

theorem tests_iff : RelativeTests c.rest Y ↔ Countable ι :=
  SigmaSublocale.tests_iff_presentable.trans c.presentation_iff

theorem rest_nonzero (n : ¬ Countable ι) : c.rest ≠ ⊥ := by
  intro z
  apply n
  apply c.tests_iff.mp
  exact ⟨fun _ => ⊥,fun _ => ⟨_,isCompl_bot_top⟩,by simp [z]⟩

end CutFamily
end Order
