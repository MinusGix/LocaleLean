/-
Copyright (c) 2026 LocaleLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LocaleLean contributors
-/
import LocaleLean.Integration.EquallyPricedSides
import LocaleLean.Integration.OverlapLevels
import LocaleLean.Integration.PartitionProduct
import LocaleLean.Integration.UnboundedSections

/-! # Self-similarity of the coin and of repeated boundaries

The first-head observations exhibit the sublocale order as a countable
power of itself. Repeat an event boundary on each factor. The lower
interval of that boundary is isomorphic to its square.
-/

namespace Order
variable {K : Type*} [PartialOrder K]

def twoSequences : (ℕ → K) ≃o (ℕ → K) × (ℕ → K) :=
  let b := Equiv.natSumNatEquivNat
  { toFun := fun x => (fun i => x (b (.inl i)),fun i => x (b (.inr i)))
    invFun := fun y i => Sum.elim y.1 y.2 (b.symm i)
    left_inv := fun x => funext fun i => by
      obtain ⟨a,rfl⟩ := b.surjective i
      cases a <;> simp only [Equiv.symm_apply_apply,Sum.elim_inl,Sum.elim_inr]
    right_inv := fun y => by
      apply Prod.ext <;> funext i <;>
        simp only [Equiv.symm_apply_apply,Sum.elim_inl,Sum.elim_inr]
    map_rel_iff' := by
      intro x y
      refine ⟨fun h i => ?_,fun h => ⟨fun _ => h _,fun _ => h _⟩⟩
      obtain ⟨a,rfl⟩ := b.surjective i
      cases a with
      | inl j => exact h.1 j
      | inr j => exact h.2 j }

def constant_interval (x : K) : Set.Iic (fun _ : ℕ => x) ≃o (ℕ → Set.Iic x) where
  toFun z i := ⟨_,z.property i⟩
  invFun z := ⟨fun i => (z i).val,fun i => (z i).property⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_rel_iff' := Iff.rfl

def constant_squared (x : K) :
    Set.Iic (fun _ : ℕ => x) ≃o Set.Iic (fun _ : ℕ => x) × Set.Iic (fun _ : ℕ => x) :=
  (constant_interval x).trans (twoSequences.trans
    ((constant_interval x).symm.prodCongr (constant_interval x).symm))

end Order

open scoped ENNReal
open Order SigmaValuation SigmaSublocale LocaleLean.Integration
noncomputable section
namespace CantorSpace.NullPieces
open NoAlarm
local notation "X" => RandomOpens
local notation "L" => SigmaSublocale RandomOpens
local notation "μ" => randomValuation
local notation "p" => randomValuation.outerSub
namespace Separation
variable {R S T U V : SigmaSublocale RandomOpens}
open RareBlocks

def region (n : ℕ) : L := openSub (cell n)

theorem regions : RegionPartition region where
  complemented _ := ⟨_,openSub_isCompl_closedSub _⟩
  disjoint := by
    intro i j h
    rw [disjoint_iff,region,region,← openSub_inf,cell,cell,← randomMap.map_inf,
      (firstHeads_disjoint h).eq_bot,randomMap.map_bot,openSub_bot]
  join Z := by
    have e := inf_openSub_σSup Z cell
    rw [cells_cover,openSub_top,inf_top_eq,SigmaSublocale.iSup_eq_sSup] at e
    exact e

theorem inhabited (n : ℕ) : region n ≠ ⊥ := by
  intro h
  have j := congrArg (μ).outerSub h
  rw [region,outerSub_openSub,cell,randomValuation_map,firstHeads_probability,outerSub_bot] at j
  exact pow_ne_zero _ (ENNReal.inv_ne_zero.mpr (by norm_num)) j

theorem power : Nonempty (L ≃o (ℕ → L)) := by
  have a (n) : ￢￢(region n) = region n := by
    obtain ⟨_,c⟩ := regions.complemented n
    rw [c.hnot_eq,c.symm.hnot_eq]
  choose e _ using fun n => copies (a n) (inhabited n)
  let i (n) := (comapOrderIso (region n)).trans (e n)
  exact ⟨regions.product.trans
    { toFun := fun x n => i n (x n)
      invFun := fun y n => (i n).symm (y n)
      left_inv := fun x => funext fun n => (i n).symm_apply_apply _
      right_inv := fun y => funext fun n => (i n).apply_symm_apply _
      map_rel_iff' := fun {x y} => ⟨fun t n => (i n).le_iff_le.mp (t n),
        fun t n => (i n).le_iff_le.mpr (t n)⟩ }⟩

theorem repeat_boundary (r : ￢￢R = R) (n : R ⊓ ￢R ≠ ⊥) :
    ∃ S : L, ￢￢S = S ∧ S ⊓ ￢S ≠ ⊥ ∧
      Nonempty (Set.Iic (S ⊓ ￢S) ≃o Set.Iic (S ⊓ ￢S) × Set.Iic (S ⊓ ￢S)) := by
  obtain ⟨e⟩ := power
  let Z := fun _ : ℕ => R
  have k : ￢￢Z = Z := funext fun _ => r
  have v : (Z ⊓ ￢Z) ≠ ⊥ := fun h => n (congrFun h 0)
  refine ⟨e.symm Z,by rw [← hnot_iso,← hnot_iso,k],?_,?_⟩
  · rw [← hnot_iso,← e.symm.map_inf,← e.symm.map_bot]
    exact fun h => v (e.symm.injective h)
  rw [← hnot_iso,← e.symm.map_inf]
  let d := e.symm.Iic (Z ⊓ ￢Z)
  exact ⟨d.symm.trans ((constant_squared (R ⊓ ￢R)).trans (d.prodCongr d))⟩

end Separation
end CantorSpace.NullPieces
end
