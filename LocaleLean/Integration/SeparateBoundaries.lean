/-
Copyright (c) 2026 LocaleLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LocaleLean contributors
-/
import LocaleLean.Integration.SeparationMap
import LocaleLean.Integration.CarrierThinning
import LocaleLean.Integration.AvoidMeets

/-! # A boundary after its two sides are separated

In either side, the old overlap contains no nonempty countable
intersection of regular regions. The same holds for the whole
image of the overlap under the separation map.
-/

open Order
noncomputable section
namespace Order.Separate
variable {L M : Type*} [Coframe L] [Coframe M] {R S : L} {U V : M}
  (e : Set.Iic R ≃o Set.Iic U) (f : Set.Iic S ≃o Set.Iic V)

theorem regular_part {x : L} (k : ￢￢x = x) (c : IsCompl U V) (r : ￢￢R = R)
    (l : x ≤ R) : ￢￢(part e x) = part e x := by
  rw [part_of_le e l]
  exact regular_map_iic e r (by rw [c.hnot_eq,c.symm.hnot_eq]) ⟨x,l⟩ k

theorem undo_meet {ι : Type*} [Nonempty ι] (c : IsCompl U V) (r : ￢￢R = R)
    (y : ι → M) (k : ∀ i, ￢￢(y i) = y i) :
    ∃ x : ι → L, (∀ i, ￢￢(x i) = x i) ∧ (∀ i, x i ≤ R) ∧
      part e.symm (⨅ i, y i) = ⨅ i, x i := by
  let z (i) : Set.Iic U := ⟨y i ⊓ U,inf_le_right⟩
  have h : ￢￢U = U := by rw [c.hnot_eq,c.symm.hnot_eq]
  have t (i) : ￢￢(z i).val = (z i).val := regular_cut (k i) ⟨V,c⟩
  have a : (⟨(⨅ i, y i) ⊓ U,inf_le_right⟩ : Set.Iic U) = ⨅ i, z i := by
    apply Subtype.ext
    rw [iic_inf]
    exact iInf_inf
  exact ⟨fun i => (e.symm (z i)).val,fun i => regular_map_iic e.symm h r (z i) (t i),
    fun i => (e.symm (z i)).property,
    by unfold part; rw [a,e.symm.map_iInf,iic_inf]⟩

end Order.Separate
end

open Order Order.Separate SigmaSublocale LocaleLean.Integration
namespace SigmaValuation.FiniteLaw
variable {X : Type*} [SigmaFrame X] {μ : FiniteLaw X}
  (g : ClopenGenerated X) (b : SigmaFrame.HasCountableBasis X)
  (p : Random.IsFaithful μ.val)
  {R S : SigmaSublocale X} {M : Type*} [Coframe M] {U V : M}
  (e : Set.Iic R ≃o Set.Iic U) (f : Set.Iic S ≃o Set.Iic V)
  (c : IsCompl U V)
local notation "L" => SigmaSublocale X

include g b p c

theorem separated_cut (r : ￢￢R = R) (s : S ≤ ￢R)
    {Y : M} (l : Y ≤ Separate.split e f (R ⊓ S)) (k : RegularMeet ℕ Y) :
    Y ⊓ U = ⊥ := by
  obtain ⟨y,t,rfl⟩ := k
  obtain ⟨x,w,h,m⟩ := undo_meet e c r y t
  have a := Separate.part_mono e.symm l
  rw [left e f c,m] at a
  have q := meet_not_in_supplement g b p r x w h
    (a.trans (inf_le_left.trans (inf_le_right.trans s)))
  rw [← redo e,m,q,Separate.part_zero]

theorem separated_boundary (r : ￢￢R = R) (s : S = ￢R) :
    Separate.split e f (R ⊓ S) ∈ withoutMeets ℕ M := by
  intro Y l k
  have a := separated_cut g b p e f c r s.le l k
  have j : Y ≤ Separate.split f e (S ⊓ R) := by rwa [Separate.split,sup_comm,inf_comm]
  have v := separated_cut g b p f e c.symm (by rw [s,hnot_hnot_hnot])
    (by rw [s,r]) j k
  rwa [inf_eq_left.mpr (c.le_left_iff.mpr (disjoint_iff.mpr v))] at a

end SigmaValuation.FiniteLaw
