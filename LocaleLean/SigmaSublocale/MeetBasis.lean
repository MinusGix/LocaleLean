/-
Copyright (c) 2026 LocaleLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LocaleLean contributors
-/
import LocaleLean.Congruence.Frame
import LocaleLean.SigmaSublocale.Lindelof
import LocaleLean.SigmaSublocale.SigmaFilters

/-! # A basis for nonempty meets on any lower set with enough envelopes -/

namespace SigmaSublocale
variable {X : Type*} [SigmaFrame X]

/-- The dual cover property restricts to any lower set containing Z. -/
theorem dual_lindelof_meetWitness {P : Set (SigmaSublocale X)} (lower : IsLowerSet P)
    (Z : P) (g : Frame.IsLindelofElem (OrderDual.toDual Z.val)) :
    Order.HasCountableMeetWitness Z := by
  rintro S ⟨x, hx⟩ h
  let A := Subtype.val '' S
  have mem : sInf A ∈ P := lower (sInf_le (Set.mem_image_of_mem _ hx)) x.property
  have le : sInf A ≤ Z.val :=
    h ⟨_, mem⟩ (fun _ hy => sInf_le (Set.mem_image_of_mem _ hy))
  obtain ⟨T, sub, ct, cov⟩ := g (show Set (SigmaSublocale X)ᵒᵈ from A) le
  let B : Set (SigmaSublocale X) := T
  let R := (Subtype.val : P → SigmaSublocale X) ⁻¹' B
  have incl : R ⊆ S := by
    intro y hy
    obtain ⟨z, hz, e⟩ := (show B ⊆ A from sub) hy
    exact Subtype.ext e ▸ hz
  have count : R.Countable := (show B.Countable from ct).preimage Subtype.val_injective
  refine ⟨insert x R, Set.insert_subset hx incl, Set.insert_nonempty _ _, count.insert x, ?_⟩
  intro y hy
  change y.val ≤ Z.val
  refine le_trans (show y.val ≤ sInf B from ?_) (show sInf B ≤ Z.val from cov)
  apply le_sInf
  intro a ha
  obtain ⟨z, _, rfl⟩ := (show B ⊆ A from sub) ha
  exact hy (Set.mem_insert_of_mem x (show z ∈ R from ha))

variable {P : Set (SigmaSublocale X)} (lower : IsLowerSet P)

/-- The relative GLB agrees with the ambient meet for nonempty families. -/
private theorem lower_inf (lower : IsLowerSet P) (T : Set P) (ne : T.Nonempty) :
    ∃ p : P, IsGLB T p ∧ p.val = sInf (Subtype.val '' T) := by
  obtain ⟨x,hx⟩ := ne
  have mem := lower (sInf_le (Set.mem_image_of_mem Subtype.val hx)) x.property
  refine ⟨⟨_,mem⟩, ⟨fun _ ht => sInf_le (Set.mem_image_of_mem _ ht), fun y hy => ?_⟩, rfl⟩
  change y.val ≤ sInf (Subtype.val '' T)
  apply le_sInf
  rintro _ ⟨z,hz,rfl⟩
  exact hy hz

include lower in
/-- Each member has an upper envelope Lindelöf in the congruence frame.
Cutting an envelope by a principal constraint preserves this property. -/
theorem dual_lindelof_basis (env : ∀ p : P, ∃ q : P, p ≤ q ∧
    Frame.IsLindelofElem (OrderDual.toDual q.val)) :
    Order.MeetBasis {q : P | Frame.IsLindelofElem (OrderDual.toDual q.val)} where
  complete T ne := by
    obtain ⟨p, g, _⟩ := lower_inf lower T ne
    exact ⟨p,g⟩
  above p := (env p).imp fun _ h => h.symm
  determine p r sub := by
    obtain ⟨q, pq, small⟩ := env p
    intro a b hab
    have le : p.val ≤ principalCongr a b := le_principalCongr_iff.mpr hab
    let z : P := ⟨q.val ⊓ principalCongr a b, lower inf_le_left q.property⟩
    have h : Frame.IsLindelofElem (OrderDual.toDual z.val) :=
      small.sup (Frame.IsLindelofElem.of_isCompl_of_isLindelof
        (principalCongr_isCompl_general a b).dual isLindelof_sigmaSublocale_dual)
    exact le_principalCongr_iff.mp
      ((show r.val ≤ q.val ⊓ principalCongr a b from sub z h (le_inf pq le)).trans inf_le_right)
  witness := dual_lindelof_meetWitness lower
  closed T sub ne ct p glb := by
    obtain ⟨q,g,eq⟩ := lower_inf lower T ne
    obtain ⟨f,rfl⟩ := ct.exists_eq_range ne
    change Frame.IsLindelofElem (OrderDual.toDual p.val)
    rw [glb.unique g, eq, ← Set.range_comp]
    exact Frame.IsLindelofElem.σSup (fun n => OrderDual.toDual (f n).val)
      (fun n => sub (Set.mem_range_self n))

end SigmaSublocale
