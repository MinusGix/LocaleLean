/-
Copyright (c) 2026 LocaleLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LocaleLean contributors
-/
import LocaleLean.Integration.IntervalFamilies

/-! # Countable meet tests on a relative lower set

The family can lack a largest element. The upper cap B need not have a
countable description. Countable tests only have to describe the pieces
inside B, and the family must have enough such upper envelopes.
-/

open Order
noncomputable section
namespace Order
variable {L : Type*} [Coframe L] {S T : Set L} {A B : L}

theorem RelativeTests.cut (t : RelativeTests A B) {c : L} (k : IsComplemented c) :
    RelativeTests (A ⊓ c) B := by
  obtain ⟨d,h,rfl⟩ := t
  refine ⟨fun i => d i ⊓ c,fun i => (h i).inf k,?_⟩
  rw [iInf_inf_eq,iInf_const,inf_assoc]

theorem RelativeTests.meet {f : ℕ → L} (h : ∀ i, RelativeTests (f i) B) :
    RelativeTests (⨅ i, f i) B := by
  choose c k e using h
  let d (n : ℕ) := c n.unpair.1 n.unpair.2
  refine ⟨d,fun _ => k _ _,le_antisymm (le_inf ((iInf_le f 0).trans ((e 0).le.trans inf_le_left))
    (le_iInf fun i => ?_)) (le_iInf fun i => ?_)⟩
  · exact (iInf_le f i.unpair.1).trans ((e _).le.trans
      (inf_le_right.trans (iInf_le _ i.unpair.2)))
  rw [e]
  apply inf_le_inf le_rfl
  apply le_iInf
  intro j
  simpa only [d,Nat.unpair_pair] using iInf_le d (Nat.pair i j)

namespace IntervalFamily
variable (s : IntervalFamily S A B)
include s

theorem infimum (U : Set S) (n : U.Nonempty) :
    ∃ x : S, IsGLB U x ∧ x.val = sInf (Subtype.val '' U) := by
  obtain ⟨z,m⟩ := n
  have a : A ≤ sInf (Subtype.val '' U) := by
    apply le_sInf
    rintro _ ⟨y,_,rfl⟩
    exact (s.inside y.property).1
  have b := s.lower a (sInf_le (Set.mem_image_of_mem _ m)) z.property
  refine ⟨⟨_,b⟩,⟨fun _ h => sInf_le (Set.mem_image_of_mem _ h),fun y h => ?_⟩,rfl⟩
  change y.val ≤ sInf (Subtype.val '' U)
  apply le_sInf
  rintro _ ⟨w,i,rfl⟩
  exact h i

theorem witness (lin : Frame.IsLindelof Lᵒᵈ) {x : S} (t : RelativeTests x.val B) :
    HasCountableMeetWitness x := by
  obtain ⟨c,k,e⟩ := t
  have d := Frame.IsLindelofElem.σSup (fun n => OrderDual.toDual (c n))
    (fun n => by
      obtain ⟨_,h⟩ := k n
      exact Frame.IsLindelofElem.of_isCompl_of_isLindelof h.dual lin)
  intro U n h
  obtain ⟨y,l,g⟩ := s.infimum U n
  have b : sInf (Subtype.val '' U) ≤ ⨅ i, c i :=
    g.ge.trans ((show y.val ≤ x.val from h y l.1).trans (e.le.trans inf_le_right))
  obtain ⟨D,sub,ct,bound⟩ := d (show Set Lᵒᵈ from Subtype.val '' U) b
  let E : Set L := D
  let V := (Subtype.val : S → L) ⁻¹' E
  have inc : V ⊆ U := by
    intro z m
    obtain ⟨w,u,f⟩ := (show E ⊆ Subtype.val '' U from sub) m
    exact Subtype.ext f ▸ u
  have count : V.Countable := (show E.Countable from ct).preimage Subtype.val_injective
  obtain ⟨z,m⟩ := n
  refine ⟨insert z V,Set.insert_subset m inc,Set.insert_nonempty _ _,count.insert z,?_⟩
  intro w low
  change w.val ≤ x.val
  rw [e]
  refine le_inf (s.inside w.property).2 (le_trans ?_ (show sInf E ≤ ⨅ i, c i from bound))
  apply le_sInf
  intro a u
  obtain ⟨p,_,rfl⟩ := (show E ⊆ Subtype.val '' U from sub) u
  exact low (Set.mem_insert_of_mem z (show p ∈ V from u))

theorem basis (sep : ComplementedBasis L) (lin : Frame.IsLindelof Lᵒᵈ)
    (env : ∀ x : S, ∃ z : S, x ≤ z ∧ RelativeTests z.val B) :
    MeetBasis {z : S | RelativeTests z.val B} where
  complete U n := by
    obtain ⟨x,l,_⟩ := s.infimum U n
    exact ⟨x,l⟩
  above x := (env x).imp fun _ h => h.symm
  determine x y sub := by
    obtain ⟨z,p,t⟩ := env x
    apply sep y.val x.val
    intro c k h
    have a : A ≤ z.val ⊓ c := le_inf (s.inside z.property).1 ((s.inside x.property).1.trans h)
    let w : S := ⟨_,s.lower a inf_le_left z.property⟩
    exact (show y.val ≤ z.val ⊓ c from sub w (t.cut k) (le_inf p h)).trans inf_le_right
  witness _ := s.witness lin
  closed U sub n ct x l := by
    obtain ⟨y,i,e⟩ := s.infimum U n
    obtain ⟨f,rfl⟩ := ct.exists_eq_range n
    change RelativeTests x.val B
    rw [l.unique i,e,← Set.range_comp,← iInf]
    exact RelativeTests.meet fun j => sub (Set.mem_range_self j)

end IntervalFamily
end Order
end
