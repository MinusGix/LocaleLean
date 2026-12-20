/-
Copyright (c) 2026 LocaleLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LocaleLean contributors
-/
import LocaleLean.Integration.SmallCuts
import LocaleLean.Integration.UpperRecognition

/-! # The local complemented order of an arbitrary interval

Countably witnessed complementary cuts still separate on every
interval, regardless of the endpoints. Thus their order is enough
to recover all intervals of a countably based region lattice.
-/

open Order LocaleLean.Integration
noncomputable section
namespace Order
variable {L M : Type*} [Coframe L] [Coframe M] {A B : L} {F : L → M}

theorem local_of_dual (b : ComplementedBasis L) (j : Frame.IsLindelof Lᵒᵈ) :
    LocalSeparation L := by
  intro y z k
  apply b
  rintro a ⟨d,c⟩ l
  exact k ⟨d,a,c.symm⟩ (HasCountableMeetWitness.of_dual
    (Frame.IsLindelofElem.of_isCompl_of_isLindelof c.dual j)) (Set.subset_univ _) l

namespace IntervalWitness
variable (l : A ≤ B) (e : Set.Icc A B ≃o M)

theorem witness_restrict {x : L} (m : A ≤ x) (h : HasCountableMeetWitness x) :
    HasCountableMeetWitness (quotient l e x) := by
  apply HasCountableMeetWitness.map e
  rintro S ⟨z,k⟩ d
  have u : (Subtype.val '' S).Nonempty := ⟨_,z,k,rfl⟩
  obtain ⟨T,s,n,c,r⟩ := h _ u (by
    intro y w
    let v : Set.Icc A B := ⟨A ⊔ y,le_sup_left,sup_le l
      ((w (Set.mem_image_of_mem _ k)).trans z.property.2)⟩
    have a := d v (fun t b => sup_le t.property.1 (w (Set.mem_image_of_mem _ b)))
    exact le_sup_right.trans ((show A ⊔ y ≤ A ⊔ x ⊓ B from a).trans
      (sup_le m inf_le_left)))
  choose f i t using fun j : T => s j.property
  have := c.to_subtype
  refine ⟨Set.range f,Set.range_subset_iff.mpr i,?_,Set.countable_range _,?_⟩
  · obtain ⟨a,v⟩ := n
    exact ⟨_,Set.mem_range_self (f := f) ⟨a,v⟩⟩
  intro y a
  have j : y.val ≤ x := r y.val fun v p =>
    (show y.val ≤ (f ⟨v,p⟩).val from a (Set.mem_range_self _)).trans (t _).le
  exact le_sup_of_le_right (le_inf j y.property.2)

include l e in
theorem local_separation (p : LocalSeparation L) : LocalSeparation M := by
  intro y z d
  obtain ⟨u,rfl⟩ := e.surjective y
  obtain ⟨v,rfl⟩ := e.surjective z
  apply e.monotone
  change u.val ≤ v.val
  apply p
  intro c h _ a
  let m := (coframe l e).clopens c
  have s : v ≤ intervalProjection l c.compl :=
    le_sup_of_le_right (le_inf a v.property.2)
  have t := d m (witness_restrict l e (v.property.1.trans a) h) (Set.subset_univ _)
    (e.monotone s)
  have w : u ≤ intervalProjection l c.compl := e.le_iff_le.mp t
  exact (show u.val ≤ A ⊔ c.compl ⊓ B from w).trans
    (sup_le (v.property.1.trans a) inf_le_left)

def cut_recovery (p : LocalSeparation L) (v : CountableHitTests L) :
    M ≃o (PartitionIdeal (localCuts (local_separation l e p)).Cuts)ᵒᵈ :=
  (localCuts (local_separation l e p)).recover
    ((comparison l e).hits (coframe l e) (onto l e) p.basis v).sound

end IntervalWitness
end Order
end

open Order LocaleLean.Integration
noncomputable section
namespace Order.IntervalWitness
variable {L M K : Type*} [Coframe L] [CompleteLattice M] [Coframe K]
  {T B : K} (l : T ≤ B) (e : Set.Icc T B ≃o M)
  (b : ComplementedBasis L) (j : Frame.IsLindelof Lᵒᵈ) (v : CountableHitTests L)
  (d : ComplementedBasis K) (k : Frame.IsLindelof Kᵒᵈ) (w : CountableHitTests K)

include l e b j v d k w in
theorem recognize :
    (∃ A : L, IsRare A ∧ NoBoundary A ∧ Nonempty (Set.Icc A ⊤ ≃o M)) ↔
      Nonempty (ComplementedOrder L ≃o ComplementedOrder M) := by
  let := (coframe l e).quotientCoframe (onto l e)
  have h := (comparison l e).hits (coframe l e) (onto l e) d w
  rw [Markings.recognize b j v,and_iff_right h,
    and_iff_right (local_separation l e (local_of_dual d k))]
  let p := ComplementedOrder.clopen L
  let q := ComplementedOrder.clopen M
  exact ⟨fun ⟨f⟩ => ⟨(p.symm.trans f).trans q⟩,fun ⟨f⟩ => ⟨(p.trans f).trans q.symm⟩⟩

end Order.IntervalWitness
end
