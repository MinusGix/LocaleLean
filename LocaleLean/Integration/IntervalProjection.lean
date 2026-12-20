/-
Copyright (c) 2026 LocaleLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LocaleLean contributors
-/
import LocaleLean.Integration.FirstFailure
import LocaleLean.SigmaSublocale.CoframeMaps

/-! # The coframe map presenting an interval

All comparisons reduce to intersecting the left side with the
upper endpoint and joining the right side with the lower one.
This formula characterizes quotient maps onto an interval.
-/

open Order
noncomputable section
namespace Order
variable {L M : Type*} [Coframe L] [CompleteLattice M] {A B : L}

def intervalProjection (l : A ≤ B) (x : L) : Set.Icc A B :=
  ⟨A ⊔ x ⊓ B,le_sup_left,sup_le l inf_le_right⟩

theorem intervalProjection_fixed (l : A ≤ B) (z : Set.Icc A B) :
    intervalProjection l z.val = z :=
  Subtype.ext (by change A ⊔ z.val ⊓ B = z.val
                  rw [inf_eq_left.mpr z.property.2,sup_eq_right.mpr z.property.1])

theorem intervalProjection_le (l : A ≤ B) (x y : L) :
    intervalProjection l x ≤ intervalProjection l y ↔ x ⊓ B ≤ A ⊔ y := by
  change A ⊔ x ⊓ B ≤ A ⊔ y ⊓ B ↔ _
  rw [sup_le_iff, and_iff_right le_sup_left,sup_inf_left,le_inf_iff,
    and_iff_left (inf_le_right.trans le_sup_right)]

/-- The comparison test avoids assuming a complete lattice instance
on the subtype of the interval. -/
def IntervalComparison (A B : L) (F : L → M) :=
  ∀ x y, F x ≤ F y ↔ x ⊓ B ≤ A ⊔ y

namespace IntervalComparison
variable {F : L → M} (h : IntervalComparison A B F)
include h

theorem mono : Monotone F :=
  fun _ _ l => (h _ _).mpr (inf_le_left.trans (l.trans le_sup_right))

theorem fixed (l : A ≤ B) (x : L) : F (intervalProjection l x).val = F x := by
  have k : intervalProjection l (intervalProjection l x).val = intervalProjection l x :=
    intervalProjection_fixed l _
  exact le_antisymm ((h _ _).mpr ((intervalProjection_le l _ _).mp k.le))
    ((h _ _).mpr ((intervalProjection_le l _ _).mp k.ge))

def embedding (l : A ≤ B) : Set.Icc A B ↪o M :=
  OrderEmbedding.ofMapLEIff (fun z => F z.val) fun x y =>
    (h _ _).trans (((intervalProjection_le l _ _).symm).trans
      (by rw [intervalProjection_fixed,intervalProjection_fixed]))

def iso (l : A ≤ B) (o : Function.Surjective F) : Set.Icc A B ≃o M := by
  apply OrderIso.ofSurjective (h.embedding l)
  intro y
  obtain ⟨x,rfl⟩ := o y
  exact ⟨intervalProjection l x,h.fixed l _⟩

theorem iso_apply (l : A ≤ B) (o : Function.Surjective F) (z : Set.Icc A B) :
    h.iso l o z = F z.val := rfl

theorem coframe (o : Function.Surjective F) : IsCoframeMap F where
  map_bot := by
    obtain ⟨x,e⟩ := o ⊥
    exact bot_unique ((h.mono bot_le).trans e.le)
  map_sup x y := by
    obtain ⟨z,e⟩ := o (F x ⊔ F y)
    refine le_antisymm ?_ (sup_le (h.mono le_sup_left) (h.mono le_sup_right))
    rw [← e,h,inf_sup_right,sup_le_iff,← h,← h,e]
    exact ⟨le_sup_left,le_sup_right⟩
  map_sInf S := by
    refine le_antisymm (le_sInf ?_) ?_
    · rintro _ ⟨z,k,rfl⟩
      exact h.mono (sInf_le k)
    obtain ⟨z,e⟩ := o (sInf (F '' S))
    rw [← e,h,sup_sInf_eq]
    exact le_iInf fun x => le_iInf fun k => (h _ _).mp
      (e.le.trans (sInf_le (Set.mem_image_of_mem _ k)))

end IntervalComparison

namespace IntervalWitness
theorem of_iso {X : Type*} [SigmaFrame X]
    (e : Set.Icc A B ≃o SigmaSublocale X) : IntervalWitness A B := by
  have l : A ≤ B := (e.symm ⊥).property.1.trans (e.symm ⊥).property.2
  have eq : (e.symm ⊥).val = A := le_antisymm
    (show e.symm ⊥ ≤ (⟨A,le_rfl,l⟩ : Set.Icc A B) from e.symm_apply_le.mpr bot_le)
    (e.symm ⊥).property.1
  exact ⟨_,eq,(HasCountableMeetWitness.of_dual
    SigmaSublocale.isLindelof_sigmaSublocale_dual).map e.symm⟩

def quotient (l : A ≤ B) (e : Set.Icc A B ≃o M) := e ∘ intervalProjection l

theorem onto (l : A ≤ B) (e : Set.Icc A B ≃o M) : Function.Surjective (quotient l e) :=
  fun y => ⟨(e.symm y).val,by
    rw [quotient,Function.comp_apply,intervalProjection_fixed,e.apply_symm_apply]⟩

theorem comparison (l : A ≤ B) (e : Set.Icc A B ≃o M) :
    IntervalComparison A B (quotient l e) :=
  fun x y => e.le_iff_le.trans (intervalProjection_le l x y)

theorem coframe (l : A ≤ B) (e : Set.Icc A B ≃o M) :
    IsCoframeMap (quotient l e) := (comparison l e).coframe (onto l e)
end IntervalWitness

end Order
end
