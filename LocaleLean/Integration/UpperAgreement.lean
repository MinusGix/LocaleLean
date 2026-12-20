/-
Copyright (c) 2026 LocaleLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LocaleLean contributors
-/
import LocaleLean.Integration.UpperMapLifting
import LocaleLean.Integration.IntervalFilters

/-! # When a lift agrees with the given interval isomorphism

When the receiving base contains no nonempty countably testable
part, the commutative projection square forces pointwise agreement
on the interval. The proof uses countably testable supersets, even
for elements with no countable presentation.
-/

open Order LocaleLean.Integration
noncomputable section
namespace Order.IntervalWitness
variable {L M : Type*} [Coframe L] [Coframe M] {A : L} {B : M}
  (e : Set.Icc A ⊤ ≃o Set.Icc B ⊤)
  (r : IsRare B) (k : NoBoundary B) (b : ComplementedBasis L)
  (a : CountableMeetsAt (⊥ : L)) (s : PartitionSound M)

theorem tests_icc {T U : L} (z : Set.Icc T U) (v : ComplementedBasis L)
    (j : Frame.IsLindelof Lᵒᵈ) : RelativeTests z.val U ↔ HasCountableMeetWitness z := by
  have q : IntervalFamily (Set.Icc T U) T U :=
    ⟨Set.Subset.rfl,fun x y h => ⟨x,y.trans h.2⟩⟩
  apply (q.basis v j ?_).mem_iff
  intro x
  exact ⟨⟨U,x.property.1.trans x.property.2,le_rfl⟩,x.property.2,fun _ => ⊤,
    fun _ => ⟨⊥,isCompl_top_bot⟩,by simp⟩

variable (d : ComplementedBasis M) (u : Frame.IsLindelof Lᵒᵈ) (v : Frame.IsLindelof Mᵒᵈ)
  (w : ∀ Y ≤ B, RelativeTests Y ⊤ → Y = ⊥)

include b d u v in
theorem tests_map (x : Set.Icc A ⊤) (l : RelativeTests x.val ⊤) :
    RelativeTests (e x).val ⊤ :=
  (tests_icc _ d v).mpr (((tests_icc _ b u).mp l).map e)

variable {F : L → M}

theorem eq_join (h : Lifts e F) (x : Set.Icc A ⊤) : B ⊔ F x.val = (e x).val := by
  have l := h.2 x.val
  rw [intervalProjection_fixed] at l
  simpa only [intervalProjection,inf_top_eq] using congrArg Subtype.val l

include b d u v w in
theorem le_on_complement (h : Lifts e F) {C : L} (l : A ≤ C) (k : IsComplemented C) :
    B ≤ F C := by
  let x : Set.Icc A ⊤ := ⟨C,l,le_top⟩
  have t := tests_map e b d u v x ⟨fun _ => C,fun _ => k,by simp [x]⟩
  obtain ⟨Y,c⟩ := k
  have i := h.1.isCompl c
  have q : (e x).val ⊓ F Y ≤ B := by
    rw [← eq_join e h x]
    change (B ⊔ F C) ⊓ F Y ≤ B
    rw [inf_sup_right,i.inf_eq_bot,sup_bot_eq]
    exact inf_le_left
  have y := w _ q (t.cut ⟨_,i.symm⟩)
  exact (e x).property.1.trans (i.le_left_iff.mpr (disjoint_iff.mpr y))

include b d u v w in
theorem agrees (h : Lifts e F) (x : Set.Icc A ⊤) : F x.val = (e x).val := by
  rw [← eq_join e h x]
  symm
  apply sup_eq_right.mpr
  rw [← avoidAll_avoided b x.val,avoidAll,h.1.map_iInf]
  exact le_iInf fun c => le_on_complement e b d u v w h
    (x.property.1.trans c.property) ⟨_,c.val.isCompl'.symm⟩

theorem lifts_of_agreement (m : IsCoframeMap F)
    (j : ∀ x : Set.Icc A ⊤, F x.val = (e x).val) : Lifts e F := by
  have k : F A = B := by
    obtain ⟨x,y⟩ := e.surjective ⟨B,le_rfl,le_top⟩
    exact le_antisymm ((m.mono x.property.1).trans ((j x).le.trans (congrArg Subtype.val y).le))
      ((e (⟨A,le_rfl,le_top⟩ : Set.Icc A ⊤)).property.1.trans (j _).ge)
  refine ⟨m,fun x => Subtype.ext ?_⟩
  rw [← j]
  simp only [intervalProjection,inf_top_eq,m.map_sup,k]

end Order.IntervalWitness
end
