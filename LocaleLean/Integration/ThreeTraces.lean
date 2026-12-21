/-
Copyright (c) 2026 LocaleLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LocaleLean contributors
-/
import LocaleLean.Integration.OppositeTraces

/-! # All three possible failures for one null order

The factor bounded by null opens absorbs a second copy of itself.
This gives a third fitted probability space with the same null order
as the almost-open space, this time failing both separation and
realization. Again the join of the null pieces is top.
-/

open SigmaSublocale Order

namespace SigmaValuation
variable {X : Type*} [SigmaFrame X] (μ : SigmaValuation X) {A B : SigmaSublocale X}

/-- Split a piece contained in a null open at any complemented pair. -/
noncomputable def openBoundSplit (c : IsCompl A B) :
    ↥(μ.inNullOpenBelow ⊤) ≃o ↥(μ.inNullOpenBelow A) × ↥(μ.inNullOpenBelow B) where
  toFun p :=
    (⟨p.val ⊓ A,μ.inNullOpen_lower inf_le_left p.property.1,Set.mem_Iic.mpr inf_le_right⟩,
     ⟨p.val ⊓ B,μ.inNullOpen_lower inf_le_left p.property.1,Set.mem_Iic.mpr inf_le_right⟩)
  invFun p := ⟨p.1.val ⊔ p.2.val,by
    obtain ⟨u,z,le⟩ := p.1.property.1
    obtain ⟨v,w,h⟩ := p.2.property.1
    refine ⟨⟨u ⊔ v,le_zero_iff.mp ((μ.map_sup _ _).trans (by rw [z,w,add_zero])),?_⟩,
      Set.mem_Iic.mpr le_top⟩
    rw [openSub_sup]
    exact sup_le_sup le h⟩
  left_inv p := by
    apply Subtype.ext
    change p.val ⊓ A ⊔ p.val ⊓ B = p.val
    rw [← inf_sup_left,c.sup_eq_top,inf_top_eq]
  right_inv p := by
    apply Prod.ext <;> apply Subtype.ext
    · change (p.1.val ⊔ p.2.val) ⊓ A = p.1.val
      rw [inf_sup_right,inf_eq_left.mpr p.1.property.2,
        (c.disjoint.symm.mono_left p.2.property.2).eq_bot,sup_bot_eq]
    change (p.1.val ⊔ p.2.val) ⊓ B = p.2.val
    rw [inf_sup_right,inf_eq_left.mpr (show p.2.val ≤ B from p.2.property.2),
      (c.disjoint.mono_left p.1.property.2).eq_bot,bot_sup_eq]
  map_rel_iff' := by
    intro p q
    change p.val ⊓ A ≤ q.val ⊓ A ∧ p.val ⊓ B ≤ q.val ⊓ B ↔ p.val ≤ q.val
    refine ⟨fun h => ?_,fun le => ⟨inf_le_inf_right _ le,inf_le_inf_right _ le⟩⟩
    simpa only [← inf_sup_left,c.sup_eq_top,inf_top_eq] using sup_le_sup h.1 h.2

end SigmaValuation

namespace CantorSpace.AlmostCoin.Combined
open LocaleLean.Integration MeasureTheory NullPieces.Toggle
noncomputable section

abbrev I := ↥(price.inNullOpenBelow ⊤)
abbrev J := ↥(price.inNullOpenBelow H)

theorem zero_flip (s : Set Stream) (ms : MeasurableSet s) (z : cantorMeasure s = 0) :
    cantorMeasure (bits {0} ⁻¹' s) = 0 := by
  rw [← Measure.map_apply (bits {0}).continuous.measurable ms,bits_measure,z]

def switch : Tests →σ Tests := AlmostOpen.preimage cantorMeasure (bits {0}) zero_flip

theorem switch_twice (u : Tests) : switch (switch u) = u := by
  apply Subtype.ext
  ext x
  change bits {0} (bits {0} x) ∈ u.val ↔ _
  have e : bits {0} (bits {0} x) = x := by
    funext i
    rw [bits_apply,bits_apply]
    split <;> simp
  rw [e]

abbrev T := openSub (switch heads)

theorem comp : IsCompl H T := by
  have eq : (switch heads).val = heads.valᶜ := by
    ext x
    change bits {0} x ∈ heads.val ↔ x ∉ heads.val
    simp [heads_iff,bits_apply]
  have c : IsCompl heads (switch heads) := by
    apply IsCompl.of_eq <;> apply Subtype.ext
    · change heads.val ∩ (switch heads).val = ∅
      rw [eq,Set.inter_compl_self]
    change heads.val ∪ (switch heads).val = Set.univ
    rw [eq,Set.union_compl_self]
  unfold T
  rw [openSub_eq_closedSub c.symm]
  exact openSub_isCompl_closedSub heads

abbrev action := directImage switch

theorem twice (A : Region) : action (action A) = A := by
  apply SigmaSublocale.ext
  intro u v
  change A.rel (switch (switch u)) (switch (switch v)) ↔ _
  rw [switch_twice,switch_twice]

theorem switch_in {A : Region} (h : A ∈ price.inNullOpen) : action A ∈ price.inNullOpen := by
  obtain ⟨u,z,le⟩ := h
  refine ⟨switch u,zero_flip _ u.property.1 z,(directImage_le_open_iff _ _ _).mpr ?_⟩
  rwa [switch_twice]

def exchange : J ≃o ↥(price.inNullOpenBelow T) where
  toFun p := ⟨action p.val,switch_in p.property.1,
    (directImage_le_open_iff _ _ _).mpr (by rw [switch_twice]; exact p.property.2)⟩
  invFun p := ⟨action p.val,switch_in p.property.1,(directImage_le_open_iff _ _ _).mpr
    p.property.2⟩
  left_inv p := Subtype.ext (twice p.val)
  right_inv p := Subtype.ext (twice p.val)
  map_rel_iff' := by
    intro p q
    refine ⟨fun h => ?_,fun le => (gc_directImage_pullback switch).monotone_l le⟩
    have le : action (action p.val) ≤ action (action q.val) :=
      (gc_directImage_pullback switch).monotone_l h
    rwa [twice,twice] at le

def compress : I ≃o J := Prefix.halfIso.trans (Set.orderIsoOfEq _ _ (by
  ext A
  refine ⟨fun h => ⟨h.1,?_⟩,fun h => ⟨h.1,Set.mem_Iic.mpr (le_trans h.2 le_sup_right)⟩⟩
  have eq := inf_eq_left.mpr (show A ≤ R ⊔ H from h.2)
  rw [inf_sup_left,(price.inNullOpen_disjoint fit h.1).eq_bot,bot_sup_eq] at eq
  exact eq.ge.trans inf_le_right))

def square : I ≃o I × I :=
  (price.openBoundSplit comp).trans (compress.symm.prodCongr (exchange.symm.trans compress.symm))

abbrev Space := SumOpens Tests (ActualEvents.Events cantorMeasure)
abbrev law : SigmaValuation Space := SumOpens.mix price Separated.actual
abbrev trace := BoundedJoinIdeal.trace law.nullPieces_lower

theorem fitted : IsFitted Space := SumOpens.fitted fit (ActualEvents.fit _)
theorem total_mass : law ⊤ = 1 := SigmaValuation.IsProbabilityValuation.measure_top

def absorb : Piece ≃o Piece × ↥Separated.actual.nullPieces :=
  factorization.symm.trans (((OrderIso.refl _).prodCongr square).trans
    ((OrderIso.prodAssoc _ _ _).symm.trans
      (factorization.prodCongr (ActualEvents.nullIso cantorMeasure).symm)))

def same : Piece ≃o ↥law.nullPieces :=
  absorb.trans (SumOpens.pieces _ _)

theorem cover : SupSet.sSup law.nullPieces = ⊤ :=
  (SumOpens.null_cover_iff price Separated.actual).mpr
    ⟨top_unique (detects.le fit fun _ _ z => _root_.le_sSup z),
      ActualEvents.cover _ cantorMeasure_singleton⟩

theorem neither : ¬ Function.Injective trace ∧ ¬ Function.Surjective trace := by
  have pos : Separated.actual ⊤ ≠ 0 :=
    (SigmaValuation.IsProbabilityValuation.measure_top (μ := Separated.actual)).trans_ne one_ne_zero
  exact ⟨fun h => ActualEvents.not_injective _ cantorMeasure_singleton pos
    (((SumOpens.trace_injective_iff price Separated.actual).mp h).2),
    fun h => not_surjective (((SumOpens.trace_surjective_iff price Separated.actual).mp h).1)⟩

/-- The missing fourth combination is impossible in every presentation. -/
theorem never_bijective {X : Type*} [SigmaFrame X] (ν : SigmaValuation X)
    (fitted : IsFitted X) (e : Piece ≃o ↥ν.nullPieces) :
    ¬ Function.Bijective (BoundedJoinIdeal.trace ν.nullPieces_lower) := by
  intro h
  have red : price.CompletionTest :=
    CountableMeetsAt.map_bot (BoundedJoinIdeal.congr e).symm
      (((ν.trace_bijective_iff fitted).mp h).1)
  exact not_surjective ((price.completionTest_iff_surjective fit detects).mp red)

end
end CantorSpace.AlmostCoin.Combined
