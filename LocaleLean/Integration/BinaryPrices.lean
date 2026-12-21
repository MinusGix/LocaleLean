/-
Copyright (c) 2026 LocaleLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LocaleLean contributors
-/
import LocaleLean.Integration.InfiniteOutside

/-! # Two-valued tests for agreement on null regions

The maps taking only zero and infinity are precisely the σ-valuations
given by lower families closed under countable joins. They automatically
preserve filtered meets with a finite member.
-/

open scoped ENNReal
open SigmaCompleteLattice Order
noncomputable section
namespace SigmaValuation
variable {L : Type*} [Order.Coframe L] {P : Set L} {A B : L}

/-- Only the zero family of such a law carries information. -/
def ZeroInfinity {X : Type*} [SigmaCompleteLattice X] (ρ : SigmaValuation X) : Prop :=
  ∀ A, ρ A = 0 ∨ ρ A = ∞

def allZero (X : Type*) [SigmaCompleteLattice X] : SigmaValuation X where
  toFun _ := 0
  map_bot' := rfl
  monotone' := monotone_const
  modular' _ _ := rfl
  σcontinuous' _ _ := by simp

theorem allZero_apply {X : Type*} [SigmaCompleteLattice X] (x : X) : allZero X x = 0 := rfl

theorem allZero_cocontinuous : (allZero L).IsCocontinuous := by
  rintro S _ ⟨x,m⟩
  exact le_antisymm bot_le (iInf₂_le_of_le x m le_rfl)

variable (l : IsLowerSet P) (c : CountablyClosed P)

def ofZeros : SigmaValuation L := (allZero L).outsideInfinity l c

theorem ofZeros_in (m : A ∈ P) : ofZeros l c A = 0 :=
  (allZero L).inside l c m

theorem ofZeros_out (m : A ∉ P) : ofZeros l c A = ∞ :=
  (allZero L).outside l c m

theorem ofZeros_iff : ofZeros l c A = 0 ↔ A ∈ P :=
  ⟨fun h => (allZero L).finite_inside l c (h.trans_ne ENNReal.zero_ne_top),ofZeros_in l c⟩

theorem ofZeros_zeros : (ofZeros l c).zeros = P := Set.ext fun _ => ofZeros_iff l c

theorem ofZeros_binary : (ofZeros l c).ZeroInfinity := by
  intro x
  by_cases h : x ∈ P
  · exact Or.inl (ofZeros_in l c h)
  exact Or.inr (ofZeros_out l c h)

theorem ofZeros_cocontinuous : (ofZeros l c).IsCocontinuousOnFinite :=
  (allZero L).outsideInfinity_cocontinuous l c allZero_cocontinuous.on_finite

namespace ZeroInfinity
variable {ρ τ : SigmaValuation L} (h : ρ.ZeroInfinity)
include h

theorem eq_iff (A B : L) (k : τ.ZeroInfinity) :
    ρ A = τ B ↔ (ρ A = 0 ↔ τ B = 0) := by
  refine ⟨fun e => by rw [e],fun e => ?_⟩
  by_cases z : ρ A = 0
  · exact z.trans (e.mp z).symm
  exact ((h A).resolve_left z).trans ((k B).resolve_left (mt e.mpr z)).symm

theorem of_zeros : ofZeros ρ.zeros_lower ρ.zeros_closed = ρ := by
  ext x
  exact ((ofZeros_binary _ _).eq_iff _ _ h).mpr (ofZeros_iff _ _)

theorem cocontinuous : ρ.IsCocontinuousOnFinite := by
  rw [← h.of_zeros]
  exact ofZeros_cocontinuous _ _

end ZeroInfinity

theorem iic_closed (x : L) : CountablyClosed (Set.Iic x) :=
  fun _ h _ => sSup_le fun _ k => h k

/-- A principal test charges infinity precisely off the interval [0, A]. -/
def principalTest (A : L) := ofZeros (IsLowerSet.Iic A) (iic_closed A)

theorem principalTest_binary (A : L) : (principalTest A).ZeroInfinity :=
  ofZeros_binary _ _

@[simp] theorem principalTest_zero : principalTest A B = 0 ↔ B ≤ A := ofZeros_iff _ _

theorem principalTest_infinite : principalTest A B = ∞ ↔ ¬ B ≤ A :=
  ⟨fun h k => ENNReal.zero_ne_top ((principalTest_zero.mpr k).symm.trans h),
    fun h => ofZeros_out (IsLowerSet.Iic A) (iic_closed A) h⟩

end SigmaValuation
end
