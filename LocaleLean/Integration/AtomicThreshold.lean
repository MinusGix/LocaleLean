/-
Copyright (c) 2026 LocaleLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LocaleLean contributors
-/
import LocaleLean.Integration.UltrafilterWeight
import LocaleLean.Integration.PartitionMaps
import LocaleLean.Integration.CrowdedLogic

/-! # The sharp weight bound for atomic region orders

Two atomic region lattices of weight below the ultrafilter number
are isomorphic whenever their complemented orders are isomorphic.
At that cardinal there is a pair with faithful probabilities and
nonisomorphic region orders.
-/

open LocaleLean.Integration Order SigmaValuation TopologicalSpace
open Cardinal Set Filter
noncomputable section
namespace PartitionCardinal

variable {κ : Cardinal.{0}} {X Y : Type*} [SigmaFrame X] [SigmaFrame Y]

theorem WeightLE.sound (w : WeightLE κ X) (k : κ < reapingNumber) :
    PartitionSound (SigmaSublocale X) := by
  obtain ⟨_,_,b,e⟩ := w
  exact b.sound (by rw [lift_id]; exact e.trans_lt k)

theorem WeightLE.atomic_sound (w : WeightLE κ X) (a : IsAtomic (SigmaSublocale X))
    (k : κ < ultrafilterNumber) : PartitionSound (SigmaSublocale X) := by
  obtain ⟨_,_,b,e⟩ := w
  exact b.atomic_sound a (by rw [lift_id]; exact e.trans_lt k)

def extend (s : PartitionSound (SigmaSublocale X)) (t : PartitionSound (SigmaSublocale Y))
    (e : Clopen (SigmaSublocale X) ≃o Clopen (SigmaSublocale Y)) :
    SigmaSublocale X ≃o SigmaSublocale Y :=
  complementedIso (basis_regions X) SigmaSublocale.countableMeets_bot
    (basis_regions Y) SigmaSublocale.countableMeets_bot s t e

theorem discrete_atomic : IsAtomic (SigmaSublocale (Opens ℕ)) := by
  constructor
  intro A
  obtain ⟨B,q⟩ := SpatialRegions.discrete_all A
  let c : Clopen _ := ⟨A,B,q⟩
  by_cases h : (SpatialRegions.points c).Nonempty
  · obtain ⟨x,t⟩ := h
    exact Or.inr ⟨_,SpatialRegions.minimal x,t⟩
  exact Or.inl (bot_unique ((SpatialRegions.points_le (c := c)).mpr fun x k =>
    (h ⟨x,k⟩).elim))

theorem discrete_weight (k : ℵ₀ ≤ κ) : WeightLE κ (Opens ℕ) := by
  let b : ℕ → Opens ℕ := fun n => ⟨{n},isOpen_discrete _⟩
  refine ⟨ℕ,b,SigmaFrame.IsSigmaBasis.of_principal
    (SpatialRegions.faithful (α := ℕ)).choose_spec.principalIdeals ?_,mk_nat.le.trans k⟩
  exact fun U V r x m => r x (Set.singleton_subset_iff.mpr m) (Set.mem_singleton x)

/-- A pair witnessing ambiguity with an upper bound on both basis sizes. -/
def AtomicAmbiguity (κ : Cardinal.{0}) : Prop :=
  ∃ (X Y : Type) (_ : SigmaFrame X) (_ : SigmaFrame Y),
    WeightLE κ X ∧ WeightLE κ Y ∧
    IsAtomic (SigmaSublocale X) ∧ IsAtomic (SigmaSublocale Y) ∧
    (∃ p : ProbabilityLaw X, Random.IsFaithful p.val) ∧
    (∃ p : ProbabilityLaw Y, Random.IsFaithful p.val) ∧
    Nonempty (Clopen (SigmaSublocale X) ≃o Clopen (SigmaSublocale Y)) ∧
    ¬ Nonempty (SigmaSublocale X ≃o SigmaSublocale Y)

open FreeUltrafilterLogic in
theorem atomic_ambiguity_iff : AtomicAmbiguity κ ↔ ultrafilterNumber ≤ κ := by
  constructor
  · rintro ⟨X,Y,_,_,w,v,a,b,_,_,⟨e⟩,n⟩
    exact le_of_not_gt fun k => n ⟨extend (w.atomic_sound a k) (v.atomic_sound b k) e⟩
  intro k
  obtain ⟨F,⟨u,r,g⟩,e⟩ := attains_ultrafilter
  let t : Free := ⟨u,r⟩
  let p : Clopen (SigmaSublocale (Opens ℕ)) ≃o Set ℕ :=
    SpatialRegions.pointsIso (fun S => (isOpen_discrete S).isLocallyClosed)
  refine ⟨Logic t,Opens ℕ,inferInstance,inferInstance,(weight t κ).mpr ⟨F,g,e.le.trans k⟩,
    discrete_weight (aleph0_lt_reaping.le.trans (reaping_le_ultrafilter.trans k)),
    atomic t,discrete_atomic,probability t,
    ⟨SpatialRegions.law id,SpatialRegions.strict Function.surjective_id⟩,
    ⟨(parts t).trans p.symm⟩,?_⟩
  rintro ⟨j⟩
  obtain ⟨B,h⟩ := SpatialRegions.discrete_all (j (extra t))
  exact ((extra_character t).mpr rfl).2
    ⟨j.symm B,j.isCompl_iff.mpr (by rwa [j.apply_symm_apply])⟩

end PartitionCardinal
end
