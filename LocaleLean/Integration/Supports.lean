/-
Copyright (c) 2026 LocaleLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LocaleLean contributors
-/
import LocaleLean.Integration.StreamEnvelopes
import LocaleLean.Integration.FiniteChanges

/-! # Approximating the support of a closed region by a single orbit

For almost every ordinary stream, its finite modifications visit every
positive basic part of a prescribed closed region. The exceptional set
depends only on this closed region. Every open containing the whole
orbit therefore contains the clear piece of the closed region.
-/

namespace CantorSpace.NullPieces
open Filter MeasureTheory TopologicalSpace FiniteChanges
open SigmaSublocale SigmaCompleteLattice
noncomputable section
local notation "Ω" => ℕ → Bool
local notation "V" => Opens Ω
local notation "X" => RandomOpens
local notation "m" => cantorMeasure

/-- The largest ordinary open inducing a given random open. -/
theorem largest_open (u : X) : ∃ U : V, randomMap U = u ∧
    ∀ v : V, randomMap v ≤ u ↔ v ≤ U := by
  obtain ⟨a,rfl⟩ := randomMap_surjective u
  obtain ⟨U,eq,h⟩ := exists_greatest_rep stream_basis (Random.ran cantorValuation) a
  have rep : randomMap U = randomMap a := (SigmaSublocale.Quotient.mk_eq_mk.mpr eq).symm
  refine ⟨U,rep,fun v => ⟨fun le => h v ?_,fun le => (randomMap.monotone le).trans rep.le⟩⟩
  apply SigmaSublocale.Quotient.mk_eq_mk.mp
  change randomMap a = randomMap (a ⊔ v)
  rw [randomMap.map_sup,sup_eq_left.mpr le]

theorem randomMap_le_iff (a b : V) :
    randomMap a ≤ randomMap b ↔ m ((a : Set Ω) \ b) = 0 := by
  have split := measure_inter_add_sdiff (μ := m) (a : Set Ω) b.isOpen.measurableSet
  have eq : randomValuation (randomMap a ⊓ randomMap b) = m ((a : Set Ω) ∩ b) := by
    rw [← randomMap.map_inf]
    rfl
  constructor
  · intro le
    rw [inf_eq_left.mpr le] at eq
    rw [← eq] at split
    exact (ENNReal.add_right_inj (measure_ne_top m (a : Set Ω))).mp
      (split.trans (add_zero _).symm)
  intro zero
  rw [zero,add_zero] at split
  apply inf_eq_left.mp
  exact randomValuation_faithful _ _ inf_le_left (eq.trans split)

/-- A null set independent of the future covering test. -/
theorem support_hit (u : X) :
    ∃ E : StreamNull, ∀ x : Ω, x ∉ E.val → ∀ v : V, saturate {x} ⊆ v →
      clearCongr (SigmaIdeal.principal u) ≤ openSub (randomMap v) := by
  classical
  obtain ⟨U,rep,largest⟩ := largest_open u
  obtain ⟨b,hb⟩ := stream_basis
  let C (i : ℕ) := (b i : Set Ω) \ U
  let good (x : Ω) := ∀ i, ¬ b i ≤ U → x ∈ saturate (C i)
  have full : ∀ᵐ x ∂m, good x := by
    apply ae_all_iff.mpr
    intro i
    by_cases sub : b i ≤ U
    · exact Eventually.of_forall fun _ bad => (bad sub).elim
    have ne : m (C i) ≠ 0 := fun z => sub ((largest _).mp
      (((randomMap_le_iff _ _).mpr z).trans rep.le))
    exact (saturate_conull ((b i).isOpen.measurableSet.diff U.isOpen.measurableSet)
      ne).mono (fun _ h _ => h)
  refine ⟨⟨{x | ¬ good x},ae_iff.mp full⟩, fun x hx v all => ?_⟩
  apply (clear_principal_le_iff u _).mpr
  intro a h
  change u ⊓ randomMap v = (u ⊔ a) ⊓ randomMap v at h
  have sub : a ⊓ randomMap v ≤ u :=
    (inf_le_inf_right _ le_sup_right).trans (h.ge.trans inf_le_left)
  obtain ⟨w,rfl⟩ := randomMap_surjective a
  have le : w ⊓ v ≤ U := (largest _).mp (by rw [randomMap.map_inf]; exact sub)
  apply (largest w).mpr
  apply hb w U
  intro i wi
  by_contra bad
  obtain ⟨y, hy, eq⟩ := (show good x from not_not.mp hx) i bad
  exact hy.2 (le (show y ∈ w ⊓ v from ⟨wi hy.1, all ⟨x, rfl, eq.symm⟩⟩))

end
end CantorSpace.NullPieces
