/-
Copyright (c) 2026 LocaleLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LocaleLean contributors
-/
import LocaleLean.Congruence.ClearDecomposition
import LocaleLean.Integration.NoAlarm

/-! Common random sublocales and relative support.

Testing a family of finite laws on *every closed restriction* detects
exactly the inclusions between their common random sublocales on Cantor space.
For general σ-frames use saturated σ-ideals instead of closed restrictions.
-/
namespace Random.CommonSupport
open SigmaSublocale SigmaValuation Random
open SigmaCompleteLattice
variable {X : Type*} [SigmaFrame X]

/-- Relative full support on the closed complement of U. -/
def FullOn (μ : SigmaValuation X) (U : X) : Prop :=
  ∀ W, μ W = μ (W ⊓ U) → W ≤ U

theorem support_iff (fit : IsFitted X) (μ : SigmaValuation X) [IsFiniteValuation μ] (U : X) :
    clearCongr (SigmaIdeal.principal U) ≤ ran μ ↔ FullOn μ U := by
  rw [clearCongr_le_iff_isSaturated]
  constructor
  · intro h W eq
    have rel : (ran μ).rel W (W ⊓ U) :=
      (ran_rel_iff μ fit _ _).mpr (by rw [← inf_assoc, inf_idem]; exact ⟨eq, rfl⟩)
    exact (h rel).mpr (show W ⊓ U ≤ U from inf_le_right)
  · intro h a b e
    obtain ⟨ha, hb⟩ := (ran_rel_iff μ fit _ _).mp e
    change a ≤ U ↔ b ≤ U
    exact ⟨fun le => h b (le_antisymm
      (hb.le.trans (μ.mono (le_inf inf_le_right (inf_le_left.trans le)))) (μ.mono inf_le_left)),
      fun le => h a (le_antisymm
      (ha.le.trans (μ.mono (le_inf inf_le_left (inf_le_right.trans le)))) (μ.mono inf_le_left))⟩

/-- Arbitrary families, including uncountable ones. -/
theorem criterion (fit : IsFitted X)
    (principal : ∀ I : SigmaIdeal X, ∃ U, I = SigmaIdeal.principal U)
    {ι : Type*} (μ : ι → SigmaValuation X) [∀ i, IsFiniteValuation (μ i)]
    (ν : SigmaValuation X) [IsFiniteValuation ν] :
    (⨅ i, ran (μ i)) ≤ ran ν ↔ ∀ U, (∀ i, FullOn (μ i) U) → FullOn ν U := by
  rw [le_iff_clearCongr]
  constructor
  · intro h U hu
    exact (support_iff fit ν U).mp (h _ (_root_.le_iInf fun i =>
      (support_iff fit (μ i) U).mpr (hu i)))
  · intro h I le
    obtain ⟨U, rfl⟩ := principal I
    exact (support_iff fit ν U).mpr (h U fun i =>
      (support_iff fit (μ i) U).mp (le.trans (_root_.iInf_le _ i)))

open TopologicalSpace CantorSpace
abbrev Streams := Opens (ℕ → Bool)

theorem cantor_principal (I : SigmaIdeal Streams) :
    ∃ U, I = SigmaIdeal.principal U := by
  classical
  obtain ⟨e, he⟩ := exists_surjective_nat (Σ n : ℕ, Fin n → Bool)
  let D (i : ℕ) := (prefixCylinder (e i).2).elt
  let g (i : ℕ) := if D i ∈ I then D i else ⊥
  have mem : σSup g ∈ I := I.σSup_mem _ fun i => by
    unfold g
    split
    · assumption
    · exact I.bot_mem
  refine ⟨σSup g, le_antisymm ?_ (fun _ le => I.down_closed le mem)⟩
  intro W hw
  obtain ⟨C, eq, hc⟩ := prefix_cover W
  change W ≤ σSup g
  rw [← eq]
  apply σSup_le
  intro i
  rcases hc i with h | ⟨n, w, h⟩
  · rw [h]; exact bot_le
  obtain ⟨j, hj⟩ := he ⟨n, w⟩
  have d : D j = (C i).elt := by unfold D; rw [hj, h]
  have dj : D j ∈ I := I.down_closed (d.le.trans
    ((le_σSup (fun k => (C k).elt) i).trans eq.le)) hw
  exact (show (C i).elt = g j by unfold g; rw [ite_eq_left dj, d]).le.trans (le_σSup g j)

theorem cantor {ι : Type*} (μ : ι → SigmaValuation Streams) [∀ i, IsFiniteValuation (μ i)]
    (ν : SigmaValuation Streams) [IsFiniteValuation ν] :
    (⨅ i, ran (μ i)) ≤ ran ν ↔ ∀ U, (∀ i, FullOn (μ i) U) → FullOn ν U :=
  criterion opens_isFitted cantor_principal μ ν

end Random.CommonSupport
