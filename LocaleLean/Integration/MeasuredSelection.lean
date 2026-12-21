/-
Copyright (c) 2026 LocaleLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LocaleLean contributors
-/
import LocaleLean.Integration.MeasuredFit
import LocaleLean.Integration.NullReconstruction
import LocaleLean.SigmaSublocale.SharpReconstruction

/-! # Countable selection from a faithful valuation

One faithful σ-valuation on the base suffices for reconstruction of
the null interval of every σ-valuation. Neither fittedness, a countable
basis nor a finite total mass is assumed.
-/

open Order LocaleLean.Integration.Conditioning

namespace Random.IsFaithful
variable {X : Type*} [SigmaFrame X] {μ : SigmaValuation X} (faith : IsFaithful μ)
include faith

theorem principalIdeals : SigmaFrame.HasPrincipalIdeals X :=
  fun I => greatest_of_σSup faith (fun a => a ∈ I) ⟨⊥, I.bot_mem'⟩ I.σSup_mem

/-- Minimize the mass of the meets of countable subfamilies. A countable
union attains the infimum. Adding one more constraint cannot decrease
the meet, by faithfulness. No continuity at decreasing meets is used. -/
theorem countableMeets (u : X) : CountableMeetsAt u := by
  intro S hs
  choose m glb using faith.principalIdeals.glb
  have anti {A B : Set X} (sub : A ⊆ B) : m B ≤ m A :=
    (glb A).2 fun _ hx => (glb B).1 (sub hx)
  let costs := {r | ∃ T ⊆ S, T.Countable ∧ μ (m T) = r}
  have ne : costs.Nonempty := ⟨_, ∅, Set.empty_subset _, Set.countable_empty, rfl⟩
  obtain ⟨_, _, lim, mem⟩ := exists_seq_tendsto_sInf ne (OrderBot.bddBelow costs)
  choose T sub ct eq using mem
  let R := ⋃ i, T i
  have incl : R ⊆ S := Set.iUnion_subset sub
  have count : R.Countable := Set.countable_iUnion ct
  have bound : μ (m R) ≤ sInf costs := by
    refine ge_of_tendsto' lim fun n => ?_
    rw [← eq n]
    exact μ.mono (anti (Set.subset_iUnion T n))
  refine ⟨R, incl, count, fun _ hx => hs.1 (incl hx), fun a ha => ?_⟩
  refine ((glb R).2 ha).trans (hs.2 fun x hx => ?_)
  have le := anti (Set.subset_insert x R)
  have cost : sInf costs ≤ μ (m (insert x R)) :=
    sInf_le ⟨_, Set.insert_subset hx incl, count.insert _, rfl⟩
  exact (faith _ _ le (le_antisymm (μ.mono le) (bound.trans cost))).ge.trans
    ((glb _).1 (Set.mem_insert _ _))

theorem clear_countable (u : X) :
    HasCountableSubcover (clearCongr (SigmaIdeal.principal u)) :=
  (SigmaSublocale.clear_countable_iff faith.principalIdeals u).mpr (faith.countableMeets u)

theorem generated : GeneratedByCountableSubcovers (SigmaSublocale X) :=
  (SigmaSublocale.generated_iff_countableMeets faith.principalIdeals).mpr faith.countableMeets

end Random.IsFaithful

namespace SigmaValuation
variable {X : Type*} [SigmaFrame X] (ν : SigmaValuation X)
  {μ : SigmaValuation X} (faith : Random.IsFaithful μ)

/-- The selecting valuation may differ from the law defining nullity. -/
noncomputable def measuredNullInterval :
    Set.Iic (sSup ν.nullPieces) ≃o BoundedJoinIdeal ν.nullPieces :=
  BoundedJoinIdeal.intervalIso faith.generated ν.nullPieces_lower ν.nullPieces_closed

/-- The precise interval in terms of principal clear pieces. -/
theorem le_join_null_iff_clear (principal : SigmaFrame.HasPrincipalIdeals X)
    (ct : ∀ u : X, CountableMeetsAt u) (A : SigmaSublocale X) :
    A ≤ sSup ν.nullPieces ↔
      ∀ u, clearCongr (SigmaIdeal.principal u) ≤ A →
        ν.outerSub (clearCongr (SigmaIdeal.principal u)) = 0 := by
  constructor
  · intro h u le
    obtain ⟨T, sub, count, cov⟩ := (SigmaSublocale.clear_countable_iff principal u).mpr
      (ct u) ν.nullPieces (le.trans h)
    exact ν.nullPieces_lower cov (ν.nullPieces_closed T sub count)
  exact fun h => SigmaSublocale.le_of_clear_le principal fun u le =>
    le_sSup (show clearCongr (SigmaIdeal.principal u) ∈ ν.nullPieces from h u le)

end SigmaValuation
