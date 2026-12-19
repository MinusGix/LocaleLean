/-
Copyright (c) 2026 LocaleLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LocaleLean contributors
-/

import LocaleLean.Integration.JointCoins
import LocaleLean.Integration.ProductObservations
import LocaleLean.Integration.DenseLimits
import LocaleLean.Integration.Adherence

/-! # Which limiting prices are possible at the diagonal?

The admissible probability laws for limiting clopen prices are exactly
the laws obtained by copying one stream. Fixing its marginal makes the
answer unique. This uses the closed diagonal in the product of two
individually random locales.
-/

open SigmaFrame SigmaFrame.Tensor SigmaCompleteLattice SigmaValuation
open scoped LocaleIntegral ENNReal Topology
namespace CantorSpace.Joint
open LocaleLean.Integration AtZero Filter
open SigmaSublocale (openSub closedSub)
noncomputable section

/-- Observe the first n bits of each stream. -/
def pairReports : ObservationFiltration independent := coinReports.prod coinReports

theorem pairReports_generate : pairReports.Generates :=
  coinReports_generate.prod coinReports_generate

theorem independent_small_cells : SmallCells independent :=
  random_small_cells.prod (prefixObservation 0)

/-- A report of exactly n comparisons, all successful. -/
def matching (n : ℕ) := (agree n).elt

theorem matching_pos (n : ℕ) : 0 < (independent (matching n)).toReal := by
  rw [matching, agree_mass, ENNReal.toReal_pow, ENNReal.toReal_inv]
  norm_num

theorem matching_approach : Approach independent matching matching :=
  ⟨agree_anti, matching_pos, fun _ => le_rfl, fun n => ⟨n, le_rfl⟩⟩

theorem matching_limit : (SigmaSublocale.iInf fun n => openSub (matching n)) = diagonal := by
  rw [diagonal, unequal, closedSub_σSup_iInf]
  apply congrArg SigmaSublocale.iInf
  funext n
  apply le_antisymm
  · exact fun _ _ => SigmaSublocale.closedSub_rel_implies_openSub_rel
      (agree n).isCompl'.symm.inf_eq_bot
  exact SigmaSublocale.closedSub_le_openSub_of_sup_eq_top (agree n).isCompl'.sup_eq_top

theorem matching_adherence : adherence independent matching = diagonal :=
  (adherence_clopen fitted full_support agree).trans matching_limit

variable (ρ : SigmaValuation Square) [IsProbabilityValuation ρ]

/-- Every law supported on the diagonal factors by its first marginal. -/
theorem diagonal_law_iff : Random.ran ρ ≤ diagonal ↔ ρ = (ρ.map inl).map copy := by
  constructor
  · intro h
    apply SigmaValuation.ext
    intro W
    exact Random.measure_eq_of_ran_rel ρ fitted (h W (inl (copy W))
      ((diagonal_rel _ _).mpr (copy_left _).symm))
  intro e U V h
  have eq := (diagonal_rel _ _).mp h
  rw [Random.ran_rel_iff ρ fitted]
  have val (W : Square) : ρ W = ρ (inl (copy W)) :=
    congrArg (fun s : SigmaValuation Square => s W) e
  rw [val U, val V, val (U ⊓ V), copy.map_inf, eq, inf_idem]
  exact ⟨rfl, rfl⟩

/-- All countably additive limits on clopens, without prescribing a marginal. -/
theorem diagonal_limits :
    (∃ V, Approach independent matching V ∧ ClopenLimit independent ρ V) ↔
      ∃ η : SigmaValuation RandomOpens, IsProbabilityValuation η ∧ ρ = η.map copy := by
  have zero : independent.outerSub (SigmaSublocale.iInf fun n => openSub (matching n)) = 0 :=
    matching_limit.symm ▸ diagonal_null
  rw [limits_iff_adherence (U := matching) (ν := ρ) fitted independent_small_cells
    pairReports_generate agree_anti zero,
    matching_adherence, diagonal_law_iff]
  constructor
  · intro e
    exact ⟨ρ.map inl, ⟨by rw [map_apply, SigmaFrameHom.map_top,
      IsProbabilityValuation.measure_top]⟩, e⟩
  rintro ⟨η, _, rfl⟩
  apply SigmaValuation.ext
  intro W
  rw [map_apply, map_apply, map_apply, map_apply, copy_left]

/-- Keeping the original first marginal singles out fair copying. -/
theorem fair_limit_unique (marginal : ∀ W, ρ (inl W) = randomValuation W)
    {V : ℕ → Square} (a : Approach independent matching V)
    (h : ClopenLimit independent ρ V) : ρ = copied := by
  obtain ⟨η, _, e⟩ := (diagonal_limits ρ).mp ⟨V, a, h⟩
  have same : η = randomValuation := by
    apply SigmaValuation.ext
    intro W
    have m := marginal W
    rwa [e, map_apply, copy_left] at m
  rw [e, same]
  rfl

end
end CantorSpace.Joint
