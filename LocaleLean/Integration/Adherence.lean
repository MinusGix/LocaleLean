/-
Copyright (c) 2026 LocaleLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LocaleLean contributors
-/

import LocaleLean.Integration.LimitCriterion
import LocaleLean.Congruence.GeneralizedClosed

/-! # The sublocale controlling limits of conditional prices

Take the generalized closure of each report restricted to Ran, then
intersect those closures. This is the adherence of the filter of
reports relative to the law. A probability valuation is compatible
exactly when its random sublocale lies in that intersection.
-/

namespace SigmaSublocale
variable {X : Type*} [SigmaFrame X]

theorem le_closedSub_iff_rel_bot (Z : SigmaSublocale X) (W : X) :
    Z ≤ closedSub W ↔ Z.rel W ⊥ := by
  refine ⟨fun h => h _ _ (by change W ⊔ W = ⊥ ⊔ W; simp), fun e A B h => ?_⟩
  change A ⊔ W = B ⊔ W at h
  have eq (V : X) : Z.rel (V ⊔ W) V := by
    simpa only [sup_bot_eq] using Z.sup_congr (Z.refl V) e
  exact Z.trans (Z.symm (eq A)) (h.symm ▸ eq B)

theorem le_genClosure_iff (A B : SigmaSublocale X) :
    A ≤ genClosure B ↔ ∀ W, B ≤ closedSub W → A ≤ closedSub W := by
  constructor
  · intro h W le
    have e : SigmaIdeal.principal W ≤ generalizedClosedStar B :=
      generalizedClosedStar_galois.mpr ((generalizedClosed_principal W).symm ▸ le)
    exact h.trans (generalizedClosed_le_closedSub (e (SigmaIdeal.self_mem_principal W)))
  exact fun h => le_generalizedClosed fun W hw =>
    h W ((le_genClosure B).trans (generalizedClosed_le_closedSub hw))

end SigmaSublocale

namespace Random
open SigmaValuation SigmaSublocale
variable {X : Type*} [SigmaFrame X] (μ : SigmaValuation X) [IsFiniteValuation μ]
  (fit : IsFitted X)

include fit in
theorem ran_le_closedSub_iff (W : X) : ran μ ≤ closedSub W ↔ μ W = 0 := by
  rw [le_closedSub_iff_rel_bot, ran_rel_iff μ fit]
  simp

include fit in
theorem report_le_closedSub_iff (U W : X) :
    openSub U ⊓ ran μ ≤ closedSub W ↔ μ (U ⊓ W) = 0 := by
  rw [le_closedSub_iff_rel_bot, openSub_inf_rel, bot_inf_eq, ran_rel_iff μ fit, inf_comm W]
  simp

end Random

open scoped ENNReal Topology
namespace LocaleLean.Integration.AtZero
open SigmaCompleteLattice SigmaValuation Filter
open SigmaSublocale (openSub IsFitted)
noncomputable section
variable {X : Type*} [SigmaFrame X] {μ : SigmaValuation X} [IsFiniteValuation μ]
  {ν : SigmaValuation X} [IsProbabilityValuation ν] {U V : ℕ → X}

open SigmaSublocale (closedSub le_genClosure_iff)

/-- Adherence computed after imposing the original random law at each stage. -/
def adherence (μ : SigmaValuation X) (U : ℕ → X) :=
  SigmaSublocale.iInf fun j => genClosure (openSub (U j) ⊓ Random.ran μ)

omit [IsFiniteValuation μ] in
theorem Approach.same_adherence (h : Approach μ U V) :
    adherence μ V = adherence μ U := by
  apply le_antisymm
  · apply SigmaSublocale.le_iInf
    intro n
    exact (SigmaSublocale.iInf_le _ n).trans
      (genClosure_mono (inf_le_inf_right _ (SigmaSublocale.openSub_mono (h.inside n))))
  apply SigmaSublocale.le_iInf
  intro n
  obtain ⟨i, hi⟩ := h.contains n
  exact (SigmaSublocale.iInf_le _ i).trans
    (genClosure_mono (inf_le_inf_right _ (SigmaSublocale.openSub_mono hi)))

theorem compatible_iff (fit : IsFitted X) :
    Compatible μ ν U ↔ Random.ran ν ≤ adherence μ U := by
  constructor
  · intro h
    apply SigmaSublocale.le_iInf
    intro j
    apply (le_genClosure_iff _ _).mpr
    intro W le
    rw [Random.ran_le_closedSub_iff _ fit]
    exact h j W ((Random.report_le_closedSub_iff _ fit _ _).mp le)
  intro h j W z
  rw [← Random.ran_le_closedSub_iff ν fit]
  exact (le_genClosure_iff _ _).mp (h.trans (SigmaSublocale.iInf_le _ j)) W
    ((Random.report_le_closedSub_iff μ fit _ _).mpr z)

theorem limits_iff_adherence (fit : IsFitted X) (small : SmallCells μ)
    {F : ObservationFiltration μ} (gen : F.Generates) (anti : Antitone U)
    (zero : μ.outerSub (SigmaSublocale.iInf fun n => openSub (U n)) = 0) :
    (∃ V, Approach μ U V ∧ ClopenLimit μ ν V) ↔ Random.ran ν ≤ adherence μ U :=
  (clopen_limit_iff fit small gen anti zero).trans (compatible_iff fit)

/-- For clopen reports and a full-support law, the adherence is the
actual intersection, even when the law is unfaithful. -/
theorem adherence_clopen (fit : IsFitted X) (supp : ∀ W, μ W = 0 → W = ⊥)
    (C : ℕ → Clopen X) :
    adherence μ (fun n => (C n).elt) =
      SigmaSublocale.iInf fun n => openSub (C n).elt := by
  unfold adherence
  apply congrArg SigmaSublocale.iInf
  funext n
  apply le_antisymm
  · have le : openSub (C n).elt ⊓ Random.ran μ ≤ closedSub (C n).compl := by
      rw [Random.report_le_closedSub_iff _ fit, (C n).isCompl'.inf_eq_bot, μ.map_bot]
    exact ((le_genClosure_iff _ _).mp le_rfl _ le).trans
      (SigmaSublocale.closedSub_le_openSub_of_sup_eq_top (C n).isCompl'.sup_eq_top)
  apply (le_genClosure_iff _ _).mpr
  intro W h
  have e := supp _ ((Random.report_le_closedSub_iff _ fit _ _).mp h)
  exact fun _ _ => SigmaSublocale.closedSub_rel_implies_openSub_rel ((inf_comm _ _).trans e)

/-- Dense reports relative to the random law leave every law available. -/
theorem adherence_top (fit : IsFitted X)
    (dense : ∀ j W, μ (U j ⊓ W) = 0 → W = ⊥) : adherence μ U = ⊤ := by
  apply top_unique
  apply SigmaSublocale.le_iInf
  intro j
  apply (le_genClosure_iff _ _).mpr
  intro W h
  rw [dense j W ((Random.report_le_closedSub_iff _ fit _ _).mp h),
    SigmaSublocale.closedSub_bot]

end
end LocaleLean.Integration.AtZero
