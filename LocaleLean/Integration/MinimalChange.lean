/-
Copyright (c) 2026 LocaleLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LocaleLean contributors
-/
import LocaleLean.Integration.VanishingOrder

/-! # The least extension is forced by retaining all positive regions

A kernel on the exact nulls has just one extension to all the Gδ
tests which does not remove positive regions. This property uses only
the null ideal. There is no finiteness assumption.
-/

open Order SigmaSublocale SigmaCompleteLattice
noncomputable section
namespace SigmaValuation
variable {X Y : Type*} [SigmaFrame X] [SigmaFrame Y] {μ : SigmaValuation X}
local notation "Q" => (μ.exactPieces)
local notation "L" => SigmaSublocale X
namespace ExactChange
variable (fit : IsFitted X) {R : μ.exactPieces → μ.exactPieces → Prop}
  {b : X →σ Y} {T : SigmaSublocale (Delta X)} {S : Set μ.exactPieces}


theorem null_of_away {a : Delta X} (k : (away μ).rel a ⊤) :
    a.region ∈ μ.nullPieces := by
  obtain ⟨p,r⟩ := k
  change a.region ⊔ p.val.val = ⊥ ⊔ p.val.val at r
  exact μ.nullPieces_lower (sup_eq_right.mp (r.trans (bot_sup_eq _))) p.val.property

include fit

theorem retain (l : away μ ≤ Delta.compare b) : NoPositiveLoss μ (pullback b) := by
  intro A h
  obtain ⟨G,g,j,z⟩ := removed_gdelta fit _ h
  exact μ.nullPieces_lower j (null_of_away (a := ⟨G,g⟩) (l _ _ (z.trans (pullback_bot b).symm)))

theorem change_retains (R : μ.exactPieces → μ.exactPieces → Prop) :
    NoPositiveLoss μ (pullback (change fit R)) := by
  apply retain fit
  rw [change,Delta.compare_realize]
  exact away_le R

theorem realizes_retains (l : away μ ≤ T) : NoPositiveLoss μ (pullback (Delta.realize fit T)) :=
  retain fit (by rwa [Delta.compare_realize])

theorem compare_le {Z : Type*} [SigmaFrame Z] {c : X →σ Z}
    (z : NoPositiveLoss μ (pullback b)) (m : survivors μ (pullback c) ⊆
      survivors μ (pullback b)) : Delta.compare c ≤ Delta.compare b := by
  have t := (comparison_order fit z).mp m
  intro a d k
  exact le_antisymm (t _ _ (Eq.le k)) (t _ _ (Eq.ge k))

theorem same_survival (h : TestCongruence R) (e : μ.exactKernel b = R) :
    survivors μ (pullback b) = survivors μ (pullback (change fit R)) := by
  ext p
  have k : pullback b p.val.val = pullback b (zero μ).val.val ↔
      pullback (change fit R) p.val.val = pullback (change fit R) (zero μ).val.val :=
    (iff_of_eq (congrFun (congrFun e p) (zero μ))).trans (change_iff h fit p (zero μ)).symm
  change pullback b _ = pullback b ⊥ ↔ pullback (change fit R) _ =
    pullback (change fit R) ⊥ at k
  rw [pullback_bot,pullback_bot] at k
  exact not_congr k

theorem minimal_iff (h : TestCongruence R) (e : μ.exactKernel b = R) :
    NoPositiveLoss μ (pullback b) ↔ Delta.compare b = extend R := by
  refine ⟨fun z => le_antisymm (((all_extensions h b).mp e).2) ?_,
    fun k => retain fit (k.symm ▸ away_le R)⟩
  have l := compare_le fit z (same_survival fit h e).ge
  rwa [change,Delta.compare_realize] at l

theorem retains_iff :
    NoPositiveLoss μ (pullback b) ↔ away μ ≤ Delta.compare b := by
  refine ⟨fun k => ?_,retain fit⟩
  rw [(minimal_iff fit (exact_relation μ b) rfl).mp k]
  exact away_le _

end ExactChange
end SigmaValuation
end
