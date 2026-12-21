/-
Copyright (c) 2026 LocaleLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LocaleLean contributors
-/
import LocaleLean.Integration.DeltaLogic
import LocaleLean.Integration.BooleanNulls

/-! # Realizing comparisons on the Gδ regions

A quotient of the opposite Gδ order makes all the original opens
complemented. Inverse images of Gδ regions are exactly the closed
regions assigned to their quotient classes. This realizes every
σ-congruence as an equality pattern on these inverse images.
-/

open SigmaCompleteLattice SigmaValuation LocaleLean.Integration
noncomputable section
namespace SigmaSublocale
variable {X Y : Type*} [SigmaFrame X] [SigmaFrame Y]
local notation "L" => SigmaSublocale X

namespace Delta
variable (fit : IsFitted X) (k : Delta X →σ Y)

theorem closed_compare {a b : Y} : closedSub a ≤ closedSub b ↔ b ≤ a := by
  refine ⟨fun h => openSub_le_openSub_iff.mp ?_,closedSub_anti⟩
  exact (closedSub_isCompl_openSub a).le_right_iff.mpr
    (Disjoint.mono_right h (openSub_isCompl_closedSub b).disjoint)

theorem closed_eq {a b : Y} : closedSub a = closedSub b ↔ a = b := by
  rw [le_antisymm_iff,closed_compare,closed_compare,and_comm,← le_antisymm_iff]

theorem action (d : Delta X) :
    pullback (k.comp (embed fit)) d.region = closedSub (k d) := by
  obtain ⟨u,e⟩ := generate d
  rw [e,k.map_σSup,closedSub_σSup_iInf,iInf_eq_sInf]
  change pullback (k.comp (embed fit)) (⨅ i, openSub (u i)) =
    ⨅ i, closedSub (k (positive (u i)))
  rw [(coframe_pullback _).map_iInf]
  apply iInf_congr
  intro i
  rw [pullback_openSub]
  apply openSub_eq_closedSub
  change IsCompl (k (embed fit (u i))) (k (positive (u i)))
  exact IsCompl.of_eq
    (by rw [← k.map_inf,(partners fit (u i)).inf_eq_bot,k.map_bot])
    (by rw [← k.map_sup,(partners fit (u i)).sup_eq_top,k.map_top])

def realize (R : SigmaSublocale (Delta X)) : X →σ R.Quotient :=
  (Quotient.mkHom R).comp (embed fit)

theorem realizes (R : SigmaSublocale (Delta X)) (a b : Delta X) :
    pullback (realize fit R) a.region = pullback (realize fit R) b.region ↔ R.rel a b := by
  rw [realize,action,action,closed_eq]
  exact Quotient.mk_eq_mk

include fit in
theorem clopen_quotient (R : SigmaSublocale (Delta X)) : ClopenGenerated R.Quotient := by
  intro z
  induction z using SigmaSublocale.Quotient.inductionOn
  rename_i u
  obtain ⟨c,e⟩ := clopen fit u
  let k := Quotient.mkHom R
  exact ⟨fun n => (c n).map k, (k.map_σSup _).symm.trans (congrArg k e)⟩

def compare (b : X →σ Y) : SigmaSublocale (Delta X) where
  rel a c := pullback b a.region = pullback b c.region
  equiv := ⟨fun _ => rfl,Eq.symm,Eq.trans⟩
  inf_congr {a c d e} l m := by
    change pullback b (_ ⊔ _) = pullback b (_ ⊔ _)
    rw [pullback_sup,pullback_sup,l,m]
  σSup_congr {a c} l := by
    change pullback b (⨅ i, (a i).region) = pullback b (⨅ i, (c i).region)
    rw [(coframe_pullback _).map_iInf,(coframe_pullback _).map_iInf]
    exact iInf_congr l

theorem compare_realize (R : SigmaSublocale (Delta X)) : compare (realize fit R) = R :=
  SigmaSublocale.ext fun _ _ => realizes _ _ _ _

end Delta
end SigmaSublocale
end
