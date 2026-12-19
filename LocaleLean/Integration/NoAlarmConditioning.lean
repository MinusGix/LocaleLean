/-
Copyright (c) 2026 LocaleLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LocaleLean contributors
-/
import LocaleLean.Integration.ConditioningEvent
import LocaleLean.Integration.NoAlarmMartingale

/-! # The new quiet open has exactly the value of the no-alarm prize -/

open scoped LocaleIntegral ENNReal
namespace CantorSpace.NoAlarm
open LocaleLean.Integration LocaleLean.Integration.Conditioning Reals
noncomputable section

theorem random_fitted : SigmaSublocale.IsFitted RandomOpens :=
  fitted_of_clopens random_clopen_cover

def alarmPrice := oneEvent randomValuation alarm

theorem alarmPrice_eq :
    alarmPrice () = coinReports.condExp (SignedLayer.event randomValuation alarm) :=
  SignedLayer.ext fun U =>
    (coinReports.integralOn_condExp _ (coinReports_generate U)).symm

def quiet := readout random_fitted alarmPrice () (lowerRay (1/2))

theorem quiet_complement : IsCompl (base random_fitted alarmPrice alarm) quiet :=
  new_complement randomValuation random_fitted alarm

theorem quiet_is_new : ¬ ∃ V, base random_fitted alarmPrice V = quiet := by
  rintro ⟨V, h⟩
  have inj := base_injective random_fitted alarmPrice randomValuation_faithful
  apply no_complement
  refine ⟨V, disjoint_iff.mpr (inj ?_), codisjoint_iff.mpr (inj ?_)⟩
  · rw [map_inf, h, quiet_complement.inf_eq_bot, SigmaFrameHom.map_bot]
  · rw [SigmaFrameHom.map_sup, h, quiet_complement.sup_eq_top, SigmaFrameHom.map_top]

theorem quiet_value (U : RandomOpens) :
    (law random_fitted alarmPrice (quiet ⊓ base random_fitted alarmPrice U)).toReal =
      prize.integralOn U := by
  let m := law random_fitted alarmPrice
  let b := base random_fitted alarmPrice
  have e := m.map_sup_of_Disjoint
    (quiet_complement.symm.disjoint.mono (inf_le_left (b := b U)) (inf_le_left (b := b U)))
  rw [← inf_sup_right, quiet_complement.symm.sup_eq_top, top_inf_eq, ← b.map_inf] at e
  rw [value_eq, ← law_base random_fitted alarmPrice U,
    ← law_base random_fitted alarmPrice (alarm ⊓ U)]
  change _ = (m (b U)).toReal - (m (b (alarm ⊓ U))).toReal
  rw [e, ENNReal.toReal_add (m.measure_ne_top _) (m.measure_ne_top _), add_sub_cancel_right]

end
end CantorSpace.NoAlarm
