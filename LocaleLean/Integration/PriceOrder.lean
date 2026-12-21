/-
Copyright (c) 2026 LocaleLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LocaleLean contributors
-/
import LocaleLean.Integration.PriceRepresentation

/-! # Positivity and calibration via the norm

A signed class is positive exactly when its norm equals its integral.
A faithful continuous display of such a class has vanishing negative
part. No faithfulness assumption is imposed on the old valuation.
-/

open scoped LocaleIntegral ENNReal
namespace LocaleLean.Integration.Conditioning
open SigmaValuation SignedLayer Reals
open SigmaSublocale (IsFitted)
noncomputable section
universe u
variable {X Y : Type u} [SigmaFrame X] [SigmaFrame Y]
  {μ : SigmaValuation X} [IsFiniteValuation μ] {ν : SigmaValuation Y}
  (fit : IsFitted X) {b : X →σ Y} {hm : ∀ U, ν (b U) = μ U}

/-- The norm identity detects the sign of any faithful continuous version. -/
theorem nonneg_of_norm (faith : Random.IsFaithful μ) {F : C X} (a : LayerIntegrable μ F)
    (he : ‖mk a.parts‖ = (mk a.parts).integral) : C.AnLE' 0 F := by
  rw [norm_eq, a.parts.variation_of_disjoint a.disjoint_parts, IntegrablePair.cost,
    ENNReal.toReal_add a.parts.pos_fin a.parts.neg_fin, integral_mk] at he
  have z : (∫ₗ a.parts.neg ∂μ) = 0 := by
    apply (ENNReal.toReal_eq_toReal_iff' a.parts.neg_fin ENNReal.zero_ne_top).mp
    rw [ENNReal.toReal_zero]
    linarith
  have n : (0 : 𝓛₊ X) = a.parts.neg :=
    eq_of_le_of_integral faith bot_le a.parts.neg_fin ((layerIntegral_zero μ).trans z.symm)
  have neg : (0 : NonnegFunction X) = NonnegFunction.negPart F :=
    NonnegFunction.lowerEmbedding.injective (NonnegFunction.toLower_zero.trans n)
  have eq : F = C.posPart F - C.negPart F := C.self_eq_posPart_sub_negPart F
  have e : C.negPart F = 0 := congrArg NonnegFunction.toC neg.symm
  rw [e, sub_zero] at eq
  exact eq.symm ▸ C.AnLE'_zero_posPart F

include fit in
theorem norm_of_positive {x : L¹ₗ μ} (pos : Monotone x.integralOn) : ‖x‖ = x.integral := by
  refine le_antisymm (norm_le_of_fitted_tests fit x fun U => ?_)
    ((le_abs_self _).trans (x.abs_integralOn_le_norm ⊤))
  unfold integral
  linarith only [pos (show U ≤ ⊤ from le_top)]

include fit in
theorem Version.nonneg (faith : Random.IsFaithful ν) {x : L¹ₗ μ} {F : C Y}
    (v : Version b hm x F) (e : ‖x‖ = x.integral) : C.AnLE' 0 F := by
  let := finite_of_marginal b hm
  obtain ⟨a, ha⟩ := (version_iff_pull fit _ _).mp v
  apply nonneg_of_norm faith a
  rw [ha, norm_pullClass, e, ← expect_integral fit b hm, expect_pull]

omit [IsFiniteValuation μ] in
theorem Version.nonnegative_on {x : L¹ₗ μ} {F : NonnegFunction Y}
    (v : Version b hm x F.toC) (U : X) :
    (F.toLower •ₗ ν) (b U) ≠ ⊤ ∧ ((F.toLower •ₗ ν) (b U)).toReal = x.integralOn U := by
  obtain ⟨p, hp, a, ha⟩ := v
  have fin : (∫ₗ F.toLower ∂ν) ≠ ⊤ := by
    rwa [LayerIntegrable, abs_nonnegFunction] at a
  let q : IntegrablePair ν := ⟨F.toLower, 0, fin, by simp⟩
  have r := q.represents_sub F 0 rfl NonnegFunction.toLower_zero
  rw [NonnegFunction.toC_zero, sub_zero] at r
  obtain ⟨_, e⟩ := r
  have eq : q.integralOn (b U) = p.integralOn U :=
    (congrFun ((mk_eq_iff _ _).mp (e.symm.trans ha)) _).trans (p.integralOn_pullback b hm U)
  rw [IntegrablePair.integralOn, show (q.neg •ₗ ν) (b U) = 0 from layerIntegral_zero _,
    ENNReal.toReal_zero, sub_zero] at eq
  exact ⟨q.pos_fin_on _, eq.trans (congrArg (fun t : L¹ₗ μ => t.integralOn U) hp)⟩

theorem price_nonneg_iff (x : L¹ₗ μ) :
    C.AnLE' 0 (price fit x) ↔ Monotone x.integralOn := by
  constructor
  · intro p U V le
    let F : NonnegFunction (Hull μ fit) := ⟨_, p⟩
    have h := (price_spec fit x).nonnegative_on (F := F)
    rw [← (h U).2, ← (h V).2]
    exact ENNReal.toReal_mono (h V).1 ((F.toLower •ₗ mass μ fit).mono ((embed μ fit).monotone le))
  intro p
  exact (price_spec fit x).nonneg fit (faithful μ fit) (norm_of_positive fit p)

include fit in
theorem positive_iff_norm (x : L¹ₗ μ) : Monotone x.integralOn ↔ ‖x‖ = x.integral :=
  ⟨norm_of_positive fit, fun e =>
    (price_nonneg_iff fit x).mp ((price_spec fit x).nonneg fit (faithful μ fit) e)⟩

theorem price_mono {s t : L¹ₗ μ} (h : Monotone (t - s).integralOn) :
    C.AnLE' (price fit s) (price fit t) := by
  have a := ((price_nonneg_iff fit _).mpr h).add_right (price fit s)
  change C.AnLE' (0 + price fit s) (price fit (t - s) + price fit s) at a
  rwa [zero_add, ← price_add, sub_add_cancel] at a

end
end LocaleLean.Integration.Conditioning
