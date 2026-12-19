/-
Copyright (c) 2026 LocaleLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LocaleLean contributors
-/
import LocaleLean.Integration.ReportKernel

/-! # Continuous conditional probabilities without a filtration

Every measured observation with fitted report base has a simultaneous
conditional law on the measured hull. The kernel is a valuation in lower
functions, and each probability also has a continuous real display.
-/

open scoped LocaleIntegral ENNReal
namespace LocaleLean.Integration.Conditioning
open SigmaValuation SigmaCompleteLattice SignedLayer Reals LowerFunction
open SigmaSublocale (IsFitted)
noncomputable section
universe u
variable {X Y : Type u} [SigmaFrame X] [SigmaFrame Y]
  {μ : SigmaValuation X} [IsFiniteValuation μ] {ν : SigmaValuation Y}
  (fit : IsFitted X)

theorem Experiment.expect_density (D : Experiment μ ν) [IsFiniteValuation ν] (E : Y) :
    expect fit D.observe D.marginal (event ν E) = D.density E :=
  SignedLayer.ext fun U => by rw [expect_on, integralOn_event, D.density_on]

namespace Kernel
variable [IsFiniteValuation ν] (b : X →σ Y) (hm : ∀ U, ν (b U) = μ U)

def prob (E : Y) := price fit (expect fit b hm (event ν E))

theorem observed (U : X) : prob fit b hm (b U) = price fit (event μ U) := by
  rw [prob, expect_observed]

theorem empty : prob fit b hm ⊥ = 0 := by
  rw [← b.map_bot, observed]
  have c : IsCompl (embed μ fit ⊥) ⊤ := by rw [SigmaFrameHom.map_bot]; exact isCompl_bot_top
  refine (Version.unique fit (faithful μ fit) (price_spec fit _) (event_version _ _ _ c)).trans ?_
  rw [← Clopen.χ_bot]
  exact congrArg Clopen.χ (Clopen.ext (embed μ fit).map_bot)

theorem full : prob fit b hm ⊤ = 1 := by
  rw [← b.map_top, observed]
  have c : IsCompl (embed μ fit ⊤) ⊥ := by rw [SigmaFrameHom.map_top]; exact isCompl_top_bot
  refine (Version.unique fit (faithful μ fit) (price_spec fit _) (event_version _ _ _ c)).trans ?_
  rw [← Clopen.χ_top]
  exact congrArg Clopen.χ (Clopen.ext (embed μ fit).map_top)

theorem modular (E F : Y) :
    prob fit b hm E + prob fit b hm F = prob fit b hm (E ⊔ F) + prob fit b hm (E ⊓ F) := by
  have eq : event ν E + event ν F = event ν (E ⊔ F) + event ν (E ⊓ F) := by
    apply SignedLayer.ext
    intro V
    simp only [integralOn_add, integralOn_event]
    rw [inf_sup_right, inf_inf_distrib_right E F V,
      ← ENNReal.toReal_add (ν.measure_ne_top _) (ν.measure_ne_top _), ν.modular,
      ENNReal.toReal_add (ν.measure_ne_top _) (ν.measure_ne_top _)]
  unfold prob
  rw [← price_add, ← price_add, ← map_add, ← map_add, eq]

theorem mono {E F : Y} (le : E ≤ F) : C.AnLE' (prob fit b hm E) (prob fit b hm F) := by
  apply price_mono
  apply expect_mono
  intro U V h
  have e (W) : (event ν F - event ν E).integralOn W =
      (ν.restrictClosed E (F ⊓ W)).toReal := by
    rw [← integralOnL_apply, map_sub, integralOnL_apply, integralOnL_apply, integralOn_event,
      integralOn_event, restrictClosed_apply, ENNReal.toReal_sub_of_le (ν.mono inf_le_right)
        (ν.measure_ne_top _), ← inf_assoc, inf_eq_left.mpr le]
  rw [e, e]
  exact ENNReal.toReal_mono (ne_top_of_le_ne_top (ν.measure_ne_top _)
    (ν.restrictClosed_le _ _)) ((ν.restrictClosed E).mono (inf_le_inf_left F h))

theorem bounds (E : Y) : C.AnLE' 0 (prob fit b hm E) ∧ C.AnLE' (prob fit b hm E) 1 := by
  rw [← empty fit b hm, ← full fit b hm]
  exact ⟨mono fit b hm bot_le, mono fit b hm le_top⟩

def chance (E : Y) : NonnegFunction (Hull μ fit) :=
  ⟨prob fit b hm E, (bounds fit b hm E).1⟩

theorem calibrate (E : Y) (U : X) :
    ((chance fit b hm E).toLower •ₗ mass μ fit) (embed μ fit U) = ν (E ⊓ b U) := by
  obtain ⟨fin, eq⟩ := (price_spec fit (expect fit b hm (event ν E))).nonnegative_on
    (F := chance fit b hm E) U
  rw [expect_on, integralOn_event] at eq
  exact (ENNReal.toReal_eq_toReal_iff' fin (ν.measure_ne_top _)).mp eq

theorem total (E : Y) : (∫ₗ (chance fit b hm E).toLower ∂(mass μ fit)) = ν E := by
  simpa only [SigmaFrameHom.map_top, layerValuation_top, inf_top_eq] using calibrate fit b hm E ⊤

def law : ReportKernel Y (Hull μ fit) where
  val E := (chance fit b hm E).toLower
  empty := by
    have eq : chance fit b hm ⊥ = 0 := NonnegFunction.ext (empty fit b hm)
    rw [eq, NonnegFunction.toLower_zero]
  full := by
    have eq : chance fit b hm ⊤ = NonnegFunction.char ⊤ :=
      NonnegFunction.ext ((full fit b hm).trans Clopen.χ_top.symm)
    rw [eq, NonnegFunction.toLower_char]
    rfl
  mono := fun _ _ le => (mono fit b hm le).1
  modular E F := by
    rw [← NonnegFunction.toLower_add, ← NonnegFunction.toLower_add]
    exact congrArg NonnegFunction.toLower (NonnegFunction.ext (modular fit b hm E F))
  increasing E he := by
    symm
    have m : Monotone (fun n => (chance fit b hm (E n)).toLower) :=
      fun _ _ h => (mono fit b hm (he h)).1
    apply eq_of_le_of_integral (faithful μ fit)
      (supSeq_le fun n => (mono fit b hm (le_σSup E n)).1) ((total fit b hm _).trans_ne
        (ν.measure_ne_top _))
    rw [layerIntegral_supSeq _ m, total, ν.σcontinuous he]
    exact iSup_congr fun n => total fit b hm (E n)

theorem calibrated : (law fit b hm).Calibrated b ν (embed μ fit) (mass μ fit) :=
  calibrate fit b hm

theorem increasing_cut {E : ℕ → Y} (he : Monotone E) (q : ℚ) :
    prob fit b hm (σSup E) (upperRay q) = σSup fun n => prob fit b hm (E n) (upperRay q) :=
  congrArg (fun f : 𝓛₊ _ => f.above q) ((law fit b hm).increasing _ he)

end Kernel
end
end LocaleLean.Integration.Conditioning
