/-
Copyright (c) 2026 LocaleLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LocaleLean contributors
-/
import LocaleLean.Integration.ConditioningEvent
import LocaleLean.Integration.ConditioningOrder
import LocaleLean.Integration.ValuationDerivative

/-! # A simultaneous continuous conditional law for an observation map

A hidden experiment has opens Z. The observer sees the tests h U, where
U ranges over a fitted, faithfully measured σ-frame X with a generating
filtration. The conditional probability of each open is continuous on one
canonical refinement of X. Increasing continuity is stated on strict
lower cuts. No points of either space are required.
-/

open scoped LocaleIntegral ENNReal
namespace LocaleLean.Integration.Conditioning
open SigmaValuation Reals LowerFunction SigmaCompleteLattice
open SigmaSublocale (IsFitted)
noncomputable section
universe u
variable {X Z : Type u} [SigmaFrame X] [SigmaFrame Z]
  {μ : SigmaValuation X} [IsFiniteValuation μ] {τ : SigmaValuation Z}

/-- The filtration supplies finite reports generating the observation space.
The experiment itself need not be fitted, faithful or countably generated. -/
structure Experiment (μ : SigmaValuation X) (τ : SigmaValuation Z) where
  reports : ObservationFiltration μ
  generates : reports.Generates
  observe : X →σ Z
  marginal : ∀ U, τ (observe U) = μ U

namespace Experiment
variable (D : Experiment μ τ) (fit : IsFitted X) (hμ : Random.IsFaithful μ)

theorem exists_density (E : Z) :
    ∃! s : L¹ₗ μ, ∀ U, s.integralOn U = (τ (E ⊓ D.observe U)).toReal := by
  let v := (τ.restrict E).map D.observe
  have bound (U) : v U ≤ μ U := by
    rw [← D.marginal]
    exact τ.mono inf_le_right
  let : IsFiniteValuation v := ⟨ne_top_of_le_ne_top (μ.measure_ne_top _) (bound _)⟩
  exact D.reports.density_of_dominated v D.generates (K := 1) zero_le_one fun n i => by
    rw [one_mul]
    exact ENNReal.toReal_mono (μ.measure_ne_top _) (bound _)

def density (E : Z) := (D.exists_density E).exists.choose

theorem density_on (E : Z) (U : X) :
    (D.density E).integralOn U = (τ (E ⊓ D.observe U)).toReal :=
  (D.exists_density E).exists.choose_spec U

/-- Changing the sequence of finite reports cannot change the generating family of prices. -/
theorem density_eq (D' : Experiment μ τ) (e : D.observe = D'.observe) :
    D.density = D'.density := by
  funext E
  apply SignedLayer.ext
  intro U
  rw [density_on, density_on, e]

theorem observed (U : X) : D.density (D.observe U) = SignedLayer.event μ U := by
  apply SignedLayer.ext
  intro V
  rw [density_on, ← map_inf, D.marginal, SignedLayer.integralOn_event]

abbrev Reports := Space fit D.density

def prob (E : Z) : C (D.Reports fit) := readout fit D.density E

theorem version (E : Z) :
    Version (base fit D.density) (law_base fit D.density) (D.density E) (D.prob fit E) :=
  readout_version fit D.density E

theorem decides (U : X) : IsCompl (base fit D.density U)
    (D.prob fit (D.observe U) (lowerRay (1/2))) := by
  have r := D.version fit (D.observe U)
  rw [D.observed] at r
  exact event_complement fit (fitted fit _) (law_faithful fit _) _ _ U r

theorem prob_bot : D.prob fit ⊥ = 0 := by
  have a := D.version fit (D.observe ⊥)
  rw [D.observed, D.observe.map_bot] at a
  have c : IsCompl (base fit D.density ⊥) ⊤ := by rw [SigmaFrameHom.map_bot]; exact isCompl_bot_top
  refine (Version.unique fit (law_faithful fit _) a (event_version _ _ _ c)).trans ?_
  rw [← Clopen.χ_bot]
  apply congrArg Clopen.χ
  exact Clopen.ext (base fit D.density).map_bot

theorem prob_top : D.prob fit ⊤ = 1 := by
  have a := D.version fit (D.observe ⊤)
  rw [D.observed, D.observe.map_top] at a
  have c : IsCompl (base fit D.density ⊤) ⊥ := by rw [SigmaFrameHom.map_top]; exact isCompl_top_bot
  refine (Version.unique fit (law_faithful fit _) a (event_version _ _ _ c)).trans ?_
  rw [← Clopen.χ_top]
  apply congrArg Clopen.χ
  exact Clopen.ext (base fit D.density).map_top

include D in
theorem finite : IsFiniteValuation τ := by
  refine ⟨?_⟩
  rw [← D.observe.map_top, D.marginal]
  exact μ.measure_ne_top _

theorem modular (E G : Z) :
    D.prob fit E + D.prob fit G = D.prob fit (E ⊔ G) + D.prob fit (E ⊓ G) := by
  let _ := D.finite
  have e : D.density E + D.density G = D.density (E ⊔ G) + D.density (E ⊓ G) := by
    apply SignedLayer.ext
    intro U
    simp only [SignedLayer.integralOn_add, density_on]
    rw [inf_sup_right, inf_inf_distrib_right E G (D.observe U)]
    rw [← ENNReal.toReal_add (τ.measure_ne_top _) (τ.measure_ne_top _), τ.modular,
      ENNReal.toReal_add (τ.measure_ne_top _) (τ.measure_ne_top _)]
  have r := (D.version fit E).add (D.version fit G)
  rw [e] at r
  exact Version.unique fit (law_faithful fit _) r
    ((D.version fit (E ⊔ G)).add (D.version fit (E ⊓ G)))

include hμ in
theorem mono {E G : Z} (le : E ≤ G) : C.AnLE' (D.prob fit E) (D.prob fit G) := by
  let _ := D.finite
  apply readout_le fit D.density hμ
  intro U V h
  have e (W) : (D.density G - D.density E).integralOn W =
      (τ.restrictClosed E (G ⊓ D.observe W)).toReal := by
    rw [sub_eq_add_neg, SignedLayer.integralOn_add, SignedLayer.integralOn_neg, density_on,
      density_on, restrictClosed_apply, ENNReal.toReal_sub_of_le (τ.mono inf_le_right)
        (τ.measure_ne_top _), ← inf_assoc, inf_eq_left.mpr le, sub_eq_add_neg]
  rw [e, e]
  exact ENNReal.toReal_mono (ne_top_of_le_ne_top (τ.measure_ne_top _)
    (τ.restrictClosed_le _ _)) ((τ.restrictClosed E).mono
      (inf_le_inf_left G (D.observe.monotone h)))

include hμ in
theorem bounds (E : Z) : C.AnLE' 0 (D.prob fit E) ∧ C.AnLE' (D.prob fit E) 1 := by
  rw [← D.prob_bot fit, ← D.prob_top fit]
  exact ⟨D.mono fit hμ bot_le, D.mono fit hμ le_top⟩

def chance (E : Z) : NonnegFunction (D.Reports fit) :=
  ⟨D.prob fit E, (D.bounds fit hμ E).1⟩

theorem chance_fin (E : Z) : (∫ₗ (D.chance fit hμ E).toLower ∂(law fit D.density)) ≠ ⊤ := by
  have a : LayerIntegrable (law fit D.density) (D.chance fit hμ E).toC :=
    readout_integrable fit D.density E
  rwa [LayerIntegrable, abs_nonnegFunction] at a

/-- Integration over any old report recovers its joint mass with the event. -/
theorem calibrate (E : Z) (U : X) :
    ((D.chance fit hμ E).toLower •ₗ law fit D.density) (base fit D.density U) =
      τ (E ⊓ D.observe U) := by
  let _ := D.finite
  let m := law fit D.density
  let K := D.chance fit hμ E
  let p : IntegrablePair m := ⟨K.toLower, 0, D.chance_fin fit hμ E, by simp⟩
  have r := p.represents_sub K 0 rfl NonnegFunction.toLower_zero
  rw [NonnegFunction.toC_zero, sub_zero] at r
  obtain ⟨a, ha⟩ := r
  have eq := (congrFun ((SignedLayer.mk_eq_iff _ _).mp ha) (base fit D.density U)).symm.trans
    (((D.version fit E).integralOn a U).trans (D.density_on E U))
  rw [IntegrablePair.integralOn] at eq
  apply (ENNReal.toReal_eq_toReal_iff'
    (p.pos_fin_on (base fit D.density U)) (τ.measure_ne_top _)).mp
  rwa [show (p.neg •ₗ m) (base fit D.density U) = 0 from layerIntegral_zero _,
    ENNReal.toReal_zero, sub_zero] at eq

theorem total (E : Z) : (∫ₗ (D.chance fit hμ E).toLower ∂(law fit D.density)) = τ E := by
  simpa only [SigmaFrameHom.map_top, layerValuation_top, inf_top_eq] using
    D.calibrate fit hμ E ⊤

/-- Monotone convergence as an equality of lower functions on the refined space. -/
theorem increasing {E : ℕ → Z} (he : Monotone E) :
    supSeq (fun n => (D.chance fit hμ (E n)).toLower) =
      (D.chance fit hμ (σSup E)).toLower := by
  have mono : Monotone (fun n => (D.chance fit hμ (E n)).toLower) :=
    fun _ _ h => (D.mono fit hμ (he h)).1
  apply eq_of_le_of_integral (law_faithful fit _)
    (supSeq_le fun n => (D.mono fit hμ (le_σSup E n)).1) (D.chance_fin fit hμ _)
  rw [layerIntegral_supSeq _ mono, D.total, τ.σcontinuous he]
  exact iSup_congr fun n => D.total fit hμ (E n)

include hμ in
/-- The strict test that the limiting probability exceeds q already
holds at some finite stage, locally. -/
theorem increasing_cut {E : ℕ → Z} (he : Monotone E) (q : ℚ) :
    D.prob fit (σSup E) (upperRay q) = σSup (fun n => D.prob fit (E n) (upperRay q)) :=
  congrArg (fun f : 𝓛₊ _ => f.above q) (D.increasing fit hμ he).symm

/-- The full law already provides a continuous version of every report payoff. -/
theorem realizes_all (s : L¹ₗ μ) :
    ∃! F, Version (base fit D.density) (law_base fit D.density) s F := by
  obtain ⟨F, r⟩ := exists_of_complements _ (law_base fit D.density)
    (fun U => ⟨_, D.decides fit U⟩) (law_faithful fit _) s
  exact ⟨F, r, fun _ t => t.unique fit (law_faithful fit _) r⟩

variable {Y : Type u} [SigmaFrame Y] {ν : SigmaValuation Y} [IsFiniteValuation ν]
  (fy : IsFitted Y) (hν : Random.IsFaithful ν) (h : X →σ Y) (hm : ∀ U, ν (h U) = μ U)

include fy hν hm in
/-- Only the report base and its mass occur on the right-hand side. -/
theorem factors_iff_decides :
    (∃! k : D.Reports fit →σ Y, (∀ U, k (base fit D.density U) = h U) ∧
      ∀ A, ν (k A) = law fit D.density A) ↔ ∀ U, ∃ V, IsCompl (h U) V := by
  constructor
  · rintro ⟨k, ⟨hb, _⟩, _⟩ U
    obtain ⟨hd, ht⟩ := D.decides fit U
    rw [← hb]
    refine ⟨k (D.prob fit (D.observe U) (lowerRay (1/2))), disjoint_iff.mpr ?_,
      codisjoint_iff.mpr ?_⟩
    · rw [← map_inf, hd.eq_bot, k.map_bot]
    · rw [← k.map_sup, ht.eq_top, k.map_top]
  · intro hc
    choose F hf using fun E => exists_of_complements h hm hc hν (D.density E)
    exact factors fit _ fy hν h hm F hf

variable (D' : Experiment μ ν)

omit [IsFiniteValuation ν] in
private theorem compare_exists :
    ∃! k : D.Reports fit →σ D'.Reports fit,
      (∀ U, k (base fit D.density U) = base fit D'.density U) ∧
      ∀ A, law fit D'.density (k A) = law fit D.density A :=
  (D.factors_iff_decides fit (fitted fit _) (law_faithful fit _) _ (law_base fit _)).mpr
    fun U => ⟨_, D'.decides fit U⟩

omit [IsFiniteValuation ν] in
/-- Two hidden experiments with the same measured report base have canonically
isomorphic full refinements, even when their event σ-frames differ. -/
theorem reports_iso :
    ∃ (k : D.Reports fit →σ D'.Reports fit) (l : D'.Reports fit →σ D.Reports fit),
      (∀ U, k (base fit D.density U) = base fit D'.density U) ∧
      (∀ A, law fit D'.density (k A) = law fit D.density A) ∧
      l.comp k = SigmaFrameHom.id ∧ k.comp l = SigmaFrameHom.id := by
  obtain ⟨k, ⟨kb, km⟩, _⟩ := D.compare_exists fit D'
  obtain ⟨l, ⟨lb, lm⟩, _⟩ := D'.compare_exists fit D
  refine ⟨k, l, kb, km, ?_, ?_⟩
  · exact (D.compare_exists fit D).unique
      ⟨fun U => (congrArg l (kb U)).trans (lb U), fun A => (lm _).trans (km A)⟩
      ⟨fun _ => rfl, fun _ => rfl⟩
  · exact (D'.compare_exists fit D').unique
      ⟨fun U => (congrArg k (lb U)).trans (kb U), fun A => (km _).trans (lm A)⟩
      ⟨fun _ => rfl, fun _ => rfl⟩

end Experiment
end
end LocaleLean.Integration.Conditioning
