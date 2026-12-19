/-
Copyright (c) 2026 LocaleLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LocaleLean contributors
-/
import LocaleLean.Integration.ConditionalLaw

/-! # Why the old reports still suffice

A refinement is determining if subvaluations bounded by its law are fixed
by their values on the old tests. This property excludes adding independent
noise. It holds for the entire hull and hence for every generated space.
-/

open scoped LocaleIntegral ENNReal
namespace LocaleLean.Integration.Conditioning
open SigmaValuation Reals LowerFunction
open SigmaSublocale (IsFitted)
noncomputable section
universe u v
variable {X Y Z : Type u} [SigmaFrame X] [SigmaFrame Y] [SigmaFrame Z]
  {μ : SigmaValuation X} {ν : SigmaValuation Y} {ρ : SigmaValuation Z}

def Determining (h : X →σ Y) (ν : SigmaValuation Y) : Prop :=
  ∀ a b : SigmaValuation Y, (∀ V, a V ≤ ν V) → (∀ V, b V ≤ ν V) →
    (∀ U, a (h U) = b (h U)) → a = b

theorem Determining.comp {h : X →σ Y} {k : Y →σ Z} (dh : Determining h ν)
    (dk : Determining k ρ) (km : ∀ V, ρ (k V) = ν V) : Determining (k.comp h) ρ := by
  intro a b ha hb eq
  have e := dh (a.map k) (b.map k) (fun V => (ha _).trans (km V).le)
    (fun V => (hb _).trans (km V).le) eq
  exact dk a b ha hb fun V => DFunLike.congr_fun e V

variable [IsFiniteValuation μ] (fit : IsFitted X) {ι : Type v} (s : ι → L¹ₗ μ)

theorem hull_cover (B : Hull μ fit) {ε : ℝ≥0∞} (he : 0 < ε) :
    ∃ U, B ⊔ embed μ fit U = ⊤ ∧ mass μ fit (B ⊓ embed μ fit U) < ε := by
  induction B using SigmaSublocale.Quotient.inductionOn with
  | _ b =>
    let D := OrderDual.ofDual b
    have ne := ne_top_of_le_ne_top (μ.measure_ne_top _) (μ.outerSub_le_top D)
    have lt := ENNReal.lt_add_right ne he.ne'
    obtain ⟨U, hu⟩ := iInf_lt_iff.mp lt
    obtain ⟨hd, hm⟩ := iInf_lt_iff.mp hu
    let A' : Hull μ fit := SigmaSublocale.Quotient.mk _ b
    have ht : A' ⊔ embed μ fit U = ⊤ := by
      have z : D ⊓ SigmaSublocale.closedSub U = ⊥ := bot_unique
        ((inf_le_inf_right _ (show D ≤ SigmaSublocale.openSub U from hd)).trans
          (SigmaSublocale.openSub_inf_closedSub_eq_bot U).le)
      exact congrArg (fun W => SigmaSublocale.Quotient.mk (Reduction.rel (dualMass μ fit))
        (OrderDual.toDual W)) z
    refine ⟨U, ht, ?_⟩
    have e := (mass μ fit).modular A' (embed μ fit U)
    rw [ht, mass_embed, show mass μ fit ⊤ = μ ⊤ from
      by simpa using mass_embed μ fit ⊤, show mass μ fit A' = μ ⊤ - μ.outerSub D from rfl] at e
    apply (ENNReal.add_lt_add_iff_left (μ.measure_ne_top ⊤)).mp
    rw [← e]
    calc
      _ < μ ⊤ - μ.outerSub D + (μ.outerSub D + ε) :=
        (ENNReal.add_lt_add_iff_left (ne_top_of_le_ne_top (μ.measure_ne_top _) tsub_le_self)).mpr hm
      _ = _ := by rw [← add_assoc, tsub_add_cancel_of_le (μ.outerSub_le_top D)]

/-- Every refined test can be paired with an old report covering the whole
space with it and overlapping it by arbitrarily little mass. -/
theorem approximate_complement (A : Space fit s) {ε : ℝ≥0∞} (he : 0 < ε) :
    ∃ U, A ⊔ base fit s U = ⊤ ∧ law fit s (A ⊓ base fit s U) < ε := by
  obtain ⟨U, ht, hl⟩ := hull_cover fit (incl fit s A) he
  exact ⟨U, incl_injective fit s ht, hl⟩

private theorem determines_of_cover [IsFiniteValuation ν] (h : X →σ Y)
    (cover : ∀ A, ∀ ε : ℝ≥0∞, 0 < ε → ∃ U, A ⊔ h U = ⊤ ∧ ν (A ⊓ h U) < ε) :
    Determining h ν := by
  have aux (a b : SigmaValuation Y) (ha : ∀ V, a V ≤ ν V)
      (eq : ∀ U, a (h U) = b (h U)) (A) : a A ≤ b A := by
    apply ENNReal.le_of_forall_pos_le_add
    intro ε he _
    obtain ⟨U, ht, hl⟩ := cover A ε (by exact_mod_cast he)
    have et := eq ⊤
    rw [h.map_top] at et
    apply (ENNReal.add_le_add_iff_right (ne_top_of_le_ne_top (ν.measure_ne_top _) (ha (h U)))).mp
    rw [a.modular, ht, et, eq, add_right_comm, b.modular, ht, add_assoc]
    exact add_le_add_right ((ha _).trans (hl.le.trans le_add_self)) _
  intro a b ha hb eq
  exact SigmaValuation.ext fun A =>
    le_antisymm (aux a b ha eq A) (aux b a hb (fun U => (eq U).symm) A)

theorem determining : Determining (base fit s) (law fit s) :=
  determines_of_cover _ fun A _ he => approximate_complement fit s A he

theorem hull_determining : Determining (embed μ fit) (mass μ fit) :=
  determines_of_cover _ fun A _ he => hull_cover fit A he

theorem lower_bound_one {F : NonnegFunction X} (hf : C.AnLE' F.toC 1) : F.toLower ≤ 1 := by
  have e : F ≤ NonnegFunction.char ⊤ := by
    rw [NonnegFunction.le_iff, NonnegFunction.toC_char, Clopen.χ_top]
    exact hf
  exact (NonnegFunction.toLower_le_iff.mpr e).trans (NonnegFunction.toLower_char _).le

theorem Determining.unique {h : Y →σ X} (d : Determining h μ) (hμ : Random.IsFaithful μ)
    {f g : 𝓛₊ X} (hf : f ≤ 1) (hg : g ≤ 1)
    (eq : ∀ U, (f •ₗ μ) (h U) = (g •ₗ μ) (h U)) : f = g := by
  have bound {k : 𝓛₊ X} (hk : k ≤ 1) (U : X) : (k •ₗ μ) U ≤ μ U :=
    (layerIntegral_mono (μ.restrict U) hk).trans (by simp)
  apply eq_of_layerValuation_eq μ hμ
  · exact ne_top_of_le_ne_top (by rw [layerIntegral_one]; exact μ.measure_ne_top _)
      (layerIntegral_mono μ hf)
  exact d _ _ (bound hf) (bound hg) eq

private theorem lift_nonneg (h : X →σ Y) (F : NonnegFunction X) :
    C.AnLE' 0 (C.pullback h F.toC) := by
  have a : C.AnLE' (C.pullback h 0) (C.pullback h F.toC) :=
    ⟨fun q => h.monotone (F.nonneg.1 q), fun q => h.monotone (F.nonneg.2 q)⟩
  rwa [show C.pullback h 0 = 0 from C.pullback_ofReal h 0] at a

private theorem lift_eq (h : X →σ Z) (k : Y →σ Z) (F : NonnegFunction X) (G : NonnegFunction Y)
    (e : F.toLower.pullback h = G.toLower.pullback k) :
    C.pullback h F.toC = C.pullback k G.toC := by
  let f : NonnegFunction Z := ⟨_, lift_nonneg h F⟩
  let g : NonnegFunction Z := ⟨_, lift_nonneg k G⟩
  have eq : f.toLower = g.toLower := e
  exact congrArg NonnegFunction.toC (NonnegFunction.lowerEmbedding.injective eq)

namespace Experiment
variable (D : Experiment μ ρ) (hμ : Random.IsFaithful μ)

include hμ in
/-- Calibration on the old report opens determines the whole probability function. -/
theorem unique (E : Z) (F : NonnegFunction (D.Reports fit)) (hf : C.AnLE' F.toC 1)
    (hc : ∀ U, (F.toLower •ₗ law fit D.density) (base fit D.density U) =
      ρ (E ⊓ D.observe U)) : F.toC = D.prob fit E := by
  have e := (determining fit D.density).unique (law_faithful fit _)
    (lower_bound_one hf) (lower_bound_one (F := D.chance fit hμ E) (D.bounds fit hμ E).2)
    (fun U => (hc U).trans (D.calibrate fit hμ E U).symm)
  exact congrArg NonnegFunction.toC (NonnegFunction.lowerEmbedding.injective e)

variable [IsFiniteValuation ν] (fy : IsFitted Y) (hν : Random.IsFaithful ν)
  (h : X →σ Y) (hm : ∀ U, ν (h U) = μ U) (dh : Determining h ν)

include fit hμ fy dh in
theorem version_of_calibrated (E : Z) (F : NonnegFunction Y) (hf : C.AnLE' F.toC 1)
    (hc : ∀ U, (F.toLower •ₗ ν) (h U) = ρ (E ⊓ D.observe U)) :
    Version h hm (D.density E) F.toC := by
  let k := (extend fit fy h hm).comp (incl fit D.density)
  have km (A) : mass ν fy (k A) = law fit D.density A := extend_mass fit fy h hm _
  let j := (embed ν fy).comp h
  have jm (U) : mass ν fy (j U) = μ U := (mass_embed ν fy _).trans (hm U)
  have e (U) : k (base fit D.density U) = j U := extend_embed fit fy h hm U
  let G := D.chance fit hμ E
  have bound {A : Type u} [SigmaFrame A] (b : A →σ Hull ν fy) (g : NonnegFunction A)
      (hg : C.AnLE' g.toC 1) : g.toLower.pullback b ≤ 1 := by
    rw [← pullback_one b]
    exact fun q => b.monotone (lower_bound_one hg q)
  have eq : G.toLower.pullback k = F.toLower.pullback (embed ν fy) := by
    apply (dh.comp (hull_determining fy) (mass_embed ν fy)).unique (faithful ν fy)
      (bound _ G (D.bounds fit hμ E).2) (bound _ F hf)
    intro U
    change (G.toLower.pullback k •ₗ mass ν fy) (j U) =
      (F.toLower.pullback (embed ν fy) •ₗ mass ν fy) (embed ν fy (h U))
    rw [layerValuation_pullback ν _ _ (mass_embed ν fy), hc, ← e,
      layerValuation_pullback _ _ _ km]
    exact D.calibrate fit hμ E U
  have r := (D.version fit E).lift k km j jm e (law_faithful fit _)
  have a : C.pullback k (D.prob fit E) = C.pullback (embed ν fy) F.toC :=
    lift_eq k _ G F eq
  rw [a] at r
  exact Version.reflect _ (mass_embed ν fy) j jm (fun _ => rfl) r

include hμ fy hν hm dh in
/-- The minimality statement only asks for calibrated probabilities, with
no choice of representatives in the hypotheses. -/
theorem factors_of_calibrated (F : Z → NonnegFunction Y)
    (hf : ∀ E, C.AnLE' (F E).toC 1)
    (hc : ∀ E U, ((F E).toLower •ₗ ν) (h U) = ρ (E ⊓ D.observe U)) :
    ∃! k : D.Reports fit →σ Y, (∀ U, k (base fit D.density U) = h U) ∧
      ∀ A, ν (k A) = law fit D.density A :=
  factors fit D.density fy hν h hm (fun E => (F E).toC)
    (fun E => D.version_of_calibrated fit hμ fy h hm dh E (F E) (hf E) (hc E))

include hμ fy hν hm dh in
/-- The unique comparison also preserves each conditional probability. -/
theorem map_prob (k : D.Reports fit →σ Y) (hb : ∀ U, k (base fit D.density U) = h U)
    (hk : ∀ A, ν (k A) = law fit D.density A)
    (E : Z) (F : NonnegFunction Y) (hf : C.AnLE' F.toC 1)
    (hc : ∀ U, (F.toLower •ₗ ν) (h U) = ρ (E ⊓ D.observe U)) :
    C.pullback k (D.prob fit E) = F.toC :=
  Version.unique fit hν ((D.version fit E).lift k hk h hm hb (law_faithful fit _))
    (D.version_of_calibrated fit hμ fy h hm dh E F hf hc)

end Experiment
end
end LocaleLean.Integration.Conditioning
