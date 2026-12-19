/-
Copyright (c) 2026 LocaleLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LocaleLean contributors
-/
import LocaleLean.LowerReals.Realization
import LocaleLean.Integration.SignedLayerAdd

/-! # Continuous representatives on faithful and random quotients -/

open scoped LocaleIntegral ENNReal
open SigmaCompleteLattice
namespace LocaleLean.Integration
open LowerFunction SigmaValuation Reals SigmaSublocale
noncomputable section
universe u
variable {X : Type u} [SigmaFrame X] {μ : SigmaValuation X}

/-- Integrability and faithfulness turn the separators into a bounded
open cover. The complement of their join has mass below every tail. -/
theorem locallyBounded_of_separated (hμ : Random.IsFaithful μ)
    {f : 𝓛₊ X} (hf : (∫ₗ f ∂μ) ≠ ⊤) (hs : f.SeparatedCuts) : f.LocallyBounded := by
  have aux (n : ℕ) : ∃ V, f.above n ⊓ V = ⊥ ∧ f.above ((n : ℚ) - 1) ⊔ V = ⊤ :=
    hs _ _ (by linarith)
  choose V hd hc using aux
  refine ⟨V, hμ _ _ le_top (le_antisymm (μ.mono le_top) ?_), hd⟩
  rw [← tsub_eq_zero_iff_le]
  apply zero_of_le_tails μ hf
  intro n
  rw [tsub_le_iff_right]
  have h : (⊤ : X) ≤ f.above n ⊔ σSup V := by
    rw [← hc (n + 1)]
    exact sup_le_sup (f.antitone (by push_cast; linarith)) (le_σSup V _)
  exact (μ.mono h).trans (μ.map_sup _ _)

theorem exists_toLower_iff_separated (hμ : Random.IsFaithful μ)
    {f : 𝓛₊ X} (hf : (∫ₗ f ∂μ) ≠ ⊤) :
    (∃ F : NonnegFunction X, F.toLower = f) ↔ f.SeparatedCuts :=
  (exists_toLower_iff f).trans ⟨And.left, fun h => ⟨h, locallyBounded_of_separated hμ hf h⟩⟩

/-- Signed representatives are required to agree on every open. -/
def SignedLayer.Represents (s : SignedLayer μ) (F : C X) : Prop :=
  ∃ h : LayerIntegrable μ F, SignedLayer.mk h.parts = s

theorem SignedLayer.Represents.integral_eq {s : SignedLayer μ} {F : C X}
    (h : s.Represents F) (hf : LayerIntegrable μ F) :
    signedLayerIntegral μ F hf = s.integral := by
  obtain ⟨_, rfl⟩ := h
  rfl

theorem abs_nonnegFunction (F : NonnegFunction X) : NonnegFunction.abs F.toC = F := by
  have hp : C.posPart F.toC = F.toC := C.AnLE'.antisymm
    (C.AnLE'.max_le (C.AnLE'.rfl _) F.nonneg) (C.AnLE'_self_posPart _)
  have hn : C.negPart F.toC = 0 := by
    have h : F.toC = C.posPart F.toC - C.negPart F.toC :=
      C.self_eq_posPart_sub_negPart _
    rwa [hp, eq_comm, sub_eq_self] at h
  apply NonnegFunction.ext
  change C.abs F.toC = F.toC
  rw [C.abs_eq_posPart_add_negPart, hp, hn, ← C.add_def, add_zero]

/-- Subtract the two continuous functions only after recovering both cuts. -/
theorem IntegrablePair.represents_sub (p : IntegrablePair μ) (F G : NonnegFunction X)
    (hp : F.toLower = p.pos) (hn : G.toLower = p.neg) :
    (SignedLayer.mk p).Represents (F.toC - G.toC) := by
  have hf : LayerIntegrable μ F.toC := by
    rw [LayerIntegrable, abs_nonnegFunction, hp]
    exact p.pos_fin
  have hg : LayerIntegrable μ (-G.toC) := by
    have e : NonnegFunction.abs (-G.toC) = G := by
      refine Eq.trans ?_ (abs_nonnegFunction G)
      apply NonnegFunction.ext
      rw [NonnegFunction.toC_abs, NonnegFunction.toC_abs, C.neg_def, C.abs_neg]
    rw [LayerIntegrable, e, hn]
    exact p.neg_fin
  have h : LayerIntegrable μ (F.toC - G.toC) := by
    rw [sub_eq_add_neg]; exact hf.add hg
  refine ⟨h, ?_⟩
  rw [SignedLayer.mk_eq_iff, IntegrablePair.integralOn_eq_iff]
  have he : (NonnegFunction.posPart (F.toC - G.toC)).add G =
      F.add (NonnegFunction.negPart (F.toC - G.toC)) := by
    apply NonnegFunction.ext
    change C.posPart (F.toC - G.toC) + G.toC = F.toC + C.negPart (F.toC - G.toC)
    exact sub_eq_sub_iff_add_eq_add.mp (C.self_eq_posPart_sub_negPart _).symm
  have e := congrArg NonnegFunction.toLower he
  simp only [NonnegFunction.toLower_add, hp, hn] at e
  exact congrArg (fun k => k •ₗ μ) e

theorem IntegrablePair.exists_rep_of_separated (p : IntegrablePair μ)
    (hμ : Random.IsFaithful μ) (hp : p.pos.SeparatedCuts) (hn : p.neg.SeparatedCuts) :
    ∃ F, (SignedLayer.mk p).Represents F := by
  obtain ⟨F, hF⟩ := (exists_toLower_iff_separated hμ p.pos_fin).mpr hp
  obtain ⟨G, hG⟩ := (exists_toLower_iff_separated hμ p.neg_fin).mpr hn
  exact ⟨_, p.represents_sub F G hF hG⟩

/-- Signed cancellation may improve regularity. It suffices to find one
decomposition whose two parts have separated cuts. -/
theorem SignedLayer.exists_rep_iff (s : SignedLayer μ) (hμ : Random.IsFaithful μ) :
    (∃ F, s.Represents F) ↔ ∃ p : IntegrablePair μ, SignedLayer.mk p = s ∧
      p.pos.SeparatedCuts ∧ p.neg.SeparatedCuts := by
  constructor
  · rintro ⟨F, h, he⟩
    exact ⟨h.parts, he, separatedCuts_toLower _, separatedCuts_toLower _⟩
  · rintro ⟨p, rfl, hp, hn⟩
    exact p.exists_rep_of_separated hμ hp hn


/-- A nonnegative class cannot acquire extra continuous representatives
by cancelling two irregular parts. -/
theorem IntegrablePair.separated_of_rep [IsFiniteValuation μ] (p : IntegrablePair μ)
    (hμ : Random.IsFaithful μ) (hn : p.neg = 0)
    {F : C X} (h : (SignedLayer.mk p).Represents F) : p.pos.SeparatedCuts := by
  obtain ⟨hf, he⟩ := h
  rw [SignedLayer.mk_eq_iff, IntegrablePair.integralOn_eq_iff_faithful _ _ hμ, hn, add_zero] at he
  have le : hf.parts.neg ≤ hf.parts.pos := by
    rw [he, add_comm]
    exact LowerFunction.le_add_self _ _
  have hz : hf.parts.neg = 0 := by
    ext q
    have t := congrArg (fun g : C X => g (upperRay q)) (C.min_posPart_negPart F)
    change C.min _ _ (upperRay q) = C.ofReal 0 (upperRay q) at t
    rw [C.min_upperRay] at t
    change hf.parts.pos.above q ⊓ hf.parts.neg.above q = (0 : NonnegFunction X).toLower.above q at t
    rwa [inf_eq_right.mpr (le q), NonnegFunction.toLower_zero] at t
  rw [hz, add_zero] at he
  rw [← he]
  exact separatedCuts_toLower _

theorem IntegrablePair.exists_rep_random [IsFiniteValuation μ] (p : IntegrablePair μ)
    (fit : IsFitted X)
    (hp : (p.pos.pullback (Quotient.mkHom (Random.ran μ))).SeparatedCuts)
    (hn : (p.neg.pullback (Quotient.mkHom (Random.ran μ))).SeparatedCuts) :
    ∃ F, ((SignedLayer.mk p).toRandom fit).Represents F :=
  (p.pullback _ (Random.quotientValuation_mkHom μ fit)).exists_rep_of_separated
    (Random.quotientValuation_faithful μ fit) hp hn

/-- Agreement of signed classes detects equality of continuous representatives
when the base valuation is faithful. -/
theorem SignedLayer.Represents.unique [IsFiniteValuation μ] {s : SignedLayer μ}
    {F G : C X} (hf : s.Represents F) (hg : s.Represents G) (hμ : Random.IsFaithful μ) :
    F = G := by
  obtain ⟨h, eh⟩ := hf
  obtain ⟨k, ek⟩ := hg
  have he := eh.trans ek.symm
  rw [SignedLayer.mk_eq_iff, IntegrablePair.integralOn_eq_iff_faithful _ _ hμ] at he
  have e : (NonnegFunction.posPart F).add (NonnegFunction.negPart G) =
      (NonnegFunction.posPart G).add (NonnegFunction.negPart F) := by
    apply NonnegFunction.lowerEmbedding.injective
    change NonnegFunction.toLower _ = NonnegFunction.toLower _
    rw [NonnegFunction.toLower_add, NonnegFunction.toLower_add]
    exact he
  have eq : C.posPart F + C.negPart G = C.posPart G + C.negPart F :=
    congrArg NonnegFunction.toC e
  exact (C.self_eq_posPart_sub_negPart F).trans
    ((sub_eq_sub_iff_add_eq_add.mpr eq).trans (C.self_eq_posPart_sub_negPart G).symm)

/-- Check the separation condition on the original space using only opens
and their masses. -/
def SeparatedAE (μ : SigmaValuation X) (f : 𝓛₊ X) : Prop :=
  ∀ p q : ℚ, p < q → ∃ V, μ (f.above q ⊓ V) = 0 ∧ μ (f.above p ⊔ V) = μ ⊤

theorem separatedAE_iff [IsFiniteValuation μ] (fit : IsFitted X) (f : 𝓛₊ X) :
    SeparatedAE μ f ↔
      (f.pullback (Quotient.mkHom (Random.ran μ))).SeparatedCuts := by
  let π := Quotient.mkHom (Random.ran μ)
  let ν := Random.quotientValuation μ fit
  have hμ : Random.IsFaithful ν := Random.quotientValuation_faithful μ fit
  constructor
  · intro h p q hpq
    obtain ⟨V, hd, hc⟩ := h p q hpq
    change WellInside (π (f.above q)) (π (f.above p))
    refine ⟨π V, ?_, ?_⟩
    · rw [← π.map_inf]
      exact (Random.quotientValuation_eq_zero_iff μ fit _).mp hd
    · rw [← π.map_sup]
      exact hμ _ _ le_top hc
  · intro h p q hpq
    obtain ⟨W, hd, hc⟩ := h p q hpq
    induction W using SigmaSublocale.Quotient.inductionOn
    rename_i V
    change π (f.above q) ⊓ π V = ⊥ at hd
    change π (f.above p) ⊔ π V = ⊤ at hc
    rw [← π.map_inf] at hd
    rw [← π.map_sup] at hc
    exact ⟨V, (congrArg ν hd).trans ν.map_bot, congrArg ν hc⟩

theorem exists_toLower_random_iff [IsFiniteValuation μ] (fit : IsFitted X) {f : 𝓛₊ X}
    (hf : (∫ₗ f ∂μ) ≠ ⊤) :
    (∃ F : NonnegFunction (Random.ran μ).Quotient,
      F.toLower = f.pullback (Quotient.mkHom (Random.ran μ))) ↔ SeparatedAE μ f := by
  rw [separatedAE_iff fit]
  apply exists_toLower_iff_separated (Random.quotientValuation_faithful μ fit)
  rwa [layerIntegral_pullback μ _ _ (Random.quotientValuation_mkHom μ fit)]

/-- Exact test for an open cover alone. Each exceptional intersection
must be null, and the union of the bounded regions must have full mass. -/
theorem locallyBounded_random_iff [IsFiniteValuation μ] (fit : IsFitted X) (f : 𝓛₊ X) :
    (f.pullback (Quotient.mkHom (Random.ran μ))).LocallyBounded ↔
      ∃ U : ℕ → X, μ (σSup U) = μ ⊤ ∧ ∀ n : ℕ, μ (f.above n ⊓ U n) = 0 := by
  let π := Quotient.mkHom (Random.ran μ)
  let ν := Random.quotientValuation μ fit
  have hμ : Random.IsFaithful ν := Random.quotientValuation_faithful μ fit
  constructor
  · rintro ⟨V, hc, hd⟩
    have ex (i : ℕ) : ∃ a, π a = V i := by
      generalize V i = v
      induction v using SigmaSublocale.Quotient.inductionOn
      exact ⟨_, rfl⟩
    choose U hU using ex
    refine ⟨U, ?_, fun n => ?_⟩
    · change ν (π (σSup U)) = ν ⊤
      rw [π.map_σSup, funext hU, hc]
    · change ν (π (f.above n ⊓ U n)) = 0
      rw [π.map_inf, hU, show π (f.above n) ⊓ V n = ⊥ from hd n, ν.map_bot]
  · rintro ⟨U, hc, hd⟩
    refine ⟨fun n => π (U n), ?_, fun n => ?_⟩
    · rw [← π.map_σSup]
      exact hμ _ _ le_top hc
    · change π (f.above n) ⊓ π (U n) = ⊥
      rw [← π.map_inf]
      exact (Random.quotientValuation_eq_zero_iff μ fit _).mp (hd n)

/-- A source-side sufficient condition with uniqueness for a signed pair.
Cancellation can make the class continuous even if these parts fail it. -/
theorem IntegrablePair.unique_rep_random [IsFiniteValuation μ] (p : IntegrablePair μ)
    (fit : IsFitted X) (hp : SeparatedAE μ p.pos) (hn : SeparatedAE μ p.neg) :
    ∃! F, ((SignedLayer.mk p).toRandom fit).Represents F := by
  obtain ⟨F, h⟩ := p.exists_rep_random fit ((separatedAE_iff fit _).mp hp)
    ((separatedAE_iff fit _).mp hn)
  exact ⟨F, h, fun _ k => k.unique h (Random.quotientValuation_faithful μ fit)⟩

end
end LocaleLean.Integration
