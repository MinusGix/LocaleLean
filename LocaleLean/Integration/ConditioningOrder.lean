/-
Copyright (c) 2026 LocaleLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LocaleLean contributors
-/
import LocaleLean.Integration.ContinuousConditioning
import LocaleLean.Integration.ClosedDensity

/-! # Turning inequalities of integral increments into continuous inequalities -/

open scoped LocaleIntegral ENNReal
namespace LocaleLean.Integration.Conditioning
open SigmaValuation Reals LowerFunction
open SigmaSublocale (IsFitted)
noncomputable section
universe u v
variable {X Y : Type u} [SigmaFrame X] [SigmaFrame Y]
  {μ : SigmaValuation X} {ν : SigmaValuation Y}

theorem Version.add {h : X →σ Y} {hm : ∀ U, ν (h U) = μ U}
    {s t : L¹ₗ μ} {F G : C Y} (a : Version h hm s F) (b : Version h hm t G) :
    Version h hm (s + t) (F + G) := by
  obtain ⟨p, rfl, f, ef⟩ := a
  obtain ⟨q, rfl, g, eg⟩ := b
  refine ⟨p.add q, rfl, f.add g, ?_⟩
  rw [f.parts_add g, ef, eg]
  change SignedLayer.mk ((p.pullback h hm).add (q.pullback h hm)) = _
  apply congrArg SignedLayer.mk
  apply IntegrablePair.ext <;> simp [IntegrablePair.pullback, IntegrablePair.add]

variable [IsFiniteValuation μ] (fit : IsFitted X)

theorem price_add (s t : L¹ₗ μ) : price fit (s + t) = price fit s + price fit t :=
  Version.unique fit (faithful μ fit) (price_spec fit _) ((price_spec fit s).add (price_spec fit t))

include fit in
theorem price_nonneg (hμ : Random.IsFaithful μ) (s : L¹ₗ μ) (hs : Monotone s.integralOn) :
    C.AnLE' 0 (price fit s) := by
  induction s using Quotient.inductionOn with
  | _ p =>
    have le : p.neg ≤ p.pos := by
      apply le_of_layerValuation_increments μ hμ p.neg_fin p.pos_fin
      intro U V h
      rw [← ENNReal.toReal_le_toReal
        (ENNReal.add_ne_top.mpr ⟨p.neg_fin_on V, p.pos_fin_on U⟩)
        (ENNReal.add_ne_top.mpr ⟨p.pos_fin_on V, p.neg_fin_on U⟩),
        ENNReal.toReal_add (p.neg_fin_on V) (p.pos_fin_on U),
        ENNReal.toReal_add (p.pos_fin_on V) (p.neg_fin_on U)]
      have e : p.integralOn U ≤ p.integralOn V := hs h
      unfold IntegrablePair.integralOn at e
      linarith
    let q := p.pullback _ (mass_embed μ fit)
    have le' : q.neg ≤ q.pos := fun t => (embed μ fit).monotone (le t)
    obtain ⟨F, hf⟩ := (exists_toLower_iff_separated (faithful μ fit) q.pos_fin).mpr
      (separated fit p.pos)
    obtain ⟨G, hg⟩ := (exists_toLower_iff_separated (faithful μ fit) q.neg_fin).mpr
      (separated fit p.neg)
    have r : Version (embed μ fit) (mass_embed μ fit) (SignedLayer.mk p) (F.toC - G.toC) :=
      ⟨p, rfl, q.represents_sub F G hf hg⟩
    change C.AnLE' 0 (price fit (SignedLayer.mk p))
    rw [Version.unique fit (faithful μ fit) (price_spec fit _) r]
    have ord : C.AnLE' G.toC F.toC :=
      NonnegFunction.le_iff.mp (NonnegFunction.toLower_le_iff.mp (by rw [hg, hf]; exact le'))
    have hh := ord.sub (C.AnLE'.rfl G.toC)
    change C.AnLE' (G.toC - G.toC) (F.toC - G.toC) at hh
    rwa [sub_self] at hh

theorem price_le (hμ : Random.IsFaithful μ) (s t : L¹ₗ μ)
    (hs : Monotone (t - s).integralOn) : C.AnLE' (price fit s) (price fit t) := by
  have a := (price_nonneg fit hμ _ hs).add_right (price fit s)
  change C.AnLE' (0 + price fit s) (price fit (t - s) + price fit s) at a
  rwa [zero_add, ← price_add, sub_add_cancel] at a

variable {ι : Type v} (s : ι → L¹ₗ μ)

theorem readout_le (hμ : Random.IsFaithful μ) (i j : ι)
    (hs : Monotone (s j - s i).integralOn) :
    C.AnLE' (readout fit s i) (readout fit s j) := by
  have a := price_le fit hμ _ _ hs
  exact ⟨fun q => a.1 q, fun q => a.2 q⟩

/-- Faithfulness makes the integral strictly increasing on comparable finite lower functions. -/
theorem eq_of_le_of_integral (hμ : Random.IsFaithful μ) {f g : 𝓛₊ X} (le : f ≤ g)
    (fin : (∫ₗ g ∂μ) ≠ ⊤) (he : (∫ₗ f ∂μ) = ∫ₗ g ∂μ) : f = g := by
  apply eq_of_layerValuation_eq μ hμ (he.trans_ne fin)
  apply SigmaValuation.ext
  intro U
  have split (k : 𝓛₊ X) :
      (∫ₗ k ∂(μ.restrictClosed U)) + (k •ₗ μ) U = ∫ₗ k ∂μ := by
    rw [layerValuation_apply, layerIntegral, layerIntegral, ← Horizontal.area_add
      (show Antitone (fun q => μ.restrictClosed U (k.above q)) from
        fun _ _ h => (μ.restrictClosed U).mono (k.antitone h))
      (show Antitone (fun q => μ.restrict U (k.above q)) from
        fun _ _ h => (μ.restrict U).mono (k.antitone h))]
    simp only [restrict_apply, restrictClosed_add, layerIntegral]
  have nf : (∫ₗ f ∂(μ.restrictClosed U)) ≠ ⊤ :=
    (ENNReal.add_ne_top.mp ((split f).trans_ne (he.trans_ne fin))).1
  apply le_antisymm (layerIntegral_mono (μ.restrict U) le)
  apply (ENNReal.add_le_add_iff_left nf).mp
  exact (add_le_add_left (layerIntegral_mono (μ.restrictClosed U) le) _).trans
    ((split g).trans (he.symm.trans (split f).symm)).le

end
end LocaleLean.Integration.Conditioning
