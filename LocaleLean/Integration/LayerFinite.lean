/-
Copyright (c) 2026 LocaleLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LocaleLean contributors
-/
import LocaleLean.Integration.LayerDensity
import LocaleLean.Measure.RandomQuotient

/-! # Finite integrals and the random quotient

The tests for arbitrarily large values have vanishing mass. Their meet
as open sublocales is null. In a faithful valuation the complementary
closed sublocales jointly detect equality of opens.
-/

open scoped LocaleIntegral ENNReal
namespace LocaleLean.Integration
open LowerFunction SigmaValuation
noncomputable section
universe u
variable {X Y : Type u} [SigmaFrame X] [SigmaFrame Y]
open SigmaSublocale

variable (μ : SigmaValuation X)

/-- A pointfree Markov bound. -/
theorem layerIntegral_markov (f : 𝓛₊ X) (q : ℚ) :
    ENNReal.ofReal (q : ℝ) * μ (f.above q) ≤ ∫ₗ f ∂μ := by
  rw [← layerIntegral_step]
  apply layerIntegral_mono
  intro r
  rw [step_above]
  split
  next h => rw [f.negative _ h]
  split
  next h => exact f.antitone h.le
  · exact bot_le

/-- No positive mass fits under every integer tail. -/
theorem zero_of_le_tails {f : 𝓛₊ X} (hf : (∫ₗ f ∂μ) ≠ ⊤) {m : ℝ≥0∞}
    (h : ∀ n : ℕ, m ≤ μ (f.above n)) : m = 0 := by
  by_contra hn
  have e : (⨆ n : ℕ, (n : ℝ≥0∞)) * m ≤ ∫ₗ f ∂μ := by
    rw [ENNReal.iSup_mul]
    apply _root_.iSup_le
    intro n
    have hm := layerIntegral_markov μ f n
    rw [Rat.cast_natCast, ENNReal.ofReal_natCast] at hm
    exact (mul_le_mul_right (h n) _).trans hm
  rw [ENNReal.iSup_natCast, ENNReal.top_mul hn] at e
  exact hf (top_unique e)

/-- The sublocale on which every finite threshold is exceeded. -/
def infiniteLocus (f : 𝓛₊ X) : SigmaSublocale X :=
  SigmaSublocale.iInf fun n => openSub (f.above n)

theorem outerSub_infiniteLocus {f : 𝓛₊ X} (hf : (∫ₗ f ∂μ) ≠ ⊤) :
    μ.outerSub (infiniteLocus f) = 0 :=
  zero_of_le_tails μ hf fun n =>
    μ.outerSub_le_of_le (SigmaSublocale.iInf_le (fun i => openSub (f.above i)) n)

/-- The patch where the value is bounded by n. -/
def boundedPatch (f : 𝓛₊ X) (n : ℕ) : SigmaSublocale X := closedSub (f.above n)

theorem boundedPatch_mono (f : 𝓛₊ X) : Monotone (boundedPatch f) :=
  fun _ _ h => closedSub_anti (f.antitone (by exact_mod_cast h))

theorem boundedPatch_bound (f : 𝓛₊ X) (n : ℕ) :
    f.pullback (Quotient.mkHom (boundedPatch f n)) ≤ ofRat n := by
  intro q
  rw [pullback_above, ofRat, step_above]
  split
  · exact le_top
  split
  · exact le_top
  next h =>
    rw [← (Quotient.mkHom (boundedPatch f n)).map_bot]
    apply SigmaSublocale.Quotient.mk_le_mk.mpr
    change (f.above q ⊓ ⊥) ⊔ f.above n = f.above q ⊔ f.above n
    rw [inf_bot_eq, bot_sup_eq, sup_eq_right.mpr (f.antitone (le_of_not_gt h))]


/-- Where the valuation is faithful, bounded patches jointly detect equality.
This is a join of sublocales, with no claim that the patches are open. -/
theorem boundedPatch_cover (hμ : Random.IsFaithful μ) {f : 𝓛₊ X}
    (hf : (∫ₗ f ∂μ) ≠ ⊤) : SigmaSublocale.iSup (boundedPatch f) = ⊤ := by
  have aux (a b : X) (h : ∀ n : ℕ, a ⊔ f.above n = b ⊔ f.above n) : a ≤ b := by
    have hz : μ (a ⊔ b) - μ b = 0 := by
      apply zero_of_le_tails μ hf
      intro n
      rw [tsub_le_iff_left]
      have he : a ≤ b ⊔ f.above n := (h n) ▸ (le_sup_left : a ≤ a ⊔ f.above n)
      exact (μ.mono (sup_le he le_sup_left)).trans (μ.map_sup _ _)
    have heq := hμ b (a ⊔ b) le_sup_right
      (le_antisymm (μ.mono le_sup_right) (tsub_eq_zero_iff_le.mp hz))
    exact le_sup_left.trans heq.ge
  apply top_unique
  intro a b hab
  change ∀ n : ℕ, a ⊔ f.above n = b ⊔ f.above n at hab
  exact le_antisymm (aux a b hab) (aux b a fun n => (hab n).symm)

variable [IsFiniteValuation μ]

/-- Pullback to the random quotient supplies the faithful setting. -/
theorem random_boundedPatch_cover (fit : IsFitted X) {f : 𝓛₊ X}
    (hf : (∫ₗ f ∂μ) ≠ ⊤) :
    SigmaSublocale.iSup (boundedPatch (f.pullback (Quotient.mkHom (Random.ran μ)))) = ⊤ := by
  apply boundedPatch_cover _ (Random.quotientValuation_faithful μ fit)
  rwa [layerIntegral_pullback μ _ _ (Random.quotientValuation_mkHom μ fit)]


open Horizontal

omit [IsFiniteValuation μ] in
private theorem area_plus (f : 𝓛₊ X) (U : X) (c : ℚ) (m : ℝ≥0∞) :
    area (fun q => μ (U ⊓ f.above q) + if q < c then m else 0) =
      (f •ₗ μ) U + ENNReal.ofReal (c : ℝ) * m := by
  have ha : Antitone (fun q => μ (U ⊓ f.above q)) :=
    fun _ _ h => μ.mono (inf_le_inf_left _ (f.antitone h))
  have hb : Antitone (fun q => if q < c then m else 0) := by
    intro p q hpq
    dsimp only
    split
    next h => rw [ite_eq_left (hpq.trans_lt h)]
    · exact bot_le
  rw [area_add ha hb, area_rectangle (c := c) (m := m)
    (w := fun q => if q < c then m else 0) (fun _ _ => rfl)]
  rfl

/-- On a faithful finite valuation, comparison of integral increments
orders integrable lower functions. Compare the mass lost from A when cutting it down to C.
For f it costs at least r per unit. For g it costs at most q, with q < r. -/
theorem le_of_layerValuation_increments (hμ : Random.IsFaithful μ) {f g : 𝓛₊ X}
    (hf : (∫ₗ f ∂μ) ≠ ⊤) (hg : (∫ₗ g ∂μ) ≠ ⊤)
    (e : ∀ C A, C ≤ A → (f •ₗ μ) A + (g •ₗ μ) C ≤ (g •ₗ μ) A + (f •ₗ μ) C) :
    f ≤ g := by
  intro q
  by_cases hq : q < 0
  · rw [g.negative q hq]; exact le_top
  rw [f.rounded]
  apply higher_le
  intro r hr
  let A := f.above r
  let C := A ⊓ g.above q
  let d := μ A - μ C
  have hCA : C ≤ A := inf_le_left
  have low : (f •ₗ μ) C + ENNReal.ofReal (r : ℝ) * d ≤ (f •ₗ μ) A := by
    rw [← area_plus]
    apply area_mono
    intro s
    change μ (C ⊓ f.above s) + (if s < r then d else 0) ≤ μ (A ⊓ f.above s)
    split
    next hs =>
      have h : A ≤ f.above s := f.antitone hs.le
      rw [inf_eq_left.mpr (hCA.trans h), inf_eq_left.mpr h]
      exact (add_tsub_cancel_of_le (μ.mono hCA)).le
    · rw [add_zero]; exact μ.mono (inf_le_inf_right _ hCA)
  have upper : (g •ₗ μ) A ≤ (g •ₗ μ) C + ENNReal.ofReal (q : ℝ) * d := by
    rw [← area_plus]
    apply area_mono
    intro s
    change μ (A ⊓ g.above s) ≤ μ (C ⊓ g.above s) + (if s < q then d else 0)
    split
    · exact tsub_le_iff_left.mp (μ.modular_sub_left hCA (μ.measure_lt_top _))
    next hs =>
      rw [add_zero]
      exact μ.mono (le_inf (le_inf inf_le_left (inf_le_right.trans
        (g.antitone (le_of_not_gt hs)))) inf_le_right)
  have gc : (g •ₗ μ) C ≠ ⊤ :=
    ne_top_of_le_ne_top (by rwa [layerValuation_top]) ((g •ₗ μ).le_map_top C)
  have bound := (e C A hCA).trans (add_le_add_left upper _)
  rw [add_comm ((g •ₗ μ) C), add_assoc, add_comm ((g •ₗ μ) C), ← add_assoc,
    ENNReal.add_le_add_iff_right gc] at bound
  have fin : (f •ₗ μ) C ≠ ⊤ :=
    ne_top_of_le_ne_top (by rwa [layerValuation_top]) ((f •ₗ μ).le_map_top C)
  have gap := (ENNReal.add_le_add_iff_left fin).mp (low.trans (bound.trans (add_comm _ _).le))
  have hd : d = 0 := by
    by_contra hn
    have le := (ENNReal.mul_le_mul_iff_left hn
      (ne_top_of_le_ne_top (μ.measure_ne_top A) tsub_le_self)).mp gap
    exact (not_le.mpr ((ENNReal.ofReal_lt_ofReal_iff
      (by exact_mod_cast (le_of_not_gt hq).trans_lt hr)).mpr (by exact_mod_cast hr))) le
  exact le_trans (hμ C A hCA
    (le_antisymm (μ.mono hCA) (tsub_eq_zero_iff_le.mp hd))).ge inf_le_right

theorem eq_of_layerValuation_eq (hμ : Random.IsFaithful μ) {f g : 𝓛₊ X}
    (hf : (∫ₗ f ∂μ) ≠ ⊤) (e : f •ₗ μ = g •ₗ μ) : f = g := by
  have hg : (∫ₗ g ∂μ) ≠ ⊤ := by rwa [← layerValuation_top, ← e, layerValuation_top]
  exact le_antisymm (le_of_layerValuation_increments μ hμ hf hg (fun _ _ _ => by rw [e]))
    (le_of_layerValuation_increments μ hμ hg hf (fun _ _ _ => by rw [e]))

/-- Equality of the indefinite integrals is equality of lower functions
after restricting to the random quotient. -/
theorem layerValuation_eq_iff_random (fit : IsFitted X) {f g : 𝓛₊ X}
    (hf : (∫ₗ f ∂μ) ≠ ⊤) :
    f •ₗ μ = g •ₗ μ ↔
      f.pullback (Quotient.mkHom (Random.ran μ)) = g.pullback (Quotient.mkHom (Random.ran μ)) := by
  let π := Quotient.mkHom (Random.ran μ)
  let ν := Random.quotientValuation μ fit
  have hm : ∀ a, ν (π a) = μ a := fun _ => rfl
  constructor
  · intro e
    apply eq_of_layerValuation_eq ν (Random.quotientValuation_faithful μ fit)
    · rwa [layerIntegral_pullback μ ν π hm]
    apply SigmaValuation.ext
    intro U
    induction U using SigmaSublocale.Quotient.inductionOn
    rename_i a
    exact (layerValuation_pullback μ ν π hm f a).trans
      ((DFunLike.congr_fun e a).trans (layerValuation_pullback μ ν π hm g a).symm)
  · intro e
    apply SigmaValuation.ext
    intro a
    rw [← layerValuation_pullback μ ν π hm f, ← layerValuation_pullback μ ν π hm g]
    exact congrArg (fun k => (k •ₗ ν) (π a)) e

end
end LocaleLean.Integration
