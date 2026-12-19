/-
Copyright (c) 2026 LocaleLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LocaleLean contributors
-/
import LocaleLean.Integration.ConditioningIteration

/-! # Null sublocales and continuous prices

A sublocale has outer mass zero exactly when an integrable lower payoff
exceeds every finite threshold there. On a fitted base with finite mass
a single continuous real price can then make the inverse image empty.
-/

open scoped LocaleIntegral ENNReal
open SigmaValuation SigmaCompleteLattice SigmaSublocale
open LocaleLean LocaleLean.Integration LocaleLean.LowerFunction
namespace LocaleLean.Integration.Conditioning
noncomputable section
variable {X : Type*} [SigmaFrame X] (μ : SigmaValuation X)

/-- Cover the null region at summable cost. At stage n pay n+1 on the cover. -/
theorem null_iff_infinite {Z : SigmaSublocale X} :
    μ.outerSub Z = 0 ↔
      ∃ f : 𝓛₊ X, (∫ₗ f ∂μ) ≠ ⊤ ∧ Z ≤ infiniteLocus f := by
  constructor
  · intro hz
    let c := fun n : ℕ => (n : ℚ) + 1
    let w := fun n : ℕ => ENNReal.ofReal (c n : ℝ)
    let r := (2⁻¹ : ℝ≥0∞)
    have rp : r ≠ 0 := ENNReal.inv_ne_zero.mpr (by simp)
    have wp (n) : 0 < w n := by unfold w c; positivity
    have small (n : ℕ) : ∃ U, Z ≤ openSub U ∧ μ U * w n ≤ r ^ n := by
      have e : μ.outerSub Z < r ^ n / w n := by
        rw [hz]
        exact ENNReal.div_pos (pow_ne_zero n rp) ENNReal.ofReal_ne_top
      obtain ⟨U, hu⟩ := iInf_lt_iff.mp e
      obtain ⟨le, lt⟩ := iInf_lt_iff.mp hu
      exact ⟨U, le, (ENNReal.le_div_iff_mul_le (.inl (wp n).ne')
        (.inl ENNReal.ofReal_ne_top)).mp lt.le⟩
    choose U sub cost using small
    let g := fun n => LowerFunction.step (c n) (U n)
    let S := fun n => ∑ i ∈ Finset.range n, g i
    refine ⟨supSeq S, ?_, SigmaSublocale.le_iInf _ _ fun n => ?_⟩
    · unfold S
      rw [layerIntegral_supSeq_sum]
      have rt : r < 1 := ENNReal.inv_lt_one.mpr (by norm_num)
      have fin : (∑' n : ℕ, r ^ n) ≠ ⊤ := by
        rw [ENNReal.tsum_geometric]
        exact ENNReal.inv_ne_top.mpr (tsub_pos_of_lt rt).ne'
      apply ne_top_of_le_ne_top fin
      apply tsum_le_tsum
      intro n
      change (∫ₗ LowerFunction.step (c n) (U n) ∂μ) ≤ r ^ n
      rw [layerIntegral_step, mul_comm]
      exact cost n
    · have le : g n ≤ supSeq S := by
        refine le_trans ?_ (le_supSeq S (n+1))
        unfold S
        rw [Finset.sum_range_succ, add_comm]
        exact LowerFunction.le_add_self _ _
      refine (sub n).trans (openSub_mono (le_trans ?_ (le n)))
      simp [g, step_above, c, not_lt.mpr (Nat.cast_nonneg n : (0 : ℚ) ≤ n)]
  · rintro ⟨f, hf, sub⟩
    exact le_zero_iff.mp ((μ.outerSub_mono sub).trans (outerSub_infiniteLocus μ hf).le)

/-- An open cover can be used piecewise even for a sublocale which
need not itself be open or complemented. -/
theorem pullback_eq_bot_of_cover {Y : Type*} [SigmaFrame Y] (b : X →σ Y)
    {Z : SigmaSublocale X} {U : ℕ → X} {V : ℕ → Y} (cover : σSup V = ⊤)
    (inside : ∀ n, Z ≤ openSub (U n)) (miss : ∀ n, b (U n) ⊓ V n = ⊥) :
    SigmaSublocale.pullback b Z = ⊥ := by
  let D := SigmaSublocale.pullback b Z
  suffices D ⊓ openSub (σSup V) ≤ ⊥ by
    rw [cover, openSub_top, inf_top_eq] at this
    exact bot_unique this
  rw [inf_openSub_σSup]
  apply SigmaSublocale.iSup_le
  intro n
  have sub : D ≤ openSub (b (U n)) := by
    rw [← pullback_openSub]
    exact pullback_mono b (inside n)
  refine (inf_le_inf_right _ sub).trans ?_
  rw [← openSub_inf, miss n, openSub_bot]

variable [IsFiniteValuation μ] (fit : IsFitted X)

/-- Making an integrable lower payoff a continuous real gives an open
cover by bounded regions. Its old infinite locus now pulls back to bottom. -/
theorem remove_infinite (f : 𝓛₊ X) (hf : (∫ₗ f ∂μ) ≠ ⊤) :
    let p : IntegrablePair μ := ⟨f, 0, hf, by simp⟩
    SigmaSublocale.pullback (base fit (fun _ : Unit => SignedLayer.mk p))
      (infiniteLocus f) = ⊥ := by
  intro p
  let s := fun _ : Unit => SignedLayer.mk p
  let b := base fit s
  let q := p.pullback b (law_base fit s)
  have rep := (readout_version fit s ()).represents fit (law_faithful fit s) p rfl
  have sep := q.separated_of_rep (law_faithful fit s)
    (by simp [q, IntegrablePair.pullback, p]) rep
  obtain ⟨V, cover, bound⟩ := locallyBounded_of_separated (law_faithful fit s) q.pos_fin sep
  exact pullback_eq_bot_of_cover b (U := fun n => f.above n) cover
    (SigmaSublocale.iInf_le _) bound

/-- The price is allowed to depend on the exceptional sublocale. -/
theorem null_iff_one_price (Z : SigmaSublocale X) :
    μ.outerSub Z = 0 ↔ ∃ s : Unit → L¹ₗ μ, SigmaSublocale.pullback (base fit s) Z = ⊥ := by
  constructor
  · intro hz
    obtain ⟨f, hf, sub⟩ := (null_iff_infinite μ).mp hz
    refine ⟨fun _ => SignedLayer.mk ⟨f, 0, hf, by simp⟩, bot_unique ?_⟩
    exact (pullback_mono _ sub).trans (remove_infinite μ fit f hf).le
  · rintro ⟨s, e⟩
    rw [← outer_pullback fit (fitted fit s) (base fit s) (law_base fit s) Z,
      e, SigmaValuation.outerSub_bot]

end
end LocaleLean.Integration.Conditioning
