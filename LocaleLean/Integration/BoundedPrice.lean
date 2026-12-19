/-
Copyright (c) 2026 LocaleLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LocaleLean contributors
-/
import LocaleLean.Integration.NullSublocale

/-! # Deciding a decreasing sequence with one bounded price

Give the nth open the height 1 − 1/(n+2). The supremum of these steps
has two distinct strict cuts equal to each open. Separating those cuts
makes the open decidable. If the opens have arbitrarily small mass, their
new complements cover the refined space.
-/

open scoped LocaleIntegral ENNReal
namespace LocaleLean.Integration.Conditioning
open SigmaCompleteLattice SigmaValuation LowerFunction
open SigmaSublocale (IsFitted openSub)
noncomputable section
universe u v
variable {X : Type u} {Y : Type v} [SigmaFrame X] [SigmaFrame Y]

private def level (n : ℕ) : ℚ := 1 - 1 / ((n : ℚ) + 1)

private theorem levels : StrictMono level := by
  intro i j h
  apply sub_lt_sub_left
  exact one_div_lt_one_div_of_lt (by positivity) (by gcongr)

private theorem level_nonneg (n : ℕ) : 0 ≤ level n := by
  simpa [level] using levels.monotone (Nat.zero_le n)

/-- The lower payoff obtained by assigning the successive heights to the opens. -/
def staircase (U : ℕ → X) : 𝓛₊ X := supSeq fun n => LowerFunction.step (level (n + 1)) (U n)

theorem staircase_le_one (U : ℕ → X) : staircase U ≤ 1 := by
  apply supSeq_le
  intro n q
  change (LowerFunction.step _ _).above q ≤ (indicator ⊤).above q
  rw [step_above, indicator_above]
  have h : level (n + 1) < 1 := sub_lt_self _ (by positivity)
  split_ifs <;> first | exact le_top | exact bot_le | linarith

private theorem staircase_cut {U : ℕ → X} (h : Antitone U) (n : ℕ) {r : ℚ}
    (a : level n ≤ r) (b : r < level (n + 1)) : (staircase U).above r = U n := by
  have hr := (level_nonneg n).trans a
  unfold staircase
  rw [supSeq_above]
  apply le_antisymm
  · apply σSup_le
    intro i
    rw [step_above, ite_eq_right hr.not_gt]
    split
    next hi => exact h (by have := levels.lt_iff_lt.mp (a.trans_lt hi); omega)
    · exact bot_le
  · apply le_trans _ (le_σSup _ n)
    simp only [step_above, ite_eq_right hr.not_gt, ite_eq_left b, le_refl]

/-- Conversely, every strict cut of the staircase is decidable as
soon as the members of the sequence are decidable. -/
theorem staircase_cuts {U : ℕ → X} (h : Antitone U) (b : X →σ Y)
    (dec : ∀ n, IsComplemented (b (U n))) (q : ℚ) :
    IsComplemented (b ((staircase U).above q)) := by
  by_cases neg : q < 0
  · rw [(staircase U).negative _ neg, b.map_top]
    exact ⟨⊥, isCompl_top_bot⟩
  by_cases hit : ∃ i, q < level (i+1)
  · let n := Nat.find hit
    have hi : q < level (n+1) := Nat.find_spec hit
    have lo : level n ≤ q := by
      cases e : n with
      | zero => simpa [level] using le_of_not_gt neg
      | succ i =>
        exact le_of_not_gt (Nat.find_min hit (show i < n by omega))
    rw [staircase_cut h n lo hi]
    exact dec n
  have t : (staircase U).above q = ⊥ := by
    apply bot_unique
    apply σSup_le
    intro i
    rw [step_above, ite_eq_right neg, ite_eq_right (fun a => hit ⟨i, a⟩)]
  rw [t, b.map_bot]
  exact ⟨⊤, isCompl_bot_top⟩

variable (μ : SigmaValuation X) [IsFiniteValuation μ] (fit : IsFitted X)

/-- A single signed class with a nonnegative lower representative bounded by one. -/
def boundedPrice (f : 𝓛₊ X) (hf : f ≤ 1) : Unit → L¹ₗ μ :=
  fun _ => SignedLayer.mk ⟨f, 0, ne_top_of_le_ne_top
    (by rw [layerIntegral_one]; exact μ.measure_ne_top _) (layerIntegral_mono μ hf), by simp⟩

theorem staircase_decides {U : ℕ → X} (h : Antitone U) (n : ℕ) :
    IsComplemented (base fit (boundedPrice μ _ (staircase_le_one U)) (U n)) := by
  let s := boundedPrice μ _ (staircase_le_one U)
  let p : IntegrablePair μ := ⟨staircase U, 0, ne_top_of_le_ne_top
    (by rw [layerIntegral_one]; exact μ.measure_ne_top _)
    (layerIntegral_mono μ (staircase_le_one U)), by simp⟩
  let q := p.pullback _ (law_base fit s)
  have rep := (readout_version fit s ()).represents fit (law_faithful fit s) p rfl
  have sep := q.separated_of_rep (law_faithful fit s)
    (by simp [q, IntegrablePair.pullback, p]) rep
  obtain ⟨r, hr, hr'⟩ := exists_between (levels (Nat.lt_succ_self n))
  have c := sep _ _ hr
  change SigmaSublocale.WellInside (base fit s ((staircase U).above r))
    (base fit s ((staircase U).above (level n))) at c
  rw [staircase_cut h n hr.le hr', staircase_cut h n le_rfl (levels (Nat.lt_succ_self n))] at c
  obtain ⟨V, d, t⟩ := c
  exact ⟨V, IsCompl.of_eq d t⟩

/-- Choose nested exception opens when finite intersections preserve the
desired property. The reciprocal bound supplies a concrete error schedule. -/
theorem decreasing_exceptions {P : X → Prop}
    (meet : ∀ A B, P A → P B → P (A ⊓ B))
    (small : ∀ ε : ℝ, 0 < ε → ∃ U, (μ U).toReal < ε ∧ P U) :
    ∃ U : ℕ → X, Antitone U ∧ ∀ n, (μ (U n)).toReal < 1 / (n + 1 : ℝ) ∧ P (U n) := by
  choose W hw good using fun n : ℕ => small (1 / (n + 1 : ℝ)) (by positivity)
  let U : ℕ → X := Nat.rec (W 0) (fun n a => a ⊓ W (n + 1))
  have h (n : ℕ) : U (n + 1) = U n ⊓ W (n + 1) := rfl
  refine ⟨U, antitone_nat_of_succ_le (fun i => (h i).le.trans inf_le_left), fun n => ?_⟩
  have le : U n ≤ W n := by
    cases n with
    | zero => exact le_rfl
    | succ i => rw [h]; exact inf_le_right
  refine ⟨(ENNReal.toReal_mono (μ.measure_ne_top _) (μ.mono le)).trans_lt (hw n), ?_⟩
  clear le
  induction n with
  | zero => exact good 0
  | succ i ih => rw [h]; exact meet _ _ ih (good _)

variable {μ} {ν : SigmaValuation Y} [IsFiniteValuation ν]

/-- Faithfulness turns complements of arbitrarily cheap tests into an
actual cover. This argument needs no nesting. -/
theorem cover_complements (hν : Random.IsFaithful ν) (b : X →σ Y)
    (hm : ∀ A, ν (b A) = μ A) {U : ℕ → X}
    (small : ∀ n, (μ (U n)).toReal < 1 / (n + 1 : ℝ))
    (dec : ∀ n, IsComplemented (b (U n))) :
    ∃ V : ℕ → Y, σSup V = ⊤ ∧ ∀ n, IsCompl (b (U n)) (V n) := by
  choose V hc using dec
  refine ⟨V, hν _ _ le_top (le_antisymm (ν.mono le_top) ?_), hc⟩
  rw [← ENNReal.toReal_le_toReal (ν.measure_ne_top _) (ν.measure_ne_top _)]
  apply le_of_forall_pos_le_add
  intro ε he
  obtain ⟨n, hn⟩ := exists_nat_one_div_lt he
  have eq := ν.map_sup_of_Disjoint (hc n).symm.disjoint
  rw [(hc n).symm.sup_eq_top, hm] at eq
  rw [eq, ENNReal.toReal_add (ν.measure_ne_top _) (μ.measure_ne_top _)]
  exact add_le_add (ENNReal.toReal_mono (ν.measure_ne_top _) (ν.mono (le_σSup V n)))
    ((small n).trans hn).le

/-- A single bounded display gives a cover by clopens. The nth patch
certifies that an old exceptional open of mass below 1/(n + 1) did not occur. -/
theorem bounded_cover {P : X → Prop}
    (meet : ∀ A B, P A → P B → P (A ⊓ B))
    (small : ∀ ε : ℝ, 0 < ε → ∃ U, (μ U).toReal < ε ∧ P U) :
    ∃ (f : 𝓛₊ X) (hf : f ≤ 1) (U : ℕ → X) (V : ℕ → Space fit (boundedPrice μ f hf)),
      Antitone U ∧ Monotone V ∧ σSup V = ⊤ ∧
      ∀ n, IsCompl (base fit (boundedPrice μ f hf) (U n)) (V n) ∧
        (μ (U n)).toReal < 1 / (n + 1 : ℝ) ∧ P (U n) := by
  obtain ⟨U, anti, hu⟩ := decreasing_exceptions μ meet small
  let s := boundedPrice μ _ (staircase_le_one U)
  obtain ⟨V, cover, hc⟩ := cover_complements (law_faithful fit s) _ (law_base fit s)
    (U := U) (fun n => (hu n).1) (staircase_decides μ fit anti)
  exact ⟨_, staircase_le_one U, U, V, anti,
    fun i j h => (hc j).Antitone (hc i) ((base fit s).monotone (anti h)),
    cover, fun n => ⟨hc n, hu n⟩⟩

omit [IsFiniteValuation μ] in
/-- Open neighborhoods witnessing nullity. -/
theorem null_neighborhood {Z : SigmaSublocale X} (hz : μ.outerSub Z = 0)
    (ε : ℝ) (he : 0 < ε) : ∃ U, (μ U).toReal < ε ∧ Z ≤ openSub U := by
  have lt := hz.trans_lt (ENNReal.ofReal_pos.mpr he)
  obtain ⟨U, hu⟩ := iInf_lt_iff.mp lt
  obtain ⟨sub, cost⟩ := iInf_lt_iff.mp hu
  exact ⟨U, ENNReal.toReal_lt_of_lt_ofReal cost, sub⟩

/-- A single bounded price eliminates an entire prescribed sequence of
null sublocales. It may depend on the sequence. -/
theorem null_family_iff_bounded_price (Z : ℕ → SigmaSublocale X) :
    (∀ i, μ.outerSub (Z i) = 0) ↔
      ∃ (f : 𝓛₊ X) (hf : f ≤ 1), ∀ i,
        SigmaSublocale.pullback (base fit (boundedPrice μ f hf)) (Z i) = ⊥ := by
  constructor
  · intro hz
    let P := fun U => ∀ i, Z i ≤ openSub U
    have meet (A B) (ha : P A) (hb : P B) : P (A ⊓ B) := by
      intro i
      rw [SigmaSublocale.openSub_inf]
      exact le_inf (ha i) (hb i)
    have small (ε : ℝ) (he : 0 < ε) : ∃ U, (μ U).toReal < ε ∧ P U := by
      obtain ⟨U, hu, all⟩ := ObservationFiltration.small_union (μ := μ) he
        (fun i V => Z i ≤ openSub V) (fun i => null_neighborhood (hz i))
      refine ⟨U, hu, fun i => ?_⟩
      obtain ⟨V, le, hv⟩ := all i
      exact hv.trans (SigmaSublocale.openSub_mono le)
    obtain ⟨f, hf, U, V, _, _, cover, h⟩ := bounded_cover fit meet small
    exact ⟨f, hf, fun i => pullback_eq_bot_of_cover _ (U := U) cover
      (fun n => (h n).2.2 i) (fun n => (h n).1.inf_eq_bot)⟩
  · rintro ⟨f, hf, h⟩ i
    exact (null_iff_one_price μ fit _).mpr ⟨_, h i⟩

theorem null_iff_bounded_price (Z : SigmaSublocale X) :
    μ.outerSub Z = 0 ↔ ∃ (f : 𝓛₊ X) (hf : f ≤ 1),
      SigmaSublocale.pullback (base fit (boundedPrice μ f hf)) Z = ⊥ := by
  simpa using null_family_iff_bounded_price (μ := μ) fit (fun _ => Z)

/-- A fixed refinement deciding all original opens eliminates exactly the
null sublocales. Unlike Ran, this refinement need not be a quotient of opens. -/
theorem null_iff_full (Z : SigmaSublocale X) :
    μ.outerSub Z = 0 ↔ SigmaSublocale.pullback (step μ fit) Z = ⊥ := by
  constructor
  · intro hz
    choose U small sub using fun n : ℕ => null_neighborhood hz (1 / (n + 1 : ℝ)) (by positivity)
    obtain ⟨V, cover, hc⟩ := cover_complements (law_faithful fit (SignedLayer.event μ))
      (step μ fit) (law_base fit _) small (fun n => step_decides μ fit (U n))
    exact pullback_eq_bot_of_cover _ cover sub (fun n => (hc n).inf_eq_bot)
  · intro e
    rw [← outer_pullback fit (full_fitted μ fit) (step μ fit) (law_base fit _) Z,
      e, SigmaValuation.outerSub_bot]

end
end LocaleLean.Integration.Conditioning
