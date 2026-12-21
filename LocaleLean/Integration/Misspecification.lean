/-
Copyright (c) 2026 LocaleLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LocaleLean contributors
-/

import LocaleLean.Integration.Learning

/-! # Proper learning on a dense class of coin biases

A single rule rounds the empirical frequency into the allowed class. It uses
only the observed prefix. The true bias enters the analysis of the rule and
the construction of a refined observer.
-/

open Filter TopologicalSpace SigmaCompleteLattice SigmaValuation
open scoped ENNReal Topology LocaleIntegral
namespace CantorSpace.Learning
open Frequency LocaleLean.Integration TailLaw Conditioning Random.CommonSupport
noncomputable section

/-- The class meets every nondegenerate interval in [0,1]. -/
def Rich (S : Set InteriorBias) : Prop :=
  ∀ a b : ℝ, 0 ≤ a → b ≤ 1 → a < b → ∃ p ∈ S, a < p.val ∧ p.val < b

theorem rich_punctured (r : InteriorBias) : Rich {p | p ≠ r} := by
  intro a b ha hb h
  obtain ⟨c, ac, cb⟩ := exists_between h
  obtain ⟨d, cd, db⟩ := exists_between cb
  let p : InteriorBias := ⟨c, ha.trans_lt ac, cb.trans_le hb⟩
  let q : InteriorBias := ⟨d, ha.trans_lt (ac.trans cd), db.trans_le hb⟩
  by_cases e : p = r
  · exact ⟨q, (show p < q from cd).ne' ∘ (fun h => h.trans e.symm), ac.trans cd, db⟩
  · exact ⟨p, e, ac, cb⟩

/-- A countable class fixed independently of the generating bias. -/
def rationals : Set InteriorBias := {p | ∃ q : ℚ, (q : ℝ) = p.val}

theorem rich_rationals : Rich rationals := by
  intro a b ha hb h
  obtain ⟨q, aq, qb⟩ := exists_rat_btwn h
  exact ⟨⟨q, ha.trans_lt aq, qb.trans_le hb⟩, ⟨q, rfl⟩, aq, qb⟩

variable {S : Set InteriorBias}

theorem Rich.approx (h : Rich S) {a ε : ℝ} (ha : a ∈ Set.Icc (0 : ℝ) 1) (he : 0 < ε) :
    ∃ p ∈ S, |p.val - a| < ε := by
  have lt : max 0 (a - ε) < min 1 (a + ε) :=
    max_lt (lt_min zero_lt_one (by linarith [ha.1]))
      (lt_min (by linarith [ha.2]) (by linarith))
  obtain ⟨p, hp, lo, hi⟩ := h _ _ (le_max_left _ _) (min_le_left _ _) lt
  exact ⟨p, hp, abs_lt.mpr (by
    constructor <;> linarith [(max_lt_iff.mp lo).2, (lt_min_iff.mp hi).2])⟩

theorem frequency_bounds (n : ℕ) (x : ℕ → Bool) :
    frequency n x ∈ Set.Icc (0 : ℝ) 1 := by
  have b (i : ℕ) : bit (x i) ∈ Set.Icc (0 : ℝ) 1 := by cases x i <;> simp [bit]
  unfold frequency
  constructor
  · exact div_nonneg (Finset.sum_nonneg fun i _ => (b i).1) (Nat.cast_nonneg _)
  · by_cases e : n = 0
    · simp [e]
    apply (div_le_iff₀ (by positivity : (0 : ℝ) < n)).mpr
    simpa using Finset.sum_le_sum (s := Finset.range n) (fun i _ => (b i).2)

/-- The report always belongs to S, even on atypical training histories. -/
structure Learner (S : Set InteriorBias) where
  report : ℕ → (ℕ → Bool) → InteriorBias
  proper : ∀ n x, report n x ∈ S
  prefix_eq : ∀ n x y, (∀ i < n, x i = y i) → report n x = report n y
  tracks : ∀ n x, |(report n x).val - frequency n x| < 1 / (n + 1 : ℝ)

theorem Rich.learner (h : Rich S) : Nonempty (Learner S) := by
  have round (n : ℕ) (a : Set.Icc (0 : ℝ) 1) :
      ∃ p ∈ S, |p.val - a.val| < 1 / (n + 1 : ℝ) := h.approx a.property (by positivity)
  choose f mem acc using round
  refine ⟨fun n x => f n ⟨_, frequency_bounds n x⟩, fun _ _ => mem _ _,
    fun n x y e => ?_, fun _ _ => acc _ _⟩
  apply congrArg (f n)
  apply Subtype.ext
  change frequency n x = frequency n y
  unfold frequency
  exact congrArg (· / (n : ℝ)) (Finset.sum_congr rfl fun i hi =>
    congrArg bit (e i (Finset.mem_range.mp hi)))

def brier (r p : InteriorBias) := r.val * (1 - p.val)^2 + (1 - r.val) * p.val^2

theorem regret (r p : InteriorBias) :
    brier r p = brier r r + (p.val - r.val)^2 := by unfold brier; ring

theorem unattained {r : InteriorBias} (miss : r ∉ S) {p : InteriorBias} (hp : p ∈ S) :
    brier r r < brier r p := by
  have ne : p.val ≠ r.val := fun e => miss (Subtype.ext e ▸ hp)
  rw [regret r p]
  exact lt_add_of_pos_right _ (sq_pos_of_ne_zero (sub_ne_zero.mpr ne))

variable (L : Learner S) (r : InteriorBias)

theorem Learner.consistent :
    ∀ᵐ x ∂streams (toss r), Tendsto (fun n => L.report n x) atTop (𝓝 r) := by
  have a := strong_law (toss r)
  rw [toss_bias] at a
  filter_upwards [a] with x hx
  apply tendsto_subtype_rng.mpr
  apply Metric.tendsto_nhds.mpr
  intro ε he
  filter_upwards [Metric.tendsto_nhds.mp hx _ (half_pos he),
    (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).eventually
      (gt_mem_nhds (half_pos he))] with n hn small
  rw [Real.dist_eq] at hn ⊢
  have step : |(L.report n x).val - frequency n x| < ε / 2 := (L.tracks n x).trans small
  exact abs_lt.mpr (by constructor <;> linarith [abs_lt.mp hn, abs_lt.mp step])

/-- A single event of probability one works for every question, including
questions chosen from an uncountable family. Each has its own deadline. -/
theorem Learner.learns :
    ∀ᵐ x ∂streams (toss r),
      Tendsto (fun n => brier r (L.report n x)) atTop (𝓝 (brier r r)) ∧
      (∀ U t, t < price r U → ∀ᶠ n in atTop, t < price (L.report n x) U) ∧
      (∀ U V, Settles r U V →
        Tendsto (fun n => price (L.report n x) U) atTop (𝓝 (price r U))) ∧
      (∀ ε : ℝ, 0 < ε → ∀ m : ℕ, ∀ᶠ n in atTop, ∀ U V : Streams, Disjoint U V →
        1 - ε / 2 < price r (certified U m) + price r (certified V m) →
        |price (L.report n x) U - price r U| < ε) := by
  filter_upwards [L.consistent r] with x hx
  have c : Continuous (brier r) := by unfold brier; fun_prop
  exact ⟨(c.tendsto r).comp hx, fun U _ ht => hx.eventually (lower r U ht),
    fun _ _ h => h.continuousAt.tendsto.comp hx,
    fun _ he m => hx.eventually (uniform_settlement r he m)⟩

/-- The same alarm defeats every proper rule, on every history. -/
theorem blind_spot (miss : r ∉ S) {δ : ℝ} (hd : 0 < δ) :
    ∃ U, price r U < δ ∧ ∀ L : Learner S, ∀ n x, price (L.report n x) U = 1 := by
  obtain ⟨U, h, high⟩ := exists_alarm r hd
  exact ⟨U, h, fun L n x => high _ (fun e => miss (e ▸ L.proper n x))⟩

/-- Any property of a stage-n report can be observed from n bits. -/
def Learner.says (P : InteriorBias → Prop) (n : ℕ) : Streams :=
  ⟨{x | P (L.report n x)}, isOpen_iff_mem_nhds.mpr fun x hx => by
    let C := (cylinder (Finset.range n) x).elt
    have a : x ∈ C := (mem_cylinder _ _ _).mpr fun _ _ => rfl
    filter_upwards [C.isOpen.mem_nhds a] with y hy
    show P (L.report n y)
    rw [L.prefix_eq n y x fun i hi => (mem_cylinder _ _ _).mp hy i (Finset.mem_range.mpr hi)]
    exact hx⟩

/-- Every original nonempty open admits convergence to any interior bias. -/
theorem Learner.any_limit (W : Streams) (h : W ≠ ⊥) :
    ∃ x ∈ W, Tendsto (fun n => L.report n x) atTop (𝓝 r) := by
  have pos : streams (toss r) (W : Set _) ≠ 0 :=
    fun e => h (full_support _ (toss_support r) W e)
  exact MeasureTheory.Measure.exists_mem_of_measure_ne_zero_of_ae pos
    (MeasureTheory.ae_restrict_of_ae (L.consistent r))

/-- On Ran, every robust property recurs. -/
theorem Learner.recurrent {P : InteriorBias → Prop} (hp : ∀ᶠ p in 𝓝 r, P p) :
    randomFor r ≤ infinitelyOften (L.says P) := by
  apply SigmaSublocale.le_iInf
  intro N
  apply (Random.ran_le_openSub_iff _ opens_isFitted _).mpr
  change streams (toss r) (↑(after (L.says P) N) : Set _) = streams (toss r) Set.univ
  apply MeasureTheory.measure_congr
  filter_upwards [L.consistent r] with x hx
  obtain ⟨n, ok, le⟩ := ((hx.eventually hp).and (eventually_ge_atTop N)).exists
  obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le le
  exact iff_of_true (mem_after.mpr ⟨i, by rw [add_comm]; exact ok⟩) trivial

private theorem reports_after {P : InteriorBias → Prop} (hp : ∀ᶠ p in 𝓝 r, P p) :
    ∃ k, ∀ N, ∀ᶠ n in atTop, ∀ (T : Set InteriorBias) (A : Learner T),
      mistakes r k N ⊔ A.says P n = ⊤ := by
  obtain ⟨ε, he, rad⟩ := Metric.eventually_nhds_iff.mp hp
  obtain ⟨k, hk⟩ := exists_nat_one_div_lt (half_pos he)
  refine ⟨k, fun N => ?_⟩
  filter_upwards [eventually_ge_atTop N,
    (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).eventually
      (gt_mem_nhds (half_pos he))] with n le small
  intro T A
  apply top_unique
  intro x _
  by_cases h : 1 / (k + 1 : ℝ) < |frequency n x - r|
  · obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le le
    exact Or.inl (mem_after.mpr ⟨j, by rw [add_comm j]; exact h⟩)
  refine Or.inr (rad (y := A.report n x) ?_)
  rw [Subtype.dist_eq, Real.dist_eq]
  have a : |(A.report n x).val - frequency n x| < ε / 2 := (A.tracks n x).trans small
  exact abs_lt.mpr (by constructor <;> linarith [abs_lt.mp a, abs_le.mp (le_of_not_gt h)])

/-- One law-dependent refinement works for every learner and every robust
property of the report. Each deadline is uniform over the rules and histories
in a patch. The refinement simultaneously removes all wrong models. -/
theorem local_learning :
    ∃ (f : 𝓛₊ Streams) (hf : f ≤ 1) (U : ℕ → Streams)
      (W : ℕ → Space opens_isFitted (boundedPrice (law (toss r)) f hf)),
      let b := base opens_isFitted (boundedPrice (law (toss r)) f hf)
      Monotone W ∧ σSup W = ⊤ ∧
        SigmaSublocale.pullback b (models {p | p ≠ r}) = ⊥ ∧
        ∀ i, IsCompl (b (U i)) (W i) ∧ price r (U i) < 1 / (i + 1 : ℝ) ∧
          ∀ P : InteriorBias → Prop, (∀ᶠ p in 𝓝 r, P p) →
            ∀ᶠ n in atTop, ∀ (T : Set InteriorBias) (A : Learner T), W i ≤ b (A.says P n) := by
  obtain ⟨f, hf, U, W, _, mono, cov, good⟩ :=
    (null_iff_deadlines opens_isFitted (decreasing r)).mp (mistakes_null r)
  let b := base opens_isFitted (boundedPrice (law (toss r)) f hf)
  refine ⟨f, hf, U, W, mono, cov, ?_, fun i => ⟨(good i).1, (good i).2.1, ?_⟩⟩
  · exact bot_unique ((SigmaSublocale.pullback_mono b
      (models_le_exception (S := {p | p ≠ r}) (r := r) (fun h => h rfl))).trans
      (remove_of_cover cov (fun i => (good i).2.2)).le)
  intro P hp
  obtain ⟨k, tail⟩ := reports_after r hp
  obtain ⟨N, ok⟩ := (good i).2.2 k
  filter_upwards [tail N] with n hn
  intro T A
  have eq : b (mistakes r k N) ⊔ b (A.says P n) = ⊤ := by
    rw [← SigmaFrameHom.map_sup, hn T A, SigmaFrameHom.map_top]
  change W i ≤ b _
  calc
    W i = (b (mistakes r k N) ⊔ b (A.says P n)) ⊓ W i := by rw [eq, top_inf_eq]
    _ ≤ _ := by rw [inf_sup_right, ok, bot_sup_eq]; exact inf_le_left

end
end CantorSpace.Learning
