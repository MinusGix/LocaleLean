/-
Copyright (c) 2026 LocaleLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LocaleLean contributors
-/

import LocaleLean.Integration.FrequencyRate
import LocaleLean.Integration.Misspecification
import Mathlib.MeasureTheory.Integral.Indicator
import Mathlib.Topology.Instances.Irrational

/-! # When can the learner diagnose misspecification?

An arbitrary class of interior Bernoulli biases admits almost surely
stabilizing membership tests exactly when both sides are countable unions
of relatively closed sets. Even an eventual strict advantage over a fair
guess at each bias forces the same condition.
-/

open Filter TopologicalSpace MeasureTheory
open scoped ENNReal Topology
namespace CantorSpace.Learning
open Frequency Random.CommonSupport LocaleLean.Integration.TailLaw
noncomputable section

/-- At round k the test answers yes using a predetermined finite prefix. -/
structure Test where
  yes : ℕ → Streams
  finite : ∀ k, ∃ n, certified (yes k) n = yes k

variable {S : Set InteriorBias} {T : Test}

def Test.Identifies (T : Test) (S : Set InteriorBias) : Prop :=
  ∀ p : InteriorBias, ∀ᵐ x ∂streams (toss p), ∀ᶠ k in atTop, x ∈ T.yes k ↔ p ∈ S

def Test.Advantage (T : Test) (S : Set InteriorBias) : Prop :=
  ∀ p : InteriorBias, ∀ᶠ k in atTop,
    (p ∈ S → 1/2 < price p (T.yes k)) ∧ (p ∉ S → price p (T.yes k) < 1/2)

theorem Test.Identifies.probability (h : T.Identifies S) (p : InteriorBias) [Decidable (p ∈ S)] :
    Tendsto (fun k => price p (T.yes k)) atTop (𝓝 (if p ∈ S then 1 else 0)) := by
  let A : Set (ℕ → Bool) := {_x | p ∈ S}
  have ma : MeasurableSet A := by by_cases hp : p ∈ S <;> simp [A, hp]
  have a := tendsto_measure_of_ae_tendsto_indicator_of_isFiniteMeasure atTop
    (μ := streams (toss p)) ma (As := fun k => (T.yes k : Set _))
    (fun k => (T.yes k).isOpen.measurableSet) (h p)
  have lim := (ENNReal.tendsto_toReal (measure_ne_top _ A)).comp a
  change Tendsto (fun k => price p (T.yes k)) atTop (𝓝 ((streams (toss p) A).toReal)) at lim
  by_cases hp : p ∈ S <;> simpa [A, hp] using lim

theorem Test.Identifies.advantage (h : T.Identifies S) : T.Advantage S := by
  classical
  intro p
  have a := h.probability p
  by_cases hp : p ∈ S
  · rw [ite_eq_left hp] at a
    exact (a.eventually (lt_mem_nhds (by norm_num : (1:ℝ)/2 < 1))).mono fun _ b =>
      ⟨fun _ => b, fun e => (e hp).elim⟩
  · rw [ite_eq_right hp] at a
    exact (a.eventually (gt_mem_nhds (by norm_num : (0:ℝ) < 1/2))).mono fun _ b =>
      ⟨fun e => (hp e).elim, fun _ => b⟩

private theorem gdelta_of_eventual (O : ℕ → Set InteriorBias) (ho : ∀ k, IsOpen (O k))
    (h : ∀ p, ∀ᶠ k in atTop, p ∈ O k ↔ p ∈ S) : IsGδ S := by
  have eq : S = ⋂ n, ⋃ i, O (i + n) := by
    ext p
    obtain ⟨N, a⟩ := eventually_atTop.mp (h p)
    simp only [Set.mem_iInter, Set.mem_iUnion]
    exact ⟨fun hp n => ⟨N, (a _ (Nat.le_add_right N n)).mpr hp⟩, fun b => by
      obtain ⟨i, hi⟩ := b N
      exact (a _ (Nat.le_add_left N i)).mp hi⟩
  exact isGδ_iff_eq_iInter_nat.mpr ⟨_, fun n => isOpen_iUnion fun i => ho (i + n), eq⟩

theorem Test.Advantage.necessary (h : T.Advantage S) : IsGδ S ∧ IsGδ Sᶜ := by
  have c (k : ℕ) : Continuous (fun p => price p (T.yes k)) := by
    obtain ⟨n, e⟩ := T.finite k
    simpa only [e] using continuous_certified (T.yes k) n
  constructor
  · apply gdelta_of_eventual (fun k => isOpen_lt continuous_const (c k))
      (O := fun k => {p | 1/2 < price p (T.yes k)})
    intro p
    filter_upwards [h p] with k hk
    exact ⟨fun a => by_contra fun b => (hk.2 b).not_gt a, hk.1⟩
  · apply gdelta_of_eventual (fun k => isOpen_lt (c k) continuous_const)
      (O := fun k => {p | price p (T.yes k) < 1/2})
    intro p
    filter_upwards [h p] with k hk
    exact ⟨fun a b => (hk.1 b).not_gt a, hk.2⟩

private theorem closed_cover (h : IsGδ Sᶜ) :
    ∃ F : ℕ → Set InteriorBias, (∀ i, IsClosed (F i)) ∧ ∀ p, p ∈ S ↔ ∃ i, p ∈ F i := by
  obtain ⟨O, ho, eq⟩ := isGδ_iff_eq_iInter_nat.mp h
  refine ⟨fun i => (O i)ᶜ, fun i => (ho i).isClosed_compl, fun p => ?_⟩
  have e := Set.ext_iff.mp eq p
  simp only [Set.mem_compl_iff, Set.mem_iInter] at e ⊢
  simpa using not_congr e

private def closeTo (F : Set InteriorBias) (k : ℕ) (a : ℝ) : Prop :=
  ∃ q ∈ F, |a - q.val| < 1 / (k + 1 : ℝ)

/-- A false closed claim is eventually excluded, uniformly over all
sufficiently accurate measurements. -/
private theorem excludes {p : InteriorBias} (hc : IsClosed S) (hp : p ∉ S) :
    ∀ᶠ k : ℕ in atTop, ∀ a : ℝ, |a - p.val| < 1 / (k + 1 : ℝ) → ¬ closeTo S k a := by
  obtain ⟨ε, he, sub⟩ := Metric.mem_nhds_iff.mp (hc.isOpen_compl.mem_nhds hp)
  filter_upwards [(tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).eventually
    (gt_mem_nhds (half_pos he))] with k hk
  rintro a ha ⟨q, hq, b⟩
  apply (show q ∉ S from sub ?_) hq
  rw [Metric.mem_ball, Subtype.dist_eq, Real.dist_eq]
  change 1 / (k + 1 : ℝ) < ε / 2 at hk
  exact abs_lt.mpr (by constructor <;> linarith [abs_lt.mp ha, abs_lt.mp b])

/-- Accept when a positive closed witness survives and every negative
witness with equal or higher priority has been excluded. -/
private def verdict (F G : ℕ → Set InteriorBias) (k : ℕ) (a : ℝ) : Prop :=
  ∃ i ≤ k, closeTo (F i) k a ∧ ∀ j ≤ i, ¬ closeTo (G j) k a

private theorem excludes_up_to (G : ℕ → Set InteriorBias) (hc : ∀ j, IsClosed (G j))
    (p : InteriorBias) (h : ∀ j, p ∉ G j) (i : ℕ) :
    ∀ᶠ k : ℕ in atTop, ∀ j ≤ i, ∀ a : ℝ,
      |a - p.val| < 1 / (k + 1 : ℝ) → ¬ closeTo (G j) k a := by
  simp only [← Finset.mem_Iic]
  exact (eventually_all_finset _).mpr fun j _ => excludes (hc j) (h j)

private theorem frequency_question (n : ℕ) (P : ℝ → Prop) :
    ∃ U : Streams, certified U n = U ∧ ∀ x, x ∈ U ↔ P (frequency n x) := by
  have eq (x y : ℕ → Bool) (h : ∀ i < n, x i = y i) : frequency n x = frequency n y :=
    congrArg (· / (n : ℝ)) (Finset.sum_congr rfl fun i hi =>
      congrArg bit (h i (Finset.mem_range.mp hi)))
  let U : Streams := ⟨{x | P (frequency n x)}, isOpen_iff_mem_nhds.mpr fun x hx => by
    let C := (cylinder (Finset.range n) x).elt
    have a : x ∈ C := (mem_cylinder _ _ _).mpr fun _ _ => rfl
    filter_upwards [C.isOpen.mem_nhds a] with y hy
    rw [eq y x fun i hi => (mem_cylinder _ _ _).mp hy i (Finset.mem_range.mpr hi)]
    exact hx⟩
  refine ⟨U, le_antisymm (certified_le _ _) ?_, fun _ => Iff.rfl⟩
  intro x hx
  let w : Fin n → Bool := fun i => x i
  have sub : (prefixCylinder w).elt ≤ U := by
    intro y hy
    change P (frequency n y)
    rw [eq y x fun i hi => (mem_prefix w y).mp hy ⟨i, hi⟩]
    exact hx
  exact le_certified sub ((mem_prefix w x).mpr fun _ => rfl)

theorem exists_test (h : IsGδ S ∧ IsGδ Sᶜ) : ∃ T : Test, T.Identifies S := by
  obtain ⟨F, cf, f⟩ := closed_cover h.2
  obtain ⟨G, cg, g⟩ := closed_cover (S := Sᶜ) (by simpa using h.1)
  choose U bound mem using fun k => frequency_question (samples k) (verdict F G k)
  refine ⟨⟨U, fun k => ⟨samples k, bound k⟩⟩, fun p => ?_⟩
  have a := scheduled_accuracy (toss p)
  rw [toss_bias] at a
  filter_upwards [a] with x hx
  by_cases hp : p ∈ S
  · obtain ⟨i, hi⟩ := (f p).mp hp
    have no (j) : p ∉ G j := fun e => ((g p).mpr ⟨j, e⟩) hp
    filter_upwards [hx, eventually_ge_atTop i, excludes_up_to G cg p no i] with k acc le out
    exact iff_of_true ((mem k x).mpr ⟨i, le, ⟨p, hi, acc⟩, fun j hj => out j hj _ acc⟩) hp
  · obtain ⟨j, hj⟩ := (g p).mp hp
    have no (i) : p ∉ F i := fun e => hp ((f p).mpr ⟨i, e⟩)
    filter_upwards [hx, excludes_up_to F cf p no j] with k acc out
    refine iff_of_false (fun yes => ?_) hp
    obtain ⟨i, _, hit, miss⟩ := (mem k x).mp yes
    rcases le_total i j with l | l
    · exact out i l _ acc hit
    · exact miss j l ⟨p, hj, acc⟩

theorem identifies_iff (S : Set InteriorBias) :
    (∃ T : Test, T.Identifies S) ↔ IsGδ S ∧ IsGδ Sᶜ :=
  ⟨fun ⟨_, h⟩ => h.advantage.necessary, exists_test⟩

theorem advantage_iff (S : Set InteriorBias) :
    (∃ T : Test, T.Advantage S) ↔ ∃ T : Test, T.Identifies S := by
  exact ⟨fun ⟨_, h⟩ => exists_test h.necessary, fun ⟨T, h⟩ => ⟨T, h.advantage⟩⟩

theorem punctured_identifiable (r : InteriorBias) :
    ∃ T : Test, T.Identifies {p | p ≠ r} := by
  apply exists_test
  change IsGδ ({r}ᶜ : Set InteriorBias) ∧ IsGδ ({r}ᶜᶜ : Set InteriorBias)
  rw [compl_compl]
  exact ⟨isClosed_singleton.isOpen_compl.isGδ, isClosed_singleton.isGδ⟩

theorem Rich.dense (h : Rich S) : Dense S := by
  apply Metric.dense_iff.mpr
  intro p ε he
  obtain ⟨q, hq, near⟩ := h.approx (a := p.val) ⟨p.property.1.le, p.property.2.le⟩ he
  exact ⟨q, by rwa [Metric.mem_ball, Subtype.dist_eq, Real.dist_eq], hq⟩

theorem no_advantage (a : Rich S) (b : Rich Sᶜ) : ¬ ∃ T : Test, T.Advantage S := by
  have : BaireSpace InteriorBias := (isOpen_Ioo (a := (0:ℝ)) (b := 1)).baireSpace
  have : Nonempty InteriorBias := ⟨⟨1/2, by constructor <;> norm_num⟩⟩
  rintro ⟨_, h⟩
  have both := h.necessary
  have e : Dense (S ∩ Sᶜ) := by
    rw [Set.inter_eq_iInter]
    exact dense_iInter_of_Gδ (by rintro (_ | _) <;> simp [both])
      (by rintro (_ | _) <;> first | exact b.dense | exact a.dense)
  obtain ⟨p, hp, hn⟩ := e.nonempty
  exact hn hp

theorem rational_impossibility : ¬ ∃ T : Test, T.Advantage rationals := by
  apply no_advantage rich_rationals
  intro a b ha hb h
  obtain ⟨x, hx, ax, xb⟩ := exists_irrational_btwn h
  exact ⟨⟨x, ha.trans_lt ax, xb.trans_le hb⟩, hx, ax, xb⟩

/-- Every successful test keeps offering the yes answer on Ran for
every member of S, however late one asks. -/
theorem Test.Identifies.recurrent (h : T.Identifies S) {p : InteriorBias} (hp : p ∈ S) :
    randomFor p ≤ infinitelyOften T.yes := by
  apply SigmaSublocale.le_iInf
  intro N
  apply (Random.ran_le_openSub_iff _ opens_isFitted _).mpr
  change streams (toss p) (↑(after T.yes N) : Set _) = streams (toss p) Set.univ
  apply measure_congr
  filter_upwards [h p] with x hx
  obtain ⟨n, ok, le⟩ := (hx.and (eventually_ge_atTop N)).exists
  obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le le
  exact iff_of_true (mem_after.mpr ⟨i, by rw [add_comm]; exact ok.mpr hp⟩) trivial

theorem Test.Identifies.errors_null (h : T.Identifies S) {r : InteriorBias} (miss : r ∉ S) :
    (law (toss r)).outerSub (infinitelyOften T.yes) = 0 := by
  let D (n : ℕ) := (↑(after T.yes n) : Set (ℕ → Bool))
  have lim : Tendsto (fun n => streams (toss r) (D n)) atTop (𝓝 0) := by
    rw [← measure_empty (μ := streams (toss r))]
    apply tendsto_measure_of_ae_tendsto_indicator_of_isFiniteMeasure atTop
      MeasurableSet.empty (fun n => (after T.yes n).isOpen.measurableSet)
    filter_upwards [h r] with x hx
    obtain ⟨N, tail⟩ := eventually_atTop.mp hx
    filter_upwards [eventually_ge_atTop N] with n hn
    refine iff_of_false (fun hx => ?_) (by simp)
    obtain ⟨i, hi⟩ := mem_after.mp hx
    exact miss ((tail _ (hn.trans (Nat.le_add_left _ _))).mp hi)
  apply le_zero_iff.mp
  apply ge_of_tendsto' lim
  intro n
  exact (law (toss r)).outerSub_le_of_le
    (SigmaSublocale.iInf_le (fun k => SigmaSublocale.openSub (after T.yes k)) n)

/-- The wrong verdict recurs on a dense, null part of the original random
sublocale for any omitted bias. This holds for *every* successful test. -/
theorem Test.Identifies.dense_errors (h : T.Identifies S) (ne : S.Nonempty)
    {r : InteriorBias} (miss : r ∉ S) :
    let Z := randomFor r ⊓ infinitelyOften T.yes
    IsDense Z ∧ Z ≠ ⊥ ∧ (law (toss r)).outerSub Z = 0 := by
  intro Z
  obtain ⟨p, hp⟩ := ne
  have d : IsDense Z := IsDense.mono (le_inf
    (le_densestSub (ran_coin_dense _ (toss_support r)))
    ((le_densestSub (ran_coin_dense _ (toss_support p))).trans (h.recurrent hp)))
    densestSub_isDense
  refine ⟨d, fun e => ?_, ?_⟩
  · rw [e] at d
    exact top_ne_bot (d ⊤ trivial)
  exact le_zero_iff.mp (((law (toss r)).outerSub_mono inf_le_right).trans (h.errors_null miss).le)

open LocaleLean.Integration Conditioning SigmaCompleteLattice
open scoped LocaleIntegral

/-- For a successful test, one bounded additional observation supplies
deadlines for rejection and removes the entire join of admissible models. -/
theorem Test.Identifies.local_rejection (h : T.Identifies S) {r : InteriorBias} (miss : r ∉ S) :
    ∃ (f : 𝓛₊ Streams) (hf : f ≤ 1)
      (W : ℕ → Space opens_isFitted (boundedPrice (law (toss r)) f hf)),
      let b := base opens_isFitted (boundedPrice (law (toss r)) f hf)
      Monotone W ∧ σSup W = ⊤ ∧ SigmaSublocale.pullback b (models S) = ⊥ ∧
        ∀ i, IsComplemented (W i) ∧ ∃ N, b (after T.yes N) ⊓ W i = ⊥ := by
  let A := fun _ : ℕ => after T.yes
  have eq : exception A = infinitelyOften T.yes :=
    le_antisymm (SigmaSublocale.iSup_le _ _ fun _ => le_rfl)
      (SigmaSublocale.le_iSup (fun _ => infinitelyOften T.yes) 0)
  have null : (law (toss r)).outerSub (exception A) = 0 := eq.symm ▸ h.errors_null miss
  obtain ⟨f, hf, _, W, _, mono, cover, good⟩ :=
    (null_iff_deadlines opens_isFitted (A := A) (fun _ => after_antitone _)).mp null
  refine ⟨f, hf, W, mono, cover, ?_, fun i => ⟨⟨_, (good i).1.symm⟩, (good i).2.2 0⟩⟩
  have sub : models S ≤ exception A :=
    (iSup_le fun p : S => h.recurrent p.property).trans eq.ge
  exact bot_unique ((SigmaSublocale.pullback_mono _ sub).trans
    (remove_of_cover cover (fun i => (good i).2.2)).le)

end
end CantorSpace.Learning
