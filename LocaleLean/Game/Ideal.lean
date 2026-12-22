/-
Copyright (c) 2026 LocaleLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LocaleLean contributors
-/
import LocaleLean.Game.Forecaster
import LocaleLean.Regularity
import LocaleLean.Measure.AlmostEverywhere
import LocaleLean.SigmaSublocale.OfSet
import Mathlib.Topology.LocallyConstant.Basic
import Mathlib.Topology.Metrizable.Basic

/-! # The space of histories that resist every trader

The ideal space is what is left of the space of histories after removing everything that some
trader catches.

* It is the join of the random spaces of all forecasters (`ideal_eq_iSup_ran`).
* Its points are the histories of finite surprise (`point_iff`).
* Where prices stay away from zero and one it has no points and is not empty
  (`unsure_no_points`, `unsure_ne_bot`).
* Fixing the forecaster leaves the random space of that forecaster (`fix_forecaster`). Fixing the
  answers leaves only points (`fix_answers`).
-/

open TopologicalSpace SigmaCompleteLattice SigmaSublocale MeasureTheory SigmaValuation Random
open unitInterval ENNReal

namespace Game

/-- Two opens agree on the ideal space when a trader catches every history telling them apart. -/
def ideal : SigmaSublocale (Opens History) where
  rel U V := Caught {π | ¬(π ∈ U ↔ π ∈ V)}
  equiv :=
    { refl := fun _ => (caught_of_levels fun M => ⟨⟨fun _ => 0, zero_le, by simp⟩, by simp⟩)
      symm := fun h => h.mono fun π hπ => by simpa [iff_comm] using hπ
      trans := fun h k => (h.union k).mono fun π hπ => by
        simp only [Set.mem_union, Set.mem_ofPred_eq] at hπ ⊢
        tauto }
  inf_congr h k := (h.union k).mono fun π hπ => by
    simp only [Set.mem_union, Set.mem_ofPred_eq, Opens.mem_inf] at hπ ⊢
    tauto
  σSup_congr h := (Caught.iUnion h).mono fun π hπ => by
    simp only [Set.mem_ofPred_eq, mem_σSup] at hπ
    by_contra none
    simp only [Set.mem_iUnion, Set.mem_ofPred_eq, not_exists, not_not] at none
    exact hπ (exists_congr none)

theorem ideal_rel {U V : Opens History} :
    ideal.rel U V ↔ Caught {π | ¬(π ∈ U ↔ π ∈ V)} := Iff.rfl

/-! ### All forecasters at once -/

/-- The law of the history when the answers follow the forecasts. -/
noncomputable def law (φ : Forecaster) : Measure History := seeds.map (run φ)

instance (φ : Forecaster) : IsProbabilityMeasure (law φ) :=
  (Measure.isProbabilityMeasure_map_iff (measurable_run φ).aemeasurable).mpr inferInstance

theorem fitted : IsFitted (Opens History) := RegularFitted.isFitted_opens

/-- Two sets told apart by opens differ by a countable union of closed sets. -/
theorem exists_closed (U V : Opens History) : ∃ F : ℕ → Set History, (∀ i, IsClosed (F i)) ∧
    {π | ¬(π ∈ U ↔ π ∈ V)} = ⋃ i, F i := by
  let _ := metrizableSpaceMetric History
  obtain ⟨A, ca, -, eA, -⟩ := U.isOpen.exists_iUnion_isClosed
  obtain ⟨B, cb, -, eB, -⟩ := V.isOpen.exists_iUnion_isClosed
  refine ⟨fun i => A i \ V ∪ B i \ U,
    fun i => ((ca i).sdiff V.isOpen).union ((cb i).sdiff U.isOpen), ?_⟩
  ext π
  have hA : π ∈ U ↔ ∃ i, π ∈ A i := by rw [← SetLike.mem_coe, ← eA, Set.mem_iUnion]
  have hB : π ∈ V ↔ ∃ i, π ∈ B i := by rw [← SetLike.mem_coe, ← eB, Set.mem_iUnion]
  simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Set.mem_union, Set.mem_sdiff, SetLike.mem_coe,
    exists_or, exists_and_right, ← hA, ← hB]
  tauto

theorem ideal_rel_iff_ae {U V : Opens History} :
    ideal.rel U V ↔ ∀ φ, ∀ᵐ π ∂law φ, π ∈ U ↔ π ∈ V := by
  obtain ⟨F, closed, e⟩ := exists_closed U V
  rw [ideal_rel, e, caught_iff_null closed]
  refine forall_congr' fun φ => ?_
  rw [ae_iff, e, law, Measure.map_apply (measurable_run φ)
    (.iUnion fun i => (closed i).measurableSet)]

/-- **The ideal space is the join of the random spaces of all forecasters.** -/
theorem ideal_eq_iSup_ran : ideal = ⨆ φ, ran (ofMeasure (law φ)) := by
  simp_rw [← aeSub_eq_ran _ fitted]
  refine le_antisymm (fun U V h => ideal_rel_iff_ae.mpr fun φ => ?_)
    (iSup_le fun φ U V h => ideal_rel_iff_ae.mp h φ)
  exact (_root_.le_iSup (fun φ => aeSub (law φ)) φ) U V h

/-- It keeps full mass for every forecaster. -/
theorem ideal_full (φ : Forecaster) :
    outerSub (ofMeasure (law φ)) ideal = (ofMeasure (law φ)) ⊤ := by
  have le : ran (ofMeasure (law φ)) ≤ ideal :=
    ideal_eq_iSup_ran ▸ _root_.le_iSup (fun φ => ran (ofMeasure (law φ))) φ
  exact fullMeasureSet_upward _ (ran_measure _ fitted) le

theorem ideal_le_openSub {W : Opens History} : ideal ≤ openSub W ↔ Caught (W : Set History)ᶜ := by
  have e : {π | ¬(π ∈ (⊤ : Opens History) ↔ π ∈ W)} = (W : Set History)ᶜ := by
    ext π; simp
  rw [← e, ← ideal_rel]
  constructor
  · exact fun h => h _ _ (show (openSub W).rel ⊤ W by change ⊤ ⊓ W = W ⊓ W; rw [top_inf_eq, inf_idem])
  · intro h U V (r : U ⊓ W = V ⊓ W)
    have a := ideal.inf_congr (ideal.refl U) h
    have b := ideal.inf_congr (ideal.refl V) h
    rw [inf_top_eq] at a b
    exact ideal.trans (r ▸ a) (ideal.symm b)

/-- It is the intersection of all opens whose complement is caught by one trader. -/
theorem ideal_eq_sInf : ideal =
    InfSet.sInf {Y | ∃ W : Opens History, Caught (W : Set History)ᶜ ∧ openSub W = Y} := by
  refine le_antisymm (SigmaSublocale.le_sInf ?_) (fitted _ _ fun W h =>
    SigmaSublocale.sInf_le (show openSub W ∈ {Y | _} from ⟨W, ideal_le_openSub.mp h, rfl⟩))
  intro Y hY
  obtain ⟨W, h, rfl⟩ := hY
  exact ideal_le_openSub.mpr h

/-! ### Points -/

theorem singleton_le_ideal {π : History} : ofSet {π} ≤ ideal ↔ ¬ Caught {π} := by
  rw [ofSet_le_iff]
  constructor
  · intro h c
    let W : Opens History := ⟨{π}ᶜ, isOpen_compl_singleton⟩
    have : ideal.rel ⊤ W := c.mono fun ρ hρ => by
      by_contra ne
      exact hρ ⟨fun _ => ne, fun _ => trivial⟩
    exact ((h π rfl _ _ this).mp trivial : π ∈ ({π} : Set History)ᶜ) rfl
  · rintro h ρ rfl U V r
    by_contra ne
    exact h (Caught.mono r (Set.singleton_subset_iff.mpr ne))

/-- **The points of the ideal space** are the histories of finite surprise. -/
theorem point_iff {π : History} : ofSet {π} ≤ ideal ↔ ¬ Surprising π := by
  rw [singleton_le_ideal, caught_singleton_iff]

/-- The part of the ideal space inside the complement of an open set. -/
theorem inf_closed_rel {W U V : Opens History} : (ideal ⊓ closedSub W).rel U V ↔
    Caught {π | π ∉ W ∧ ¬(π ∈ U ↔ π ∈ V)} := by
  rw [closedSub_inf_rel', ideal_rel]
  apply iff_of_eq
  congr 1
  ext π
  simp only [Set.mem_ofPred_eq, Opens.mem_sup]
  tauto

/-! ### Where the market is never sure -/

/-- Some price is below `δ` or above `1 - δ`. -/
def sure (δ : ℝ) : Opens History where
  carrier := ⋃ n, {π : History | ((π n).1 : ℝ) < δ ∨ 1 - δ < ((π n).1 : ℝ)}
  is_open' := isOpen_iUnion fun n =>
    by
      have c : Continuous fun π : History => ((π n).1 : ℝ) := by fun_prop
      exact (isOpen_lt c continuous_const).union (isOpen_lt continuous_const c)

theorem notMem_sure {δ : ℝ} {π : History} :
    π ∉ sure δ ↔ ∀ n, δ ≤ ((π n).1 : ℝ) ∧ ((π n).1 : ℝ) ≤ 1 - δ := by
  change π ∉ ⋃ n, {π : History | ((π n).1 : ℝ) < δ ∨ 1 - δ < ((π n).1 : ℝ)} ↔ _
  simp

theorem surprising_of_unsure {δ : ℝ} (pos : 0 < δ) {π : History} (h : π ∉ sure δ) :
    Surprising π := by
  rw [notMem_sure] at h
  have step (n) : chance (π n).1 (π n).2 ≤ .ofReal (1 - δ) := by
    unfold chance
    split
    · exact ENNReal.ofReal_le_ofReal (h n).2
    · exact ENNReal.ofReal_le_ofReal (by linarith [(h n).1])
  have bound (n) : luck (past π n) ≤ .ofReal (1 - δ) ^ n := by
    induction n with
    | zero => simp
    | succ n ih => rw [past_succ, luck_snoc, pow_succ]; exact mul_le_mul' ih (step n)
  refine le_zero_iff.mp (ge_of_tendsto' (ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one ?_)
    fun n => (_root_.iInf_le _ n).trans (bound n))
  rw [ENNReal.ofReal_lt_one]
  linarith

/-- **No single history resists all traders** if its prices keep away from zero and one. -/
theorem unsure_no_points {δ : ℝ} (pos : 0 < δ) (π : History) :
    ¬ ofSet {π} ≤ ideal ⊓ closedSub (sure δ) := by
  intro h
  refine point_iff.mp (h.trans inf_le_left) (surprising_of_unsure pos fun hπ => ?_)
  have := (ofSet_le_iff.mp (h.trans inf_le_right)) π rfl (sure δ) ⊥
    (by change sure δ ⊔ sure δ = ⊥ ⊔ sure δ; rw [sup_idem, bot_sup_eq])
  exact this.mp hπ

/-- **Yet that part of the ideal space is not empty.** -/
theorem unsure_ne_bot {δ : ℝ} (half : δ ≤ 1 / 2) : ideal ⊓ closedSub (sure δ) ≠ ⊥ := by
  intro h
  have r : (ideal ⊓ closedSub (sure δ)).rel ⊤ ⊥ := by rw [h]; trivial
  have c := inf_closed_rel.mp r
  let φ : Forecaster := fun _ => ⟨1 / 2, by norm_num, by norm_num⟩
  have full : run φ ⁻¹' {π | π ∉ sure δ ∧ ¬(π ∈ (⊤ : Opens History) ↔ π ∈ (⊥ : Opens History))} =
      Set.univ := by
    refine Set.eq_univ_of_forall fun u => ⟨notMem_sure.mpr fun n => ?_, fun e => e.mp trivial⟩
    change δ ≤ 1 / 2 ∧ (1 / 2 : ℝ) ≤ 1 - δ
    constructor <;> linarith
  have := c.null φ
  rw [full, measure_univ] at this
  exact one_ne_zero this

/-! ### The two slices -/

/-- Some price differs from the one posted by `φ`. -/
def disobeys (φ : Forecaster) : Opens History where
  carrier := ⋃ n, {π | (π n).1 ≠ φ ((List.range n).map fun i => (π i).2)}
  is_open' := by
    refine isOpen_iUnion fun n => ?_
    -- The forecast depends on finitely many answers, so it is locally constant.
    have c : Continuous fun π : History => φ ((List.range n).map fun i => (π i).2) := by
      refine _root_.IsLocallyConstant.continuous ((IsLocallyConstant.iff_eventually_eq _).mpr fun π => ?_)
      have near : ∀ᶠ ρ : History in nhds π, ∀ i < n, (ρ i).2 = (π i).2 := by
        refine (Filter.eventually_all_finite (Set.finite_lt_nat n)).mpr fun i _ => ?_
        have : Continuous fun ρ : History => (ρ i).2 := by fun_prop
        exact this.continuousAt.eventually_mem (isOpen_discrete {(π i).2} |>.mem_nhds rfl)
      filter_upwards [near] with ρ hρ
      congr 1
      exact List.map_congr_left fun i hi => hρ i (List.mem_range.mp hi)
    exact isOpen_ne_fun (by fun_prop) c

theorem answers_run (φ : Forecaster) (u : Seeds) (n : ℕ) :
    ((List.range n).map fun i => (run φ u i).2) = word φ u n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [List.range_succ, List.map_append, ih]; rfl

theorem notMem_disobeys {φ : Forecaster} {π : History} :
    π ∉ disobeys φ ↔ ∀ n, (π n).1 = φ ((List.range n).map fun i => (π i).2) := by
  change π ∉ ⋃ n, _ ↔ _
  simp

/-- With the same seeds, two forecasters that post the same prices make the same history. -/
theorem run_eq_of_obeys {φ ψ : Forecaster} {u : Seeds} (h : run ψ u ∉ disobeys φ) :
    run ψ u = run φ u := by
  rw [notMem_disobeys] at h
  simp only [answers_run] at h
  have words (n) : word ψ u n = word φ u n := by
    induction n with
    | zero => rfl
    | succ n ih =>
      have := h n
      change ψ (word ψ u n) = φ (word ψ u n) at this
      rw [word, word, this, ih]
  funext n
  have := h n
  change ψ (word ψ u n) = φ (word ψ u n) at this
  rw [words] at this
  simp only [run, words, this]

/-- **Fix the forecaster and leave the answers open.** What remains is its random space. -/
theorem fix_forecaster (φ : Forecaster) :
    ideal ⊓ closedSub (disobeys φ) = ran (ofMeasure (law φ)) := by
  rw [← aeSub_eq_ran _ fitted]
  apply le_antisymm
  · intro U V h
    refine inf_closed_rel.mpr ?_
    obtain ⟨F, closed, e⟩ := exists_closed U V
    have split : {π | π ∉ disobeys φ ∧ ¬(π ∈ U ↔ π ∈ V)} = ⋃ i, (disobeys φ : Set History)ᶜ ∩ F i := by
      rw [← Set.inter_iUnion, ← e]; rfl
    have null : seeds (run φ ⁻¹' {π | ¬(π ∈ U ↔ π ∈ V)}) = 0 := by
      have := ae_iff.mp ((aeSub_rel _).mp h)
      rwa [law, Measure.map_apply (measurable_run φ)
        (e ▸ .iUnion fun i => (closed i).measurableSet)] at this
    rw [split, caught_iff_null fun i => (disobeys φ).isOpen.isClosed_compl.inter (closed i), ← split]
    refine fun ψ => measure_mono_null (fun u hu => ?_) null
    change ¬(run φ u ∈ U ↔ run φ u ∈ V)
    rw [← run_eq_of_obeys hu.1]
    exact hu.2
  · intro U V h
    have c := inf_closed_rel.mp h
    obtain ⟨F, closed, e⟩ := exists_closed U V
    refine (aeSub_rel _).mpr (ae_iff.mpr ?_)
    rw [law, Measure.map_apply (measurable_run φ) (e ▸ .iUnion fun i => (closed i).measurableSet)]
    refine measure_mono_null (fun u hu => ?_) (c.null φ)
    refine ⟨notMem_disobeys.mpr fun n => ?_, hu⟩
    rw [answers_run]
    rfl

/-- Some answer differs from `ω`. -/
def wrong (ω : ℕ → Bool) : Opens History where
  carrier := ⋃ n, {π | (π n).2 ≠ ω n}
  is_open' := isOpen_iUnion fun n => isOpen_ne_fun (by fun_prop) continuous_const

theorem notMem_wrong {ω : ℕ → Bool} {π : History} : π ∉ wrong ω ↔ ∀ n, (π n).2 = ω n := by
  change π ∉ ⋃ n, _ ↔ _
  simp

/-- **Fix the answers and leave the prices open.** Only points remain: the markets that already
knew almost everything. -/
theorem fix_answers (ω : ℕ → Bool) :
    ideal ⊓ closedSub (wrong ω) = ofSet {π | (∀ n, (π n).2 = ω n) ∧ ¬ Surprising π} := by
  apply SigmaSublocale.ext
  intro U V
  rw [inf_closed_rel, ofSet_rel]
  constructor
  · intro c π ⟨ans, fin⟩
    by_contra ne
    exact fin (c.surprising ⟨notMem_wrong.mpr ans, ne⟩)
  · intro h
    refine (caught_of_answers ω).mono fun π ⟨ans, ne⟩ => ⟨notMem_wrong.mp ans, ?_⟩
    by_contra fin
    exact ne (h π ⟨notMem_wrong.mp ans, fin⟩)

/-- No trader gains anything against a market that always quotes the right answer, so this
history resists every class of traders. -/
theorem Trader.money_le_of_truth (T : Trader) (ω : ℕ → Bool) (n : ℕ) :
    T.money (past (fun n => (if ω n then 1 else 0, ω n)) n) ≤ 1 := by
  have one : luck (past (fun n => ((if ω n then 1 else 0 : I), ω n)) n) = 1 := by
    induction n with
    | zero => rfl
    | succ n ih => rw [past_succ, luck_snoc, ih]; cases ω n <;> simp [chance]
  simpa [one] using T.money_mul_luck (past (fun n => ((if ω n then 1 else 0 : I), ω n)) n)

end Game
