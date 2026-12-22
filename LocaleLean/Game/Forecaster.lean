/-
Copyright (c) 2026 LocaleLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LocaleLean contributors
-/
import LocaleLean.Game.Trader
import Mathlib.Probability.ProductMeasure
import Mathlib.MeasureTheory.Constructions.UnitInterval
import Mathlib.MeasureTheory.Integral.Lebesgue.DominatedConvergence
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.Topology.Sequences

/-! # Traders catch exactly what every forecaster calls impossible

A forecaster posts a price after each finite sequence of answers. If the answers then follow
those prices, it gives a law on histories. For a countable union of closed sets, one trader
catches the set exactly when it is null under every forecaster (`caught_iff_null`).

This is a case of Vovk's theorem in *Prequential probability: game-theoretic = measure
theoretic*. In the proof here all forecasters are driven by the same uniform random numbers.
Then a sequence of forecasters whose laws keep some mass near a closed set has a limit whose
law keeps that mass on the set.
-/

open unitInterval ENNReal MeasureTheory Filter Topology

namespace Game

/-- A price after each finite sequence of answers. -/
abbrev Forecaster := List Bool → I

/-- One uniform number for each round. -/
abbrev Seeds := ℕ → I

/-- Independent uniform numbers. -/
noncomputable def seeds : Measure Seeds := Measure.infinitePi fun _ => volume

instance : IsProbabilityMeasure seeds :=
  inferInstanceAs (IsProbabilityMeasure (Measure.infinitePi fun _ => volume))

/-- The answers in the first `n` rounds. Round `n` is a yes when its number is below the price. -/
noncomputable def word (φ : Forecaster) (u : Seeds) : ℕ → List Bool
  | 0 => []
  | n + 1 => word φ u n ++ [decide (u n < φ (word φ u n))]

/-- The history made by a forecaster and the uniform numbers. -/
noncomputable def run (φ : Forecaster) (u : Seeds) : History :=
  fun n => (φ (word φ u n), decide (u n < φ (word φ u n)))

/-- The finite history made by a forecaster and given answers. -/
noncomputable def hist (φ : Forecaster) (b : List Bool) : List Round :=
  b.reverseRecOn [] fun b y h => h ++ [(φ b, y)]

theorem past_run (φ : Forecaster) (u : Seeds) (n : ℕ) :
    past (run φ u) n = hist φ (word φ u n) := by
  induction n with
  | zero => simp [word, hist]
  | succ n ih => rw [past_succ, ih, word, hist, hist, List.reverseRecOn_concat]; rfl

section Measurable

local instance : MeasurableSpace (List Bool) := ⊤
local instance : DiscreteMeasurableSpace (List Bool) := ⟨fun _ => trivial⟩

theorem measurable_word (φ : Forecaster) (n : ℕ) : Measurable fun u => word φ u n := by
  induction n with
  | zero => exact measurable_const
  | succ n ih =>
    have bit : Measurable fun u : Seeds => decide (u n < φ (word φ u n)) := by
      refine measurable_to_bool ?_
      simp only [Set.preimage, Set.mem_singleton_iff, decide_eq_true_eq]
      exact measurableSet_lt (measurable_pi_apply n) ((Measurable.of_discrete (f := φ)).comp ih)
    exact (Measurable.of_discrete (f := fun q : List Bool × Bool => q.1 ++ [q.2])).comp
      (ih.prodMk bit)

theorem measurable_past (φ : Forecaster) (n : ℕ) (f : List Round → ℝ≥0∞) :
    Measurable fun u => f (past (run φ u) n) := by
  simp_rw [past_run]
  exact (Measurable.of_discrete (f := fun b => f (hist φ b))).comp (measurable_word φ n)

theorem measurable_run (φ : Forecaster) : Measurable (run φ) := by
  refine measurable_pi_iff.mpr fun n => ?_
  have price : Measurable fun u : Seeds => φ (word φ u n) :=
    (Measurable.of_discrete (f := φ)).comp (measurable_word φ n)
  refine price.prodMk (measurable_to_bool ?_)
  simp only [Set.preimage, Set.mem_singleton_iff, decide_eq_true_eq]
  exact measurableSet_lt (measurable_pi_apply n) price

end Measurable

/-! ### Conditioning on the first round -/

/-- Put a first entry in front of a sequence. -/
def push {α : Type*} (a : α) (u : ℕ → α) : ℕ → α
  | 0 => a
  | n + 1 => u n

/-- The forecaster after a first answer. -/
def Forecaster.next (φ : Forecaster) (y : Bool) : Forecaster := fun b => φ (y :: b)

theorem word_push (φ : Forecaster) (a : I) (u : Seeds) (n : ℕ) :
    word φ (push a u) (n + 1) =
      decide (a < φ []) :: word (φ.next (decide (a < φ []))) u n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [word, ih]; rfl

theorem run_push (φ : Forecaster) (a : I) (u : Seeds) :
    run φ (push a u) = push (φ [], decide (a < φ [])) (run (φ.next (decide (a < φ []))) u) := by
  funext n
  cases n with
  | zero => rfl
  | succ n => simp only [run, word_push]; rfl

theorem past_push (r : Round) (π : History) (n : ℕ) :
    past (push r π) (n + 1) = r :: past π n := by
  simp [past, List.range_succ_eq_map, push, Function.comp_def]

theorem measurable_push : Measurable fun q : I × Seeds => push q.1 q.2 := by
  refine measurable_pi_iff.mpr fun n => ?_
  cases n with
  | zero => exact measurable_fst
  | succ n => exact (measurable_pi_apply n).comp measurable_snd

theorem map_push : ((volume : Measure I).prod seeds).map (fun q => push q.1 q.2) = seeds := by
  refine Measure.eq_infinitePi _ fun s t ht => ?_
  classical
  rw [Measure.map_apply measurable_push (.pi s.countable_toSet fun i _ => ht i)]
  let s' : Finset ℕ := s.preimage Nat.succ Nat.succ_injective.injOn
  have pre : (fun q : I × Seeds => push q.1 q.2) ⁻¹' (Set.pi s t) =
      (if 0 ∈ s then t 0 else Set.univ) ×ˢ Set.pi s' fun i => t (i + 1) := by
    ext ⟨a, u⟩
    simp only [Set.mem_preimage, Set.mem_pi, Finset.mem_coe, Set.mem_prod, s',
      Finset.mem_preimage]
    constructor
    · intro h
      refine ⟨?_, fun i hi => h (i + 1) hi⟩
      split
      · next z => exact h 0 z
      · trivial
    · rintro ⟨h0, h⟩ i hi
      cases i with
      | zero => simpa [hi, push] using h0
      | succ i => exact h i hi
  rw [pre, Measure.prod_prod, seeds, Measure.infinitePi_pi _ fun i _ => ht _]
  have shift : ∏ i ∈ s', volume (t (i + 1)) = ∏ i ∈ s.erase 0, volume (t i) := by
    refine Finset.prod_nbij Nat.succ ?_ Nat.succ_injective.injOn ?_ fun _ _ => rfl
    · intro i hi; simpa [s'] using hi
    · intro i hi
      obtain ⟨ne, hi⟩ := Finset.mem_erase.mp hi
      obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero ne
      exact ⟨j, by simpa [s'] using hi, rfl⟩
  rw [shift]
  by_cases z : 0 ∈ s
  · simp only [z, ite_true]; exact Finset.mul_prod_erase s (fun i => volume (t i)) z
  · simp [z]

/-- Average over the first answer, then over the rest. -/
theorem lintegral_run (φ : Forecaster) (n : ℕ) (f : List Round → ℝ≥0∞) :
    ∫⁻ u, f (past (run φ u) (n + 1)) ∂seeds =
      chance (φ []) true * ∫⁻ u, f ((φ [], true) :: past (run (φ.next true) u) n) ∂seeds +
      chance (φ []) false * ∫⁻ u, f ((φ [], false) :: past (run (φ.next false) u) n) ∂seeds := by
  conv_lhs => rw [← map_push]
  rw [lintegral_map (measurable_past φ (n + 1) f) measurable_push,
    lintegral_prod (fun q => f (past (run φ (push q.1 q.2)) (n + 1)))
      ((measurable_past φ (n + 1) f).comp measurable_push).aemeasurable]
  simp_rw [run_push, past_push]
  let A (y : Bool) := ∫⁻ u, f ((φ [], y) :: past (run (φ.next y) u) n) ∂seeds
  change ∫⁻ a, A (decide (a < φ [])) = _ * A true + _ * A false
  have split : (fun a : I => A (decide (a < φ []))) =
      fun a => (Set.Iio (φ [])).indicator (fun _ => A true) a +
        (Set.Ici (φ [])).indicator (fun _ => A false) a := by
    funext a
    by_cases h : a < φ []
    · simp [h]
    · simp [h, not_lt.mp h]
  rw [split, lintegral_add_left (measurable_const.indicator measurableSet_Iio),
    lintegral_indicator_const measurableSet_Iio, lintegral_indicator_const measurableSet_Ici,
    unitInterval.volume_Iio, unitInterval.volume_Ici]
  simp only [chance, ite_true, Bool.false_eq_true, ite_false]
  ring

/-! ### What is caught is null -/

theorem Trader.lintegral_le (T : Trader) (φ : Forecaster) (h : List Round) (n : ℕ) :
    ∫⁻ u, T.money (h ++ past (run φ u) n) ∂seeds ≤ T.money h := by
  induction n generalizing φ h with
  | zero => simp
  | succ n ih =>
    rw [lintegral_run φ n fun g => T.money (h ++ g)]
    refine le_trans ?_ (T.fair h (φ []))
    gcongr
    · simpa using ih (φ.next true) (h ++ [(φ [], true)])
    · simpa using ih (φ.next false) (h ++ [(φ [], false)])

/-- Ville's inequality. -/
theorem Trader.ville (T : Trader) (φ : Forecaster) (M : ℝ≥0∞) :
    seeds {u | ∃ n, M ≤ T.money (past (run φ u) n)} ≤ M⁻¹ := by
  let S (n : ℕ) : Set Seeds := {u | T.Reached M (past (run φ u) n)}
  have mono : Monotone S := monotone_nat_of_le_succ fun n u hu => by
    change T.Reached M _
    rw [past_succ, T.reached_snoc]
    exact Or.inl hu
  have sub : {u | ∃ n, M ≤ T.money (past (run φ u) n)} ⊆ ⋃ n, S n := fun u ⟨n, hn⟩ =>
    Set.mem_iUnion.mpr ⟨n, _, List.prefix_rfl, hn⟩
  refine (measure_mono sub).trans ?_
  rw [mono.measure_iUnion]
  refine iSup_le fun n => ?_
  rw [ENNReal.le_inv_iff_mul_le, mul_comm]
  have stopped : S n ⊆ {u | M ≤ (T.stop M).money (past (run φ u) n)} := fun u hu =>
    (Trader.stop_of_reached hu).ge
  calc M * seeds (S n) ≤ M * seeds {u | M ≤ (T.stop M).money (past (run φ u) n)} := by gcongr
    _ ≤ ∫⁻ u, (T.stop M).money (past (run φ u) n) ∂seeds :=
        mul_meas_ge_le_lintegral (measurable_past φ n _) M
    _ ≤ (T.stop M).money [] := (T.stop M).lintegral_le φ [] n
    _ ≤ 1 := (T.stop M).start

theorem Caught.null {E : Set History} (h : Caught E) (φ : Forecaster) :
    seeds (run φ ⁻¹' E) = 0 := by
  obtain ⟨T, hT⟩ := h
  refine le_antisymm (ENNReal.le_of_forall_pos_le_add fun ε pos _ => ?_) zero_le
  rw [zero_add, ← inv_inv (ε : ℝ≥0∞)]
  have ne : (ε : ℝ≥0∞) ≠ 0 := by exact_mod_cast pos.ne'
  refine le_trans (measure_mono fun u hu => ?_) (T.ville φ (ε : ℝ≥0∞)⁻¹)
  obtain ⟨n, hn⟩ := lt_iSup_iff.mp (hT _ hu ▸ (ENNReal.inv_ne_top.mpr ne).lt_top)
  exact ⟨n, hn.le⟩

/-! ### What is null is caught -/

section Closed
variable (E : Set History)

/-- The finite history can still be continued inside `E`. -/
def Live (h : List Round) : Prop := ∃ π ∈ E, past π h.length = h

open scoped Classical in
/-- The best chance over forecasters of being alive `m` rounds later. -/
noncomputable def value : ℕ → List Round → ℝ≥0∞
  | 0, h => if Live E h then 1 else 0
  | m + 1, h => ⨆ p, chance p true * value m (h ++ [(p, true)]) +
      chance p false * value m (h ++ [(p, false)])

open scoped Classical in
theorem value_le (m : ℕ) (h : List Round) :
    value E m h ≤ ⨆ φ, ∫⁻ u, (if Live E (h ++ past (run φ u) m) then 1 else 0) ∂seeds := by
  induction m generalizing h with
  | zero => simp [value]
  | succ m ih =>
    refine iSup_le fun p => ?_
    refine (add_le_add (mul_le_mul_right (ih _) _) (mul_le_mul_right (ih _) _)).trans ?_
    rw [ENNReal.mul_iSup, ENNReal.mul_iSup]
    refine ENNReal.iSup_add_iSup_le fun φ₁ φ₀ => ?_
    let φ : Forecaster
      | [] => p
      | y :: b => if y then φ₁ b else φ₀ b
    refine le_iSup_of_le φ (le_of_eq ?_)
    rw [lintegral_run φ m fun g => if Live E (h ++ g) then 1 else 0]
    have h1 : φ.next true = φ₁ := rfl
    have h0 : φ.next false = φ₀ := rfl
    simp [h1, h0, φ]

/-- Bet on staying alive until round `k`. -/
noncomputable def survivor (k : ℕ) (M : ℝ≥0∞) (cheap : M * value E k [] ≤ 1) : Trader where
  money h := M * value E (k - h.length) (h.take k)
  start := by simpa using cheap
  fair h p := by
    by_cases lt : h.length < k
    · obtain ⟨m, hm⟩ : ∃ m, k - h.length = m + 1 := ⟨k - h.length - 1, by omega⟩
      have next : k - (h.length + 1) = m := by omega
      have take (y : Bool) : (h ++ [(p, y)]).take k = h ++ [(p, y)] :=
        List.take_of_length_le (by simp; omega)
      simp only [List.length_append, List.length_singleton, next, hm, take,
        List.take_of_length_le lt.le, value]
      calc _ = M * (chance p true * value E m (h ++ [(p, true)]) +
            chance p false * value E m (h ++ [(p, false)])) := by ring
        _ ≤ _ := by
          gcongr
          exact le_iSup (fun p => chance p true * value E m (h ++ [(p, true)]) +
            chance p false * value E m (h ++ [(p, false)])) p
    · have le := not_lt.mp lt
      have z : k - (h.length + 1) = k - h.length := by omega
      simp only [List.length_append, List.length_singleton, z, List.take_append_of_le_length le]
      rw [← add_mul, chance_add, one_mul]

variable {E}

theorem ae_seeds_ne (φ : Forecaster) : ∀ᵐ u ∂seeds, ∀ n b, u n ≠ φ b := by
  simp only [ae_all_iff]
  intro n b
  have := (measurePreserving_eval_infinitePi (fun _ : ℕ => (volume : Measure I)) n).measure_preimage
    (measurableSet_singleton (φ b)).nullMeasurableSet
  rw [measure_singleton] at this
  exact measure_eq_zero_iff_ae_notMem.mp this

/-- For almost all seeds the history depends continuously on the forecaster. -/
theorem tendsto_run {φ : ℕ → Forecaster} {ψ : Forecaster} (lim : Tendsto φ atTop (𝓝 ψ))
    {u : Seeds} (ne : ∀ n b, u n ≠ ψ b) : Tendsto (fun j => run (φ j) u) atTop (𝓝 (run ψ u)) := by
  have bit (n) (b : List Bool) : ∀ᶠ j in atTop, decide (u n < φ j b) = decide (u n < ψ b) := by
    have l : Tendsto (fun j => φ j b) atTop (𝓝 (ψ b)) := (tendsto_pi_nhds.mp lim) b
    rcases lt_or_gt_of_ne (ne n b) with h | h
    · filter_upwards [l.eventually_const_lt h] with j hj
      simp [h, hj]
    · filter_upwards [l.eventually_lt_const h] with j hj
      simp [not_lt.mpr h.le, not_lt.mpr hj.le]
  have words (n) : ∀ᶠ j in atTop, word (φ j) u n = word ψ u n := by
    induction n with
    | zero => exact .of_forall fun _ => rfl
    | succ n ih =>
      filter_upwards [ih, bit n (word ψ u n)] with j h1 h2
      rw [word, word, h1, h2]
  refine tendsto_pi_nhds.mpr fun n => ?_
  have l : Tendsto (fun j => (φ j (word ψ u n), decide (u n < ψ (word ψ u n)))) atTop
      (𝓝 (run ψ u n)) := ((tendsto_pi_nhds.mp lim) _).prodMk_nhds tendsto_const_nhds
  refine l.congr' ?_
  filter_upwards [words n, bit n (word ψ u n)] with j h1 h2
  simp only [run, h1, h2]

open scoped Classical in
/-- If `E` is null for every forecaster then the chance of staying near it is uniformly small. -/
theorem exists_small (closed : IsClosed E) (null : ∀ φ, seeds (run φ ⁻¹' E) = 0) {ε : ℝ≥0∞}
    (pos : ε ≠ 0) : ∃ k, value E k [] ≤ ε := by
  by_contra! big
  have near (k) : ∃ φ, ε < ∫⁻ u, (if Live E (past (run φ u) k) then 1 else 0) ∂seeds := by
    simpa using lt_iSup_iff.mp ((big k).trans_le (value_le E k []))
  choose φ hφ using near
  obtain ⟨ψ, s, mono, lim⟩ := CompactSpace.tendsto_subseq φ
  let f (j : ℕ) (u : Seeds) : ℝ≥0∞ := if Live E (past (run (φ (s j)) u) (s j)) then 1 else 0
  have meas (j) : Measurable (f j) :=
    measurable_past (φ (s j)) (s j) fun h => if Live E h then 1 else 0
  have fatou := limsup_lintegral_le (μ := seeds) (f := f) (fun _ => 1) meas
    (fun j => .of_forall fun u => by dsimp only [f]; split <;> simp) (by simp)
  have zero : ∫⁻ u, limsup (fun j => f j u) atTop ∂seeds = 0 := by
    rw [lintegral_eq_zero_iff (.limsup meas)]
    filter_upwards [ae_seeds_ne ψ, measure_eq_zero_iff_ae_notMem.mp (null ψ)] with u ne out
    by_contra pos
    apply out
    have often : ∃ᶠ j in atTop, Live E (past (run (φ (s j)) u) (s j)) := by
      intro never
      apply pos
      have : (fun j => f j u) =ᶠ[atTop] fun _ => 0 := by
        filter_upwards [never] with j hj
        simp [f, hj]
      rw [limsup_congr this]
      simp
    -- Pick a nearby history of `E` whenever there is one.
    have pick (j) : ∃ π, (∀ i < s j, π i = run (φ (s j)) u i) ∧
        (Live E (past (run (φ (s j)) u) (s j)) → π ∈ E) := by
      by_cases l : Live E (past (run (φ (s j)) u) (s j))
      · obtain ⟨π, hπ, e⟩ := l
        rw [length_past] at e
        exact ⟨π, past_congr.mp e, fun _ => hπ⟩
      · exact ⟨_, fun _ _ => rfl, fun h => (l h).elim⟩
    choose π near mem using pick
    have l : Tendsto π atTop (𝓝 (run ψ u)) := by
      refine tendsto_pi_nhds.mpr fun i => ?_
      refine ((tendsto_pi_nhds.mp (tendsto_run lim ne)) i).congr' ?_
      filter_upwards [eventually_gt_atTop i] with j hj
      exact (near j i (hj.trans_le (mono.id_le j))).symm
    exact closed.mem_of_frequently_of_tendsto (often.mono fun j h => mem j h) l
  rw [zero] at fatou
  have : ε ≤ limsup (fun j => ∫⁻ u, f j u ∂seeds) atTop :=
    le_limsup_of_frequently_le (.of_forall fun j => (hφ (s j)).le)
  exact pos (le_zero_iff.mp (this.trans fatou))

theorem caught_of_null (closed : IsClosed E) (null : ∀ φ, seeds (run φ ⁻¹' E) = 0) :
    Caught E := by
  refine caught_of_levels fun M => ?_
  obtain ⟨k, hk⟩ := exists_small closed null (ε := (M : ℝ≥0∞)⁻¹) (by simp)
  refine ⟨survivor E k M ((mul_le_mul_right hk _).trans (ENNReal.mul_inv_le_one _)),
    fun π hπ => ⟨k, le_of_eq ?_⟩⟩
  have : Live E (past π k) := ⟨π, hπ, by rw [length_past]⟩
  simp [survivor, value, this, List.take_of_length_le]

end Closed

/-- **Caught by one trader, or null for every forecaster.** The two agree on every countable
union of closed sets of histories. -/
theorem caught_iff_null {F : ℕ → Set History} (closed : ∀ i, IsClosed (F i)) :
    Caught (⋃ i, F i) ↔ ∀ φ, seeds (run φ ⁻¹' ⋃ i, F i) = 0 :=
  ⟨fun h φ => h.null φ, fun h => .iUnion fun i => caught_of_null (closed i) fun φ =>
    measure_mono_null (Set.preimage_mono (Set.subset_iUnion F i)) (h φ)⟩

end Game
