/-
Copyright (c) 2026 LocaleLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LocaleLean contributors
-/
import LocaleLean.Universal.Prior
import Mathlib.Probability.ConditionalProbability

/-! # The points of Solomonoff's random part are the computable sequences

If a machine prints the sequence `ω` with positive probability, then `ω` is computable
(`computable_of_law_ne_zero`). This is a theorem of de Leeuw, Moore, Shannon and Shapiro. After some
piece `w` of the tape, more than half of all continuations print `ω` (`exists_good_word`). So each
bit of `ω` can be found by a vote among the continuations of `w`.

It follows that the points of the random part of `prior` are the computable sequences
(`point_iff_computable`), and that Solomonoff's predictor has finite total loss on a sequence iff
that sequence is computable (`finite_loss_iff_computable`). Both statements hold for every universal
law in place of `prior`. There is also a part without points (`pointless_part_ne_bot`).
-/

open scoped ENNReal
open MeasureTheory TopologicalSpace SigmaSublocale SigmaValuation Filter
open Nat.Partrec (Code)

namespace Universal

/-! ### A stretch of tape after which most continuations are good -/

theorem exists_good_word {A : Set (ℕ → Bool)} (mA : MeasurableSet A) (h : coins A ≠ 0) :
    ∃ w, coins.real (cyl w) < 2 * coins.real (A ∩ cyl w) := by
  by_contra! bad
  have a0 : 0 < coins.real A := ENNReal.toReal_pos h (MeasureTheory.measure_ne_top _ _)
  let P := ProbabilityTheory.cond coins A
  have : IsProbabilityMeasure P := ProbabilityTheory.cond_isProbabilityMeasure h
  have dom : P ≤ (coins A)⁻¹ • coins := fun s =>
    mul_le_mul_right (Measure.restrict_le_self s) _
  have fin : (coins A)⁻¹ ≠ ∞ := ENNReal.inv_ne_top.mpr h
  have small (n : ℕ) (τ : ℕ → Bool) : ratio P coins n τ ≤ (2 * coins.real A)⁻¹ := by
    refine div_le_of_le_mul₀ measureReal_nonneg (by positivity) ?_
    have e : P.real (cyl (pre τ n)) = (coins.real A)⁻¹ * coins.real (A ∩ cyl (pre τ n)) := by
      rw [measureReal_def, ProbabilityTheory.cond_apply mA, ENNReal.toReal_mul, ENNReal.toReal_inv]
      rfl
    rw [e, mul_inv, mul_comm (2 : ℝ)⁻¹, mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr a0.le)
    linarith [bad (pre τ n)]
  have lim : ∀ᵐ τ ∂coins, (P.rnDeriv coins τ).toReal ≤ (2 * coins.real A)⁻¹ := by
    filter_upwards [ratio_tendsto fin dom] with τ hτ using le_of_tendsto' hτ fun n => small n τ
  have one : P.real A = 1 := by
    rw [measureReal_def, ProbabilityTheory.cond_apply_self h (MeasureTheory.measure_ne_top _ _),
      ENNReal.toReal_one]
  have ac : P ≪ coins := Measure.absolutelyContinuous_of_le_smul dom
  rw [← Measure.setIntegral_toReal_rnDeriv ac] at one
  have up := setIntegral_mono_ae (μ := coins) (s := A)
    Measure.integrable_toReal_rnDeriv.integrableOn
    (integrableOn_const (C := (2 * coins.real A)⁻¹) (MeasureTheory.measure_ne_top _ _)) lim
  rw [one, setIntegral_const, smul_eq_mul, mul_inv, mul_comm (2 : ℝ)⁻¹, ← mul_assoc,
    mul_inv_cancel₀ a0.ne'] at up
  norm_num at up

/-! ### Counting continuations -/

/-- The words of length `k`. -/
def words : ℕ → List (List Bool)
  | 0 => [[]]
  | k + 1 => (words k).map (true :: ·) ++ (words k).map (false :: ·)

/-- The number of continuations of `w` by `k` bits after which `F` prints `b` at place `i`. -/
def votes (F : List Bool → ℕ → Option Bool) (w : List Bool) (i : ℕ) (b : Bool) (k : ℕ) : ℕ :=
  ((words k).filterMap fun v => bif decide (F (w ++ v) i = some b) then some () else none).length

theorem votes_succ (F : List Bool → ℕ → Option Bool) (w : List Bool) (i : ℕ) (b : Bool) (k : ℕ) :
    votes F w i b (k + 1) = votes F (w ++ [true]) i b k + votes F (w ++ [false]) i b k := by
  simp [votes, words, List.filterMap_append, List.filterMap_map]

theorem coins_cyl (w : List Bool) : coins.real (cyl w) = (1 / 2) ^ w.length := by
  have key (w : List Bool) : coins (cyl w) = 2⁻¹ ^ w.length := by
    induction w with
    | nil => simp
    | cons b w ih =>
      have same : cons b ⁻¹' cyl (b :: w) = cyl w := by
        ext τ
        simp [cyl, pre_cons]
      have other (c : Bool) (h : c ≠ b) : cons c ⁻¹' cyl (b :: w) = ∅ := by
        ext τ
        simp [cyl, pre_cons, h]
      have m := measurableSet_cyl (b :: w)
      rw [coins_eq, half_apply, Measure.map_apply (measurable_cons _) m,
        Measure.map_apply (measurable_cons _) m]
      cases b
      · rw [same, other true (by simp), ih, measure_empty, mul_zero, zero_add, List.length_cons,
          pow_succ']
      · rw [same, other false (by simp), ih, measure_empty, mul_zero, add_zero, List.length_cons,
          pow_succ']
  rw [measureReal_def, key]
  simp

/-- The tapes on which `F` prints `b` at place `i` after `n` bits. -/
def printed (F : List Bool → ℕ → Option Bool) (i : ℕ) (b : Bool) (n : ℕ) : Set (ℕ → Bool) :=
  {τ | F (pre τ n) i = some b}

theorem measurableSet_printed (F : List Bool → ℕ → Option Bool) (i : ℕ) (b : Bool) (n : ℕ) :
    MeasurableSet (printed F i b n) :=
  firstTerms.le n _ ⟨{w | F w i = some b}, trivial, rfl⟩

theorem mass_printed (F : List Bool → ℕ → Option Bool) (i : ℕ) (b : Bool) (k : ℕ)
    (w : List Bool) : coins.real (cyl w ∩ printed F i b (w.length + k)) =
      votes F w i b k * (1 / 2) ^ (w.length + k) := by
  induction k generalizing w with
  | zero =>
    by_cases h : F w i = some b
    · have : cyl w ∩ printed F i b (w.length + 0) = cyl w :=
        Set.inter_eq_left.mpr fun τ (hτ : pre τ _ = w) => by
          change F (pre τ (w.length + 0)) i = some b
          rwa [Nat.add_zero, hτ]
      rw [this, coins_cyl]
      simp [votes, words, h]
    · have : cyl w ∩ printed F i b (w.length + 0) = ∅ :=
        Set.eq_empty_of_forall_notMem fun τ ⟨hτ, k⟩ => h (by
          have hτ : pre τ w.length = w := hτ
          change F (pre τ (w.length + 0)) i = some b at k
          rwa [Nat.add_zero, hτ] at k)
      rw [this]
      simp [votes, words, h]
  | succ k ih =>
    have split : cyl w ∩ printed F i b (w.length + (k + 1)) =
        (cyl (w ++ [true]) ∩ printed F i b (w.length + (k + 1))) ∪
          (cyl (w ++ [false]) ∩ printed F i b (w.length + (k + 1))) := by
      ext τ
      simp only [cyl_append, Set.mem_inter_iff, Set.mem_union, Set.mem_ofPred_eq]
      cases τ w.length <;> simp
    have disj : Disjoint (cyl (w ++ [true]) ∩ printed F i b (w.length + (k + 1)))
        (cyl (w ++ [false]) ∩ printed F i b (w.length + (k + 1))) := by
      refine Set.disjoint_left.mpr fun τ h h' => ?_
      rw [cyl_append] at h h'
      exact Bool.false_ne_true (h'.1.2.symm.trans h.1.2)
    have len (c : Bool) : (w ++ [c]).length + k = w.length + (k + 1) := by simp; omega
    have t := ih (w ++ [true])
    have f := ih (w ++ [false])
    rw [len] at t f
    rw [split, measureReal_union disj ((measurableSet_cyl _).inter (measurableSet_printed F i b _)),
      t, f, votes_succ]
    push_cast
    ring

/-! ### The vote -/

/-- The bit for which more than half of the continuations vote. -/
def vote (F : List Bool → ℕ → Option Bool) (w : List Bool) (i k : ℕ) : Option Bool :=
  bif decide (2 ^ k < 2 * votes F w i true k) then some true
  else bif decide (2 ^ k < 2 * votes F w i false k) then some false else none

theorem primrec_words : Primrec words := by
  refine (Primrec.nat_rec₁ (f := fun _ (l : List (List Bool)) =>
    l.map (true :: ·) ++ l.map (false :: ·)) [[]] ?_).of_eq fun k => ?_
  · have m (b : Bool) : Primrec fun a : ℕ × List (List Bool) => a.2.map (b :: ·) :=
      Primrec.list_map Primrec.snd (Primrec.list_cons.comp (Primrec.const b) Primrec.snd)
    exact Primrec.list_append.comp (m true) (m false)
  · induction k with
    | zero => rfl
    | succ k ih => rw [words, ← ih]

theorem primrec_vote (c : Code) (w : List Bool) : Primrec₂ (vote (run c) w) := by
  have two : Primrec fun k : ℕ => 2 ^ k :=
    (Primrec.nat_rec₁ (f := fun _ m => 2 * m) 1
      (Primrec.nat_double.comp Primrec.snd)).of_eq fun k => by
      induction k with
      | zero => rfl
      | succ k ih => rw [pow_succ', ← ih]
  have v (b : Bool) : Primrec fun a : ℕ × ℕ => votes (run c) w a.1 b a.2 := by
    refine Primrec.list_length.comp (Primrec.listFilterMap (primrec_words.comp .snd) ?_)
    refine Primrec.cond ?_ (.const (some ())) (.const none)
    have r : Primrec fun a : (ℕ × ℕ) × List Bool => run c (w ++ a.2) a.1.1 :=
      primrec_run.comp (.pair (.const c)
        (.pair (Primrec.list_append.comp (.const w) .snd) (Primrec.fst.comp .fst)))
    exact Primrec.eq.decide.comp r (.const (some b))
  have test (b : Bool) : Primrec fun a : ℕ × ℕ =>
      decide (2 ^ a.2 < 2 * votes (run c) w a.1 b a.2) :=
    Primrec.nat_lt.decide.comp (two.comp .snd) (Primrec.nat_double.comp (v b))
  exact Primrec.cond (test true) (.const _) (Primrec.cond (test false) (.const _) (.const _))

/-- **A sequence that a machine prints with positive probability is computable.** -/
theorem computable_of_law_ne_zero {F : List Bool → ℕ → Option Bool} (hF : IsMachine F)
    {ω : ℕ → Bool} (h : law F {fun i => some (ω i)} ≠ 0) : Computable ω := by
  obtain ⟨c, hc⟩ := exists_run hF
  have hG := isMachine_run c
  let A : Set (ℕ → Bool) := out (run c) ⁻¹' {fun i => some (ω i)}
  have mA : MeasurableSet A := measurable_out hG (measurableSet_singleton _)
  have hA : coins A ≠ 0 := by
    rwa [law, ← hc, Measure.map_apply (measurable_out hG) (measurableSet_singleton _)] at h
  obtain ⟨w, hw⟩ := exists_good_word mA hA
  have big (i k : ℕ) (b : Bool) : 2 ^ k < 2 * votes (run c) w i b k ↔
      coins.real (cyl w) < 2 * coins.real (cyl w ∩ printed (run c) i b (w.length + k)) := by
    rw [mass_printed, coins_cyl, pow_add, ← Nat.cast_lt (α := ℝ)]
    have p : (0 : ℝ) < (1 / 2) ^ w.length := by positivity
    have q : (0 : ℝ) < (1 / 2) ^ k := by positivity
    have e : (2 : ℝ) ^ k * (1 / 2) ^ k = 1 := by rw [← mul_pow]; norm_num
    push_cast
    rw [← mul_lt_mul_iff_left₀ (mul_pos p q)]
    rw [show (2 : ℝ) ^ k * ((1 / 2) ^ w.length * (1 / 2) ^ k) = (1 / 2) ^ w.length by
      rw [mul_left_comm, e, mul_one]]
    rw [mul_assoc]
  have good {τ : ℕ → Bool} (hτ : τ ∈ A) (i : ℕ) : out (run c) τ i = some (ω i) := congrFun hτ i
  have sound (i k : ℕ) (b : Bool) (hb : 2 ^ k < 2 * votes (run c) w i b k) : b = ω i := by
    by_contra ne
    rw [big] at hb
    have disj : Disjoint (cyl w ∩ printed (run c) i b (w.length + k)) (A ∩ cyl w) := by
      refine Set.disjoint_left.mpr fun τ s t => ne ?_
      have := (out_eq_some hG).mpr ⟨_, s.2⟩
      rw [good t.1] at this
      exact (Option.some.inj this).symm
    have u := measureReal_union (μ := coins) disj (mA.inter (measurableSet_cyl w))
    have l : coins.real (cyl w ∩ printed (run c) i b (w.length + k) ∪ A ∩ cyl w) ≤
        coins.real (cyl w) :=
      measureReal_mono (Set.union_subset Set.inter_subset_left Set.inter_subset_right)
    linarith
  have complete (i : ℕ) : ∃ k, 2 ^ k < 2 * votes (run c) w i (ω i) k := by
    let S : ℕ → Set (ℕ → Bool) := fun k => cyl w ∩ printed (run c) i (ω i) (w.length + k)
    have mono : Monotone S := fun m n l τ hτ =>
      ⟨hτ.1, hG.mono_pre (Nat.add_le_add_left l _) hτ.2⟩
    have sub : A ∩ cyl w ⊆ ⋃ k, S k := by
      rintro τ ⟨a, b⟩
      obtain ⟨n, hn⟩ := (out_eq_some hG).mp (good a i)
      exact Set.mem_iUnion.mpr ⟨n, b, hG.mono_pre (Nat.le_add_left n _) hn⟩
    have lim := (ENNReal.tendsto_toReal (MeasureTheory.measure_ne_top coins (⋃ k, S k))).comp
      (tendsto_measure_iUnion_atTop mono)
    have lt : coins.real (cyl w) / 2 < (coins (⋃ k, S k)).toReal := by
      have : coins.real (A ∩ cyl w) ≤ (coins (⋃ k, S k)).toReal := measureReal_mono sub
      linarith
    obtain ⟨k, hk⟩ := (lim.eventually_const_lt lt).exists
    refine ⟨k, (big i k (ω i)).mpr ?_⟩
    have hk : coins.real (cyl w) / 2 < coins.real (S k) := hk
    linarith
  have right {i k : ℕ} {b : Bool} (hb : b ∈ vote (run c) w i k) : b = ω i := by
    simp only [vote, Option.mem_def, Bool.cond_decide] at hb
    split_ifs at hb with s t
    · exact Option.some.inj hb ▸ sound i k _ s
    · exact Option.some.inj hb ▸ sound i k _ t
  have some_vote (i : ℕ) : ∃ k b, b ∈ vote (run c) w i k := by
    obtain ⟨k, hk⟩ := complete i
    refine ⟨k, ?_⟩
    simp only [vote, Option.mem_def, Bool.cond_decide]
    by_cases s : 2 ^ k < 2 * votes (run c) w i true k
    · exact ⟨true, by simp [s]⟩
    · refine ⟨false, ?_⟩
      cases e : ω i with
      | true => rw [e] at hk; exact absurd hk s
      | false => rw [e] at hk; simp [s, hk]
  refine (Partrec.rfindOpt (primrec_vote c w).to_comp).of_eq fun i => ?_
  obtain ⟨b, hb⟩ := Part.dom_iff_mem.mp (Nat.rfindOpt_dom.mpr (some_vote i))
  obtain ⟨k, hk⟩ := Nat.rfindOpt_spec hb
  rw [right hk] at hb
  exact Part.eq_some_iff.mpr hb

/-! ### Solomonoff's prior -/

/-- **The points of the random part are the computable sequences**, for every universal law. -/
theorem point_iff_computable {M : Measure (ℕ → Option Bool)} (hM : IsUniversalLaw Laws M)
    (ω : ℕ → Bool) : ofSet {fun i => some (ω i)} ≤ aeSub M ↔ Computable ω := by
  rw [singleton_le_aeSub]
  constructor
  · obtain ⟨F, hF, rfl⟩ := hM.1
    exact computable_of_law_ne_zero hF
  · intro h k
    have := hM.ac ⟨_, isMachine_print h, law_print h⟩ k
    simp at this

/-- In Simpson's terms. -/
theorem point_ran_prior_iff (ω : ℕ → Bool) :
    ofSet {fun i => some (ω i)} ≤ Random.ran (ofMeasure prior) ↔ Computable ω := by
  rw [← aeSub_eq_ran prior RegularFitted.isFitted_opens]
  exact point_iff_computable isUniversalLaw_prior ω

/-- The mass of the sequences whose first bits are printed and are those of a given word. -/
noncomputable def bits (μ : Measure (ℕ → Option Bool)) [IsProbabilityMeasure μ] :
    Semimeasure where
  mass x := μ.real (cyl (x.map some))
  nonneg _ := measureReal_nonneg
  le_one := measureReal_le_one
  split x := by
    simp only [List.map_append, List.map_cons, List.map_nil]
    rw [cyl_append, cyl_append, ← measureReal_union]
    · exact measureReal_mono (Set.union_subset Set.inter_subset_left Set.inter_subset_left)
    · refine Set.disjoint_left.mpr fun ω h k => ?_
      exact Bool.false_ne_true (Option.some.inj (h.2.symm.trans k.2))
    · exact (measurableSet_cyl _).inter (measurableSet_term _ _)

theorem map_pre (ω : ℕ → Bool) (n : ℕ) : (pre ω n).map some = pre (fun i => some (ω i)) n := by
  simp [pre, Function.comp_def]

/-- **Solomonoff's predictor learns a sequence at a finite price iff the sequence is computable.**
This holds for every universal law. -/
theorem finite_loss_iff_computable {M : Measure (ℕ → Option Bool)} [IsProbabilityMeasure M]
    (hM : IsUniversalLaw Laws M) (ω : ℕ → Bool) :
    ((∀ n, 0 < (bits M).mass (pre ω n)) ∧
      ∃ B, ∀ N, ∑ t ∈ Finset.range N, (bits M).loss ω t ≤ B) ↔ Computable ω := by
  rw [Semimeasure.loss_bounded_iff, ← point_iff_computable hM, singleton_le_aeSub,
    ← measureReal_ne_zero_iff (MeasureTheory.measure_ne_top _ _)]
  have e (n : ℕ) : (bits M).mass (pre ω n) = M.real (cyl (pre (fun i => some (ω i)) n)) := by
    rw [← map_pre]
    rfl
  simp only [e]
  exact ⟨fun ⟨w, hw, h⟩ => (hw.trans_le (ge_of_tendsto' (tendsto_cyl M _) h)).ne',
    fun h => ⟨_, measureReal_nonneg.lt_of_ne h.symm, singleton_le_cyl M _⟩⟩

/-- **All universal machines agree with `prior` in the end**, whatever machine writes the data. -/
theorem prior_merges {M : Measure (ℕ → Option Bool)} [IsProbabilityMeasure M]
    (hM : IsUniversalLaw Laws M) {F : List Bool → ℕ → Option Bool} (hF : IsMachine F) :
    ∀ᵐ ω ∂law F, Tendsto (fun n => next M ω n - next prior ω n) atTop (nhds 0) :=
  predictions_merge hM isUniversalLaw_prior ⟨F, hF, rfl⟩

/-! ### The part without points -/

/-- The machine that prints its tape. -/
theorem isMachine_copy : IsMachine fun w i => w[i]? where
  computable := Primrec.list_getElem?.to_comp
  mono {w v i b} h := by
    rw [List.getElem?_append_left (List.getElem?_eq_some_iff.mp h).1, h]

theorem law_copy_singleton (s : ℕ → Option Bool) : law (fun w i => w[i]?) {s} = 0 := by
  have o (τ : ℕ → Bool) : out (fun w i => w[i]?) τ = fun i => some (τ i) :=
    funext fun i => (out_eq_some isMachine_copy).mpr ⟨i + 1, by simp [pre]⟩
  rw [law, Measure.map_apply (measurable_out isMachine_copy) (measurableSet_singleton s)]
  by_cases h : ∃ τ : ℕ → Bool, (fun i => some (τ i)) = s
  · obtain ⟨τ, rfl⟩ := h
    refine measure_mono_null (fun σ hσ => ?_) (CantorSpace.cantorMeasure_singleton τ)
    rw [Set.mem_preimage, o] at hσ
    exact funext fun i => Option.some.inj (congrFun hσ i)
  · convert measure_empty (μ := coins)
    exact Set.eq_empty_of_forall_notMem fun σ hσ => h ⟨σ, (o σ).symm.trans hσ⟩

/-- **There is more than the computable sequences.** The part of the random part that has no points
(`pointless_part`) is not empty. It comes from machines that print coin flips. -/
theorem pointless_part_ne_bot {M : Measure (ℕ → Option Bool)} [IsProbabilityMeasure M]
    (hM : IsUniversalLaw Laws M) : aeSub (M.restrict {s | M {s} ≠ 0}ᶜ) ≠ ⊥ := by
  intro h
  have m := (countable_atoms M).measurableSet
  have r : (aeSub (M.restrict {s | M {s} ≠ 0}ᶜ)).rel ⊤ ⊥ := by rw [h]; trivial
  have z : M {s | M {s} ≠ 0}ᶜ = 0 := by
    rw [← Measure.restrict_eq_zero, ← ae_eq_bot, ← eventually_false_iff_eq_bot]
    filter_upwards [r] with s hs using hs.mp trivial
  have z' := hM.ac ⟨_, isMachine_copy, rfl⟩ z
  have c : law (fun w i => w[i]?) {s | M {s} ≠ 0} = 0 := by
    rw [← Set.biUnion_of_singleton {s | M {s} ≠ 0}, measure_biUnion_null_iff (countable_atoms M)]
    exact fun s _ => law_copy_singleton s
  have := isProbabilityMeasure_law isMachine_copy
  have t := measure_add_measure_compl (μ := law fun w i => w[i]?) m
  rw [c, z', add_zero, measure_univ] at t
  exact zero_ne_one t

end Universal
