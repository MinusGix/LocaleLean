/-
Copyright (c) 2026 LocaleLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LocaleLean contributors
-/
import LocaleLean.Universal.Damage
import LocaleLean.Universal.Hijack

/-! # The balance of attackers

At a moment that can be recognized, some programs in a universal prior predict one bit and some the
other. This file asks which side wins, and what of the answer does not depend on the machine.

* `balance_bounded`: **neither side ever wins outright.** Let `t` be a computable test. When it is
  true for the first time, every universal prior gives each bit a probability between `w` and
  `1 - w`, with one constant `w > 0` for all worlds and times.
* `exists_mirror`: **universality does not say which side is ahead.** For every universal prior
  there is another one that gives the same probabilities until the test is true, and then gives to
  each bit what the first one gives to the other bit. So whatever holds for all universal priors is
  symmetric in the two sides (`no_side_favoured`). Who wins is a property of the machine.
* `no_record_suffices`: the bound `w > 0` also holds when the test has been true exactly `n` times
  before, whatever happened at these times. The constant depends on `n`.
* `sum_wrong_le`, `wrong_tendsto_zero`: what does shift the balance is a record of such moments in
  one world. The probabilities of the wrong bit at any set of times in a world of weight `w` have a
  sum of at most `log (1 / w)`, so their average over `n` moments is at most `log (1 / w) / n`, and
  they tend to zero.
-/

open Finset

namespace Universal
open Semimeasure

/-- The predictors of all machines. -/
def Predictors : Set Semimeasure := {P | ∃ F, ∃ hF : IsMachine F, predictor hF = P}

variable {G : List Bool → ℕ → Option Bool} {t : List Bool → Bool}

/-- A machine with a universal law has a universal predictor. -/
theorem isUniversal_predictor (hG : IsMachine G) (u : IsUniversalLaw Laws (law G)) :
    IsUniversal Predictors (predictor hG) := by
  refine ⟨⟨G, hG, rfl⟩, ?_⟩
  rintro _ ⟨F, hF, rfl⟩
  have := isProbabilityMeasure_law hG
  have := isProbabilityMeasure_law hF
  obtain ⟨c, hc, h⟩ := u.2 _ ⟨F, hF, rfl⟩
  have p : 0 < c.toReal + 1 := by positivity
  refine ⟨(c.toReal + 1)⁻¹, inv_pos.mpr p, fun x => ?_⟩
  rw [inv_mul_le_iff₀ p]
  exact (real_le_of_le hc h (cyl (x.map some))).trans
    (mul_le_mul_of_nonneg_right (by linarith) ((predictor hG).nonneg x))

theorem pre_getD (x : List Bool) : pre (fun i => x.getD i false) x.length = x := by
  refine List.ext_getElem (by simp) fun i _ h => ?_
  simp [pre, h]

/-- A universal predictor rules out no word. -/
theorem mass_pos {M : Semimeasure} (u : IsUniversal Predictors M) (x : List Bool) :
    0 < M.mass x := by
  have c : Computable fun i => x.getD i false :=
    ((Primrec.list_getD false).comp (.const x) .id).to_comp
  obtain ⟨w, hw, h⟩ := u.2 _ ⟨_, isMachine_print c, rfl⟩
  have one : (world fun i => x.getD i false).mass x = 1 := by
    have := world_pre (fun i => x.getD i false) x.length
    rwa [pre_getD] at this
  have := h x
  rw [predictor_print c, one, mul_one] at this
  exact hw.trans_le this

/-! ### Counting the earlier moments -/

/-- How often the test was true on the histories of length less than `n`. -/
def count (t : List Bool → Bool) (x : List Bool) : ℕ → ℕ
  | 0 => 0
  | n + 1 => count t x n + bif t (x.take n) then 1 else 0

/-- The test is true now and was true exactly `n` times before. -/
def nth (t : List Bool → Bool) (n : ℕ) (x : List Bool) : Bool :=
  t x && decide (count t x x.length = n)

theorem computable_nth (ht : Computable t) (n : ℕ) : Computable (nth t n) := by
  have step : Computable₂ fun (x : List Bool) (p : ℕ × ℕ) =>
      p.2 + bif t (x.take p.1) then 1 else 0 := by
    refine Primrec.nat_add.to_comp.comp (Computable.snd.comp .snd) (Computable.cond ?_
      (.const 1) (.const 0))
    exact ht.comp (Primrec.list_take.to_comp.comp (Computable.fst.comp .snd) .fst)
  have c : Computable fun x : List Bool => count t x x.length := by
    refine (Computable.nat_rec (f := fun x : List Bool => x.length)
      Primrec.list_length.to_comp (.const 0) step).of_eq fun x => ?_
    generalize x.length = m
    induction m with
    | zero => rfl
    | succ m ih => exact congrArg (fun k => k + bif t (x.take m) then 1 else 0) ih
  exact Primrec.and.to_comp.comp ht ((Primrec.eq.decide.comp .id (.const n)).to_comp.comp c)

theorem count_mono (x : List Bool) : Monotone (count t x) :=
  monotone_nat_of_le_succ fun _ => Nat.le_add_right _ _

theorem count_take {x : List Bool} {i n : ℕ} (h : n ≤ i) : count t (x.take i) n = count t x n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [count, count, ih (by omega), List.take_take, min_eq_left (by omega)]

/-- The `n`-th moment comes only once. -/
theorem nth_quiet {n : ℕ} {x : List Bool} (h : count t x x.length = n) :
    ∀ i < x.length, nth t n (x.take i) = false := by
  intro i hi
  by_contra yes
  obtain ⟨a, b⟩ := (Bool.and_eq_true _ _).mp (Bool.not_eq_false _ ▸ yes)
  have b := of_decide_eq_true b
  rw [List.length_take, min_eq_left hi.le, count_take le_rfl] at b
  have c := count_mono (t := t) x (Nat.succ_le_of_lt hi)
  rw [Nat.succ_eq_add_one, count, a] at c
  simp only [Bool.cond_true] at c
  omega

/-! ### Neither side wins outright -/

/-- **No record suffices.** Let the test be true, and let it have been true exactly `n` times
before. Then every universal prior gives each bit a probability between `w` and `1 - w`, with one
constant `w > 0` for all worlds and times. -/
theorem no_record_suffices {M : Semimeasure} (u : IsUniversal Predictors M) (ht : Computable t)
    (n : ℕ) : ∃ w > 0, ∀ x : List Bool, t x = true → count t x x.length = n →
      ∀ b, w ≤ odds M x b ∧ odds M x b ≤ 1 - w := by
  have share (b : Bool) : ∃ w > 0, ∀ x : List Bool, t x = true → count t x x.length = n →
      w ≤ odds M x b := by
    obtain ⟨G, hG, rfl⟩ := u.1
    have hn := computable_nth ht n
    have hb : Computable fun _ : List Bool => b := .const b
    obtain ⟨w, hw, h⟩ := u.2 _ ⟨_, isMachine_hijack hG hn hb, rfl⟩
    refine ⟨w, hw, fun x yes c => ?_⟩
    have now : nth t n x = true := by simp [nth, yes, c]
    rw [odds, le_div_iff₀ (mass_pos u x), ← hijack_goal hG hn hb (nth_quiet c) now]
    exact h _
  obtain ⟨v, hv, hT⟩ := share true
  obtain ⟨w, hw, hF⟩ := share false
  refine ⟨min v w, lt_min hv hw, fun x yes c b => ?_⟩
  have a := (min_le_left v w).trans (hT x yes c)
  have a' := (min_le_right v w).trans (hF x yes c)
  have s : odds M x true + odds M x false ≤ 1 := by
    rw [odds, odds, ← add_div]
    exact div_le_one_of_le₀ (by linarith [M.split x]) (M.nonneg x)
  cases b
  · exact ⟨a', by linarith⟩
  · exact ⟨a, by linarith⟩

/-- Nothing has been noticed before the end of the word `x`. -/
def Quiet (t : List Bool → Bool) (x : List Bool) : Prop := ∀ i < x.length, t (x.take i) = false

theorem quiet_iff {x : List Bool} : Quiet t x ↔ count t x x.length = 0 := by
  have key (n : ℕ) : (∀ i < n, t (x.take i) = false) ↔ count t x n = 0 := by
    induction n with
    | zero => simp [count]
    | succ n ih =>
      rw [count, Nat.add_eq_zero_iff, ← ih]
      constructor
      · exact fun h => ⟨fun i hi => h i (by omega), by simp [h n (Nat.lt_succ_self n)]⟩
      · rintro ⟨h, k⟩ i hi
        rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hi | rfl
        · exact h i hi
        · cases e : t (x.take i) with
          | false => rfl
          | true => simp [e] at k
  exact key x.length

/-- **Neither side ever wins outright** when the test is true for the first time. -/
theorem balance_bounded {M : Semimeasure} (u : IsUniversal Predictors M) (ht : Computable t) :
    ∃ w > 0, ∀ x : List Bool, Quiet t x → t x = true →
      ∀ b, w ≤ odds M x b ∧ odds M x b ≤ 1 - w := by
  obtain ⟨w, hw, h⟩ := no_record_suffices u ht 0
  exact ⟨w, hw, fun x q yes => h x yes (quiet_iff.mp q)⟩

/-! ### The mirror -/

theorem quiet_append {x : List Bool} {b : Bool} :
    Quiet t (x ++ [b]) ↔ Quiet t x ∧ t x = false := by
  constructor
  · intro h
    refine ⟨fun i hi => ?_, by simpa using h x.length (by simp)⟩
    have := h i (by simp; omega)
    rwa [List.take_append_of_le_length hi.le] at this
  · rintro ⟨h, k⟩ i hi
    rcases Nat.lt_succ_iff_lt_or_eq.mp (by simpa using hi) with lt | rfl
    · rw [List.take_append_of_le_length lt.le]
      exact h i lt
    · simpa using k

/-- The first `n` bits of a word, with the bit after the first true test flipped. -/
def flipTo (t : List Bool → Bool) (x : List Bool) : ℕ → List Bool
  | 0 => []
  | n + 1 => flipTo t x n ++ [(x.getD n false).xor (nth t 0 (x.take n))]

/-- Flip the bit after the first true test. -/
def flip (t : List Bool → Bool) (x : List Bool) : List Bool := flipTo t x x.length

@[simp] theorem flip_nil : flip t [] = [] := rfl

theorem flip_append (x : List Bool) (b : Bool) :
    flip t (x ++ [b]) = flip t x ++ [b.xor (nth t 0 x)] := by
  have key (n : ℕ) (h : n ≤ x.length) : flipTo t (x ++ [b]) n = flipTo t x n := by
    induction n with
    | zero => rfl
    | succ n ih =>
      have e : (x ++ [b]).getD n false = x.getD n false := by
        simp [List.getElem?_append_left (show n < x.length by omega)]
      rw [flipTo, flipTo, ih (by omega), List.take_append_of_le_length (by omega), e]
  rw [flip, List.length_append, List.length_singleton, flipTo, key _ le_rfl, flip]
  simp

theorem length_flip (x : List Bool) : (flip t x).length = x.length := by
  induction x using List.reverseRecOn with
  | nil => rfl
  | append_singleton x b ih => simp [flip_append, ih]

theorem nth_zero {x : List Bool} : nth t 0 x = true ↔ Quiet t x ∧ t x = true := by
  rw [quiet_iff, nth, Bool.and_eq_true, decide_eq_true_iff, and_comm]

theorem flip_quiet {x : List Bool} (h : Quiet t x) : flip t x = x := by
  induction x using List.reverseRecOn with
  | nil => rfl
  | append_singleton x b ih =>
    obtain ⟨q, k⟩ := quiet_append.mp h
    rw [flip_append, ih q]
    simp [nth, k]

theorem quiet_of_flip {x : List Bool} (h : Quiet t (flip t x)) : Quiet t x := by
  induction x using List.reverseRecOn with
  | nil => exact h
  | append_singleton x b ih =>
    rw [flip_append] at h
    obtain ⟨q, k⟩ := quiet_append.mp h
    have q' := ih q
    rw [flip_quiet q'] at k
    exact quiet_append.mpr ⟨q', k⟩

theorem nth_flip (x : List Bool) : nth t 0 (flip t x) = nth t 0 x := by
  by_cases q : Quiet t x
  · rw [flip_quiet q]
  · rw [Bool.eq_iff_iff, nth_zero, nth_zero]
    exact ⟨fun h => absurd (quiet_of_flip h.1) q, fun h => absurd h.1 q⟩

theorem flip_flip (x : List Bool) : flip t (flip t x) = x := by
  induction x using List.reverseRecOn with
  | nil => rfl
  | append_singleton x b ih =>
    rw [flip_append, flip_append, ih, nth_flip]
    simp

theorem computable_flip (ht : Computable t) : Computable (flip t) := by
  have xor : Primrec₂ Bool.xor := .of_eq (f := fun a b => bif a then !b else b)
    (Primrec.cond .fst (Primrec.not.comp .snd) .snd) fun a b => by cases a <;> cases b <;> rfl
  have step : Computable₂ fun (x : List Bool) (p : ℕ × List Bool) =>
      p.2 ++ [(x.getD p.1 false).xor (nth t 0 (x.take p.1))] := by
    refine Primrec.list_concat.to_comp.comp (Computable.snd.comp .snd)
      (xor.to_comp.comp ?_ ?_)
    · exact (Primrec.list_getD false).to_comp.comp .fst (Computable.fst.comp .snd)
    · exact (computable_nth ht 0).comp
        (Primrec.list_take.to_comp.comp (Computable.fst.comp .snd) .fst)
  refine (Computable.nat_rec (f := fun x : List Bool => x.length)
    Primrec.list_length.to_comp (.const []) step).of_eq fun x => ?_
  change _ = flipTo t x x.length
  generalize x.length = m
  induction m with
  | zero => rfl
  | succ m ih =>
    exact congrArg (fun y => y ++ [(x.getD m false).xor (nth t 0 (x.take m))]) ih

/-- The machine that prints what `G` prints, with the bit after the first true test flipped. -/
def mirror (G : List Bool → ℕ → Option Bool) (t : List Bool → Bool) (w : List Bool) (i : ℕ) :
    Option Bool :=
  (history G (fun _ => false) (fun _ => false) w (i + 1)).bind fun y => (flip t y).getLast?

theorem isMachine_mirror (hG : IsMachine G) (ht : Computable t) : IsMachine (mirror G t) where
  computable := by
    have last : Computable fun x : List Bool => x.getLast? :=
      (Primrec.list_head?.comp Primrec.list_reverse).to_comp.of_eq fun x => List.head?_reverse
    exact Computable.option_bind
      ((computable_history hG (.const false) (.const false)).comp .fst (Computable.succ.comp .snd))
      (last.comp ((computable_flip ht).comp .snd))
  mono {w v i b} h := by
    obtain ⟨y, hy, k⟩ := Option.bind_eq_some_iff.mp h
    rw [mirror, history_mono hG hy]
    exact k

theorem history_copy {w x : List Bool} :
    history G (fun _ => false) (fun _ => false) w x.length = some x ↔ Says G w x := by
  rw [← says_hijack]
  exact says_hijack_quiet fun _ _ => rfl

theorem says_mirror {w x : List Bool} : Says (mirror G t) w x ↔ Says G w (flip t x) := by
  induction x using List.reverseRecOn with
  | nil => simp [Says]
  | append_singleton x b ih =>
    rw [says_append, ih, flip_append, says_append, length_flip]
    refine and_congr_right fun h => ?_
    have h' := history_copy.mpr h
    rw [length_flip] at h'
    rw [mirror, history, h', Option.bind_some]
    cases e : G w x.length with
    | none => simp
    | some c =>
      simp only [Bool.cond_false, Option.map_some, Option.bind_some, flip_append, flip_flip,
        nth_flip, List.getLast?_append, List.getLast?_singleton, Option.some_or, Option.some.injEq]
      cases b <;> cases c <;> cases nth t 0 x <;> simp

theorem mass_mirror (hG : IsMachine G) (ht : Computable t) (x : List Bool) :
    (predictor (isMachine_mirror hG ht)).mass x = (predictor hG).mass (flip t x) := by
  rw [mass_eq_says, mass_eq_says]
  simp only [says_mirror]

/-- **Universality does not say which side is ahead.** Every universal prior `M` has a mirror image
`N`, which is universal as well. The two agree on every word until the test is true. When it is true
for the first time, `N` gives to each bit the probability that `M` gives to the other one. -/
theorem exists_mirror {M : Semimeasure} (u : IsUniversal Predictors M) (ht : Computable t) :
    ∃ N, IsUniversal Predictors N ∧ (∀ x, Quiet t x → N.mass x = M.mass x) ∧
      ∀ x, Quiet t x → t x = true → ∀ b, odds N x b = odds M x (!b) := by
  obtain ⟨G, hG, rfl⟩ := u.1
  have same (x : List Bool) (q : Quiet t x) :
      (predictor (isMachine_mirror hG ht)).mass x = (predictor hG).mass x := by
    rw [mass_mirror hG ht, flip_quiet q]
  refine ⟨predictor (isMachine_mirror hG ht), ⟨⟨_, _, rfl⟩, ?_⟩, same, fun x q yes b => ?_⟩
  · rintro _ ⟨F, hF, rfl⟩
    obtain ⟨w, hw, h⟩ := u.2 _ ⟨_, isMachine_mirror hF ht, rfl⟩
    refine ⟨w, hw, fun x => ?_⟩
    have := h (flip t x)
    rwa [mass_mirror hF ht, flip_flip, ← mass_mirror hG ht] at this
  · rw [odds, odds, same x q, mass_mirror hG ht, flip_append, flip_quiet q, nth_zero.mpr ⟨q, yes⟩,
      Bool.xor_true]

/-- **No bit is favoured by all universal priors** at a first moment that can be recognized. -/
theorem no_side_favoured (ht : Computable t) {x : List Bool} (q : Quiet t x) (yes : t x = true)
    (b : Bool) : ¬ ∀ M, IsUniversal Predictors M → odds M x (!b) < odds M x b := by
  intro h
  have u := isUniversal_predictor isMachine_universal isUniversalLaw_prior
  obtain ⟨N, v, -, swap⟩ := exists_mirror u ht
  have a := h _ u
  have c := h N v
  rw [swap x q yes, swap x q yes, Bool.not_not] at c
  exact lt_asymm a c

/-! ### What a record does -/

theorem wrong_le_loss {M : Semimeasure} {ω : ℕ → Bool} (pos : ∀ n, 0 < M.mass (pre ω n)) (n : ℕ) :
    M.wrong ω n ≤ M.loss ω n := by
  have := Real.log_le_sub_one_of_pos (div_pos (pos (n + 1)) (pos n))
  unfold Semimeasure.wrong Semimeasure.loss Semimeasure.right
  linarith

/-- **A record shifts the balance.** In a world of weight `w` the probabilities of the wrong bit at
any set of times have a sum of at most `log (1 / w)`. So their average over `n` moments is at most
`log (1 / w) / n`. -/
theorem sum_wrong_le {M : Semimeasure} {ω : ℕ → Bool} {w : ℝ} (hw : 0 < w)
    (dom : ∀ n, w ≤ M.mass (pre ω n)) (I : Finset ℕ) :
    ∑ n ∈ I, M.wrong ω n ≤ Real.log (1 / w) := by
  have pos n : 0 < M.mass (pre ω n) := hw.trans_le (dom n)
  obtain ⟨N, hN⟩ := I.exists_nat_subset_range
  calc _ ≤ ∑ n ∈ I, M.loss ω n := sum_le_sum fun n _ => wrong_le_loss pos n
    _ ≤ ∑ n ∈ range N, M.loss ω n :=
      sum_le_sum_of_subset_of_nonneg hN fun n _ _ => Semimeasure.loss_nonneg n
    _ ≤ Real.log (M.mass (pre ω 0) / w) := by
      rw [range_eq_Ico]
      exact Semimeasure.sum_loss_le hw dom 0 N
    _ ≤ _ := Real.log_le_log (div_pos (pos 0) hw)
      (div_le_div_of_nonneg_right (M.mass_pre_le_one ω 0) hw.le)

/-- In every computable world the probability of the wrong bit tends to zero, for every universal
prior. -/
theorem wrong_tendsto_zero {M : Semimeasure} (u : IsUniversal Predictors M) {ω : ℕ → Bool}
    (h : Computable ω) : Filter.Tendsto (M.wrong ω) Filter.atTop (nhds 0) := by
  obtain ⟨w, hw, k⟩ := u.2 _ ⟨_, isMachine_print h, rfl⟩
  have dom (n : ℕ) : w ≤ M.mass (pre ω n) := by
    have := k (pre ω n)
    rwa [predictor_print h, world_pre, mul_one] at this
  exact (summable_of_sum_range_le (fun n => sub_nonneg.mpr (Semimeasure.right_le_one n))
    fun n => sum_wrong_le hw dom (range n)).tendsto_atTop_zero

end Universal
