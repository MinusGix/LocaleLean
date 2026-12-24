/-
Copyright (c) 2026 LocaleLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LocaleLean contributors
-/
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Order.Filter.AtTopBot.Field
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-! # How far a universal prior can be misled

A `Semimeasure` gives a mass to every finite word of bits. The mass of a word is at least the
mass of its two extensions; the rest is the probability that nothing more is printed. Solomonoff's
prior is a semimeasure that dominates, up to a constant, every semimeasure that can be computed
from below. Nothing here refers to computability. All that is used is domination.

* `sum_loss_le`: **the budget**. If the true world has weight `w`, the total loss from time `T` on
  is at most `log (M (first T bits) / w)`. Whatever misleads the predictor, on purpose or not, has
  to pay from this budget.
* `card_wrong_le`: how often a wrong bit can get probability `θ` or more.
* `stake_loss_le`: the damage is at most the budget times the largest stake. If the stakes are
  spread over many times that the attacker cannot tell apart, the average damage is small.
* `misled_by_traitor`, `safe_for_world`: the same class has one universal prior that is almost
  certainly wrong at time `T` and one that is never wrong by more than `ε`. So "the universal prior
  is malign" is not a statement about the class. By `same_before` the two give the same probability
  to every word of length at most `T`, so no test before that time tells them apart.
* `exists_fooling`: every semimeasure is fooled by some world `n` times in a row, and that world
  then has weight at most `2 ^ (-n)`. So the budget is sharp, and being wrong is not yet being
  misled by someone.
* `odds_tendsto_iff`: odds that tend to infinity along a family do so for every universal prior.
  This is a form of the question that does not depend on the machine.
-/

open Finset Filter

namespace Universal

/-- Mass on finite words of bits, with some mass possibly lost at each step. -/
@[ext] structure Semimeasure where
  /-- The mass of the sequences that extend a word. -/
  mass : List Bool → ℝ
  nonneg (x : List Bool) : 0 ≤ mass x
  le_one : mass [] ≤ 1
  split (x : List Bool) : mass (x ++ [false]) + mass (x ++ [true]) ≤ mass x

/-- The first `n` terms of a sequence. -/
def pre {α : Type*} (ω : ℕ → α) (n : ℕ) : List α := (List.range n).map ω

section Pre
variable {α : Type*}

@[simp] theorem pre_zero (ω : ℕ → α) : pre ω 0 = [] := rfl

theorem pre_succ (ω : ℕ → α) (n : ℕ) : pre ω (n + 1) = pre ω n ++ [ω n] := by
  simp [pre, List.range_succ]

@[simp] theorem length_pre (ω : ℕ → α) (n : ℕ) : (pre ω n).length = n := by simp [pre]

theorem pre_congr {ω η : ℕ → α} {n : ℕ} (h : ∀ i < n, ω i = η i) : pre ω n = pre η n :=
  List.map_congr_left fun i hi => h i (List.mem_range.mp hi)

theorem pre_inj {ω η : ℕ → α} {n : ℕ} (h : pre ω n = pre η n) : ∀ i < n, ω i = η i :=
  fun i hi => List.map_inj_left.mp h i (List.mem_range.mpr hi)

theorem take_pre (ω : ℕ → α) {m n : ℕ} (h : m ≤ n) : (pre ω n).take m = pre ω m := by
  simp [pre, ← List.map_take, List.take_range, min_eq_left h]

end Pre

namespace Semimeasure
variable (M : Semimeasure)

theorem mass_append_le (x : List Bool) (b : Bool) : M.mass (x ++ [b]) ≤ M.mass x := by
  have h := M.split x
  have h0 := M.nonneg (x ++ [false])
  have h1 := M.nonneg (x ++ [true])
  cases b <;> linarith

theorem mass_pre_anti (ω : ℕ → Bool) : Antitone fun n => M.mass (pre ω n) :=
  antitone_nat_of_succ_le fun n => by rw [pre_succ]; exact M.mass_append_le _ _

theorem mass_pre_le_one (ω : ℕ → Bool) (n : ℕ) : M.mass (pre ω n) ≤ 1 :=
  (M.mass_pre_anti ω (Nat.zero_le n)).trans M.le_one

/-- The predicted probability of the bit `ω t`, given the bits before it. -/
noncomputable def right (ω : ℕ → Bool) (t : ℕ) : ℝ :=
  M.mass (pre ω (t + 1)) / M.mass (pre ω t)

/-- The probability given to anything but the true bit. -/
noncomputable def wrong (ω : ℕ → Bool) (t : ℕ) : ℝ := 1 - M.right ω t

/-- The logarithmic loss at time `t`. -/
noncomputable def loss (ω : ℕ → Bool) (t : ℕ) : ℝ := -Real.log (M.right ω t)

variable {M} {ω : ℕ → Bool}

theorem right_le_one (t : ℕ) : M.right ω t ≤ 1 :=
  div_le_one_of_le₀ (M.mass_pre_anti ω (Nat.le_succ t)) (M.nonneg _)

theorem right_nonneg (t : ℕ) : 0 ≤ M.right ω t := div_nonneg (M.nonneg _) (M.nonneg _)

theorem loss_nonneg (t : ℕ) : 0 ≤ M.loss ω t :=
  neg_nonneg.mpr (Real.log_nonpos (right_nonneg t) (right_le_one t))

/-- **The chain rule.** -/
theorem sum_loss (pos : ∀ n, 0 < M.mass (pre ω n)) {T N : ℕ} (h : T ≤ N) :
    ∑ t ∈ Ico T N, M.loss ω t = Real.log (M.mass (pre ω T)) - Real.log (M.mass (pre ω N)) := by
  induction N, h using Nat.le_induction with
  | base => simp
  | succ N h ih =>
    rw [sum_Ico_succ_top h, ih, loss, right, Real.log_div (pos _).ne' (pos _).ne']
    ring

/-! ### The budget -/

/-- **The budget.** A world of weight `w` leaves a total loss of at most `log (M (pre ω T) / w)`
from time `T` on. -/
theorem sum_loss_le {w : ℝ} (hw : 0 < w) (dom : ∀ n, w ≤ M.mass (pre ω n)) (T N : ℕ) :
    ∑ t ∈ Ico T N, M.loss ω t ≤ Real.log (M.mass (pre ω T) / w) := by
  have pos n : 0 < M.mass (pre ω n) := hw.trans_le (dom n)
  rcases le_total T N with h | h
  · rw [sum_loss pos h, Real.log_div (pos _).ne' hw.ne']
    exact sub_le_sub_left (Real.log_le_log hw (dom N)) _
  · rw [Ico_eq_empty_of_le h, sum_empty]
    exact Real.log_nonneg ((one_le_div hw).mpr (dom T))

/-- The same for a world with chance: the loss beyond that of the true law `P` is bounded on every
single sequence. -/
theorem sum_loss_sub_le {P : Semimeasure} {w : ℝ} (hw : 0 < w)
    (dom : ∀ x, w * P.mass x ≤ M.mass x) (pos : ∀ n, 0 < P.mass (pre ω n)) {T N : ℕ}
    (h : T ≤ N) : ∑ t ∈ Ico T N, (M.loss ω t - P.loss ω t) ≤
      Real.log (M.mass (pre ω T) / (w * P.mass (pre ω T))) := by
  have posP n := mul_pos hw (pos n)
  have posM n : 0 < M.mass (pre ω n) := (posP n).trans_le (dom _)
  have k := Real.log_le_log (posP N) (dom _)
  rw [Real.log_mul hw.ne' (pos _).ne'] at k
  rw [sum_sub_distrib, sum_loss posM h, sum_loss pos h, Real.log_div (posM _).ne' (posP _).ne',
    Real.log_mul hw.ne' (pos _).ne']
  linarith

/-- At any one time the wrong bit has probability at most `1 - w / M (pre ω T)`. If the truth
already carries most of the mass, no attack is possible. -/
theorem wrong_le {w : ℝ} (hw : 0 < w) (dom : ∀ n, w ≤ M.mass (pre ω n)) (T : ℕ) :
    M.wrong ω T ≤ 1 - w / M.mass (pre ω T) :=
  sub_le_sub_left (div_le_div_of_nonneg_right (dom _) (hw.trans_le (dom T)).le) _

/-- **The damage is at most the budget times the largest stake.** With stakes `1 / k` at `k`
times, this bounds the average damage by the budget divided by `k`. -/
theorem stake_loss_le {w S : ℝ} (hw : 0 < w) (dom : ∀ n, w ≤ M.mass (pre ω n)) {s : ℕ → ℝ}
    (hs : ∀ t, s t ≤ S) (hS : 0 ≤ S) (T N : ℕ) :
    ∑ t ∈ Ico T N, s t * M.loss ω t ≤ S * Real.log (M.mass (pre ω T) / w) :=
  calc _ ≤ ∑ t ∈ Ico T N, S * M.loss ω t :=
        sum_le_sum fun t _ => mul_le_mul_of_nonneg_right (hs t) (loss_nonneg t)
    _ ≤ _ := by
      rw [← mul_sum]
      exact mul_le_mul_of_nonneg_left (sum_loss_le hw dom T N) hS

open Classical in
/-- The number of times at which the wrong bit has probability at least `θ`. -/
theorem card_wrong_le {w θ : ℝ} (hw : 0 < w) (dom : ∀ n, w ≤ M.mass (pre ω n))
    (T N : ℕ) : #{t ∈ Ico T N | θ ≤ M.wrong ω t} * -Real.log (1 - θ) ≤
      Real.log (M.mass (pre ω T) / w) := by
  have pos n : 0 < M.mass (pre ω n) := hw.trans_le (dom n)
  calc _ = ∑ t ∈ Ico T N with θ ≤ M.wrong ω t, -Real.log (1 - θ) := by
        rw [sum_const, nsmul_eq_mul]
    _ ≤ ∑ t ∈ Ico T N with θ ≤ M.wrong ω t, M.loss ω t := by
        refine sum_le_sum fun t ht => neg_le_neg (Real.log_le_log (div_pos (pos _) (pos _)) ?_)
        have h : θ ≤ 1 - M.right ω t := (mem_filter.mp ht).2
        change M.right ω t ≤ 1 - θ
        linarith
    _ ≤ ∑ t ∈ Ico T N, M.loss ω t :=
        sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun t _ _ => loss_nonneg t
    _ ≤ _ := sum_loss_le hw dom T N

/-! ### Two universal priors for the same class -/

/-- `M` lies in the class and dominates every member up to a constant. -/
def IsUniversal (C : Set Semimeasure) (M : Semimeasure) : Prop :=
  M ∈ C ∧ ∀ P ∈ C, ∃ w > 0, ∀ x, w * P.mass x ≤ M.mass x

/-- The mixture `(1 - ε) P + ε M`. -/
def mix (ε : ℝ) (h0 : 0 ≤ ε) (h1 : ε ≤ 1) (P M : Semimeasure) : Semimeasure where
  mass x := (1 - ε) * P.mass x + ε * M.mass x
  nonneg x := add_nonneg (mul_nonneg (sub_nonneg.mpr h1) (P.nonneg x)) (mul_nonneg h0 (M.nonneg x))
  le_one := by nlinarith [P.le_one, M.le_one]
  split x := by nlinarith [P.split x, M.split x]

/-- Mixing in any member of the class keeps a prior universal. -/
theorem IsUniversal.mix {C : Set Semimeasure} (hM : IsUniversal C M) {ε : ℝ} (h0 : 0 < ε)
    (h1 : ε ≤ 1) {P : Semimeasure} (mem : Semimeasure.mix ε h0.le h1 P M ∈ C) :
    IsUniversal C (Semimeasure.mix ε h0.le h1 P M) := by
  refine ⟨mem, fun Q hQ => ?_⟩
  obtain ⟨w, hw, k⟩ := hM.2 Q hQ
  refine ⟨ε * w, mul_pos h0 hw, fun x => ?_⟩
  have a := mul_le_mul_of_nonneg_left (k x) h0.le
  have b := mul_nonneg (sub_nonneg.mpr h1) (P.nonneg x)
  change ε * w * Q.mass x ≤ (1 - ε) * P.mass x + ε * M.mass x
  linarith

/-- The law of one fixed sequence. -/
def world (ω : ℕ → Bool) : Semimeasure where
  mass x := if x = pre ω x.length then 1 else 0
  nonneg x := by split_ifs <;> norm_num
  le_one := by simp
  split x := by
    have key (b : Bool) :
        x ++ [b] = pre ω (x ++ [b]).length ↔ x = pre ω x.length ∧ b = ω x.length := by
      rw [List.length_append, List.length_singleton, pre_succ,
        List.append_eq_append_iff_of_size_eq_left (by simp)]
      simp
    simp only [key]
    by_cases h : x = pre ω x.length
    · simp only [eq_true h]
      cases ω x.length <;> simp
    · simp [h]

@[simp] theorem world_pre (ω : ℕ → Bool) (n : ℕ) : (world ω).mass (pre ω n) = 1 := by
  simp [world]

theorem world_pre_eq_zero {ω η : ℕ → Bool} {i n : ℕ} (hi : i < n) (ne : ω i ≠ η i) :
    (world η).mass (pre ω n) = 0 := by
  simp only [world, length_pre, ite_eq_right_iff, one_ne_zero, imp_false]
  exact fun h => ne (pre_inj h i hi)

/-- **A universal prior that is misled at time `T`.** The traitor `η` copies the world `ω` until
time `T` and then departs from it. Give it weight `1 - ε`. -/
theorem misled_by_traitor {η : ℕ → Bool} {T : ℕ} (same : ∀ i < T, ω i = η i) (ne : ω T ≠ η T)
    {ε : ℝ} (h0 : 0 < ε) (h1 : ε < 1) :
    1 - ε ≤ (mix ε h0.le h1.le (world η) M).wrong ω T := by
  have a : (mix ε h0.le h1.le (world η) M).mass (pre ω (T + 1)) = ε * M.mass (pre ω (T + 1)) := by
    change (1 - ε) * _ + _ = _
    rw [world_pre_eq_zero (Nat.lt_succ_self T) ne, mul_zero, zero_add]
  have b : (mix ε h0.le h1.le (world η) M).mass (pre ω T) = 1 - ε + ε * M.mass (pre ω T) := by
    change (1 - ε) * _ + _ = _
    rw [pre_congr same, world_pre, mul_one]
  have m0 := M.nonneg (pre ω T)
  have m1 := M.mass_pre_le_one ω T
  have an := M.mass_pre_anti ω (Nat.le_succ T)
  rw [wrong, right, a, b]
  have : ε * M.mass (pre ω (T + 1)) / (1 - ε + ε * M.mass (pre ω T)) ≤ ε := by
    rw [div_le_iff₀ (by nlinarith)]
    have an' : M.mass (pre ω (T + 1)) ≤ M.mass (pre ω T) := an
    nlinarith [mul_nonneg h0.le (mul_nonneg (sub_nonneg.mpr h1.le) (sub_nonneg.mpr m1))]
  linarith

/-- **A universal prior that is safe for `ω`** at every time. -/
theorem safe_for_world {ε : ℝ} (h0 : 0 ≤ ε) (h1 : ε < 1) (t : ℕ) :
    (mix ε h0 h1.le (world ω) M).wrong ω t ≤ ε := by
  have e (n : ℕ) : (mix ε h0 h1.le (world ω) M).mass (pre ω n) = 1 - ε + ε * M.mass (pre ω n) := by
    change (1 - ε) * _ + _ = _
    rw [world_pre, mul_one]
  have p := sub_pos.mpr h1
  have m0 := M.nonneg (pre ω (t + 1))
  have k0 := M.nonneg (pre ω t)
  have k1 := M.mass_pre_le_one ω t
  rw [wrong, right, e, e, sub_le_comm, le_div_iff₀ (by nlinarith)]
  nlinarith [mul_nonneg h0 m0, mul_nonneg p.le (mul_nonneg h0 (sub_nonneg.mpr k1))]

/-- **No test before time `T` tells the two apart.** The prior that `misled_by_traitor` shows to be
almost certainly wrong at time `T` and the prior that `safe_for_world` shows to be safe give the
same probability to every word of length at most `T`. -/
theorem same_before {η : ℕ → Bool} {T : ℕ} (same : ∀ i < T, ω i = η i) {ε : ℝ} (h0 : 0 ≤ ε)
    (h1 : ε ≤ 1) {x : List Bool} (hx : x.length ≤ T) :
    (mix ε h0 h1 (world η) M).mass x = (mix ε h0 h1 (world ω) M).mass x := by
  have e : pre η x.length = pre ω x.length := pre_congr fun i hi => (same i (hi.trans_le hx)).symm
  simp only [mix, world, e]

/-! ### Every prior is fooled by some world -/

/-- The less likely next bit. -/
noncomputable def unlikely (M : Semimeasure) (x : List Bool) : Bool :=
  if M.mass (x ++ [false]) ≤ M.mass (x ++ [true]) then false else true

theorem mass_unlikely (x : List Bool) : M.mass (x ++ [M.unlikely x]) ≤ M.mass x / 2 := by
  have h := M.split x
  unfold unlikely
  split_ifs <;> linarith

/-- The word made of `n` unlikely bits. -/
noncomputable def foolWord (M : Semimeasure) : ℕ → List Bool
  | 0 => []
  | n + 1 => foolWord M n ++ [M.unlikely (foolWord M n)]

/-- **Every semimeasure is fooled `n` times in a row** by a world that is constant afterwards.
Such a world has weight at most `2 ^ (-n)`, as the budget demands. -/
theorem exists_fooling (M : Semimeasure) (n : ℕ) : ∃ ω : ℕ → Bool, (∀ t ≥ n, ω t = false) ∧
    (∀ t < n, 1 / 2 ≤ M.wrong ω t) ∧ ∀ w, (∀ k, w ≤ M.mass (pre ω k)) → w ≤ (1 / 2) ^ n := by
  let ω : ℕ → Bool := fun t => if t < n then M.unlikely (foolWord M t) else false
  have e (t : ℕ) (ht : t ≤ n) : pre ω t = foolWord M t := by
    induction t with
    | zero => rfl
    | succ t ih =>
      rw [pre_succ, ih (by omega)]
      simp [ω, foolWord, show t < n by omega]
  have half (t : ℕ) (ht : t < n) : M.mass (pre ω (t + 1)) ≤ M.mass (pre ω t) / 2 := by
    rw [e _ ht, e _ ht.le]
    exact mass_unlikely _
  refine ⟨ω, fun t ht => by simp [ω, Nat.not_lt.mpr ht], fun t ht => ?_, fun w hw => ?_⟩
  · have : M.right ω t ≤ 1 / 2 := by
      refine div_le_of_le_mul₀ (M.nonneg _) (by norm_num) ((half t ht).trans_eq (by ring))
    unfold wrong
    linarith
  · have k (t : ℕ) (ht : t ≤ n) : M.mass (pre ω t) ≤ (1 / 2) ^ t := by
      induction t with
      | zero => simpa using M.le_one
      | succ t ih =>
        have := half t ht
        have := ih (by omega)
        rw [pow_succ]
        linarith
    exact (hw n).trans (k n le_rfl)

/-! ### What does not depend on the machine -/

/-- **Odds that tend to infinity do so for every universal prior.** Take for `a i` the words of a
traitor and for `b i` the words of the truth. A constant factor between two machines cannot make up
for odds without bound. -/
theorem odds_tendsto_iff {C : Set Semimeasure} {M N : Semimeasure} (hM : IsUniversal C M)
    (hN : IsUniversal C N) {ι : Type*} {l : Filter ι} (a b : ι → List Bool) :
    Tendsto (fun i => M.mass (a i) / M.mass (b i)) l atTop ↔
      Tendsto (fun i => N.mass (a i) / N.mass (b i)) l atTop := by
  suffices key : ∀ {M N : Semimeasure}, IsUniversal C M → IsUniversal C N →
      Tendsto (fun i => M.mass (a i) / M.mass (b i)) l atTop →
      Tendsto (fun i => N.mass (a i) / N.mass (b i)) l atTop from ⟨key hM hN, key hN hM⟩
  intro M N hM hN h
  obtain ⟨v, hv, k⟩ := hM.2 N hN.1
  obtain ⟨w, hw, j⟩ := hN.2 M hM.1
  refine tendsto_atTop_mono' l ?_ (h.const_mul_atTop (mul_pos hw hv))
  filter_upwards [h.eventually_gt_atTop 0] with i hi
  have mb : 0 < M.mass (b i) := (M.nonneg _).lt_of_ne fun e => by simp [← e] at hi
  have nb : 0 < N.mass (b i) := (mul_pos hw mb).trans_le (j _)
  rw [← mul_div_assoc, div_le_div_iff₀ mb nb]
  calc w * v * M.mass (a i) * N.mass (b i) = (w * M.mass (a i)) * (v * N.mass (b i)) := by ring
    _ ≤ N.mass (a i) * M.mass (b i) :=
      mul_le_mul (j _) (k _) (mul_nonneg hv.le (N.nonneg _)) (N.nonneg _)

end Semimeasure
end Universal
