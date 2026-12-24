/-
Copyright (c) 2026 LocaleLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LocaleLean contributors
-/
import LocaleLean.Universal.Late

/-! # Damage across an ensemble of worlds

A prior is used in many worlds. An *ensemble* is a law `Q` on sequences: it says how often the prior
is asked to continue which data. A reader who knows the ensemble, but not the world, gives the odds
`odds Q x`. What a predictor `M` loses against this reader after the history `x` is `gap Q M x`. It
is never negative.

A *stake* `s x` is attached to the moment after the history `x`. It can be read as the chance that
this is the moment that matters, given all that can be seen. The *damage* is the expected sum of all
gaps, each multiplied by its stake.

* `damage_le`: **the damage is at most the largest stake times the price of the ensemble**, the
  price being `log (1 / w)` if `M ≥ w Q`. By `damage_prior_le` the price for Solomonoff's prior is
  `c + 1` bits if the program `c` samples the ensemble. It does not depend on the number of worlds.
* `ensemble_error_le`: the same for the squared errors, as a sum over the worlds of an ensemble.
* `hidden_stakes`: if the moment that matters is equally likely to be any of `N`, the expected
  squared error at that moment is at most the price times `4 / N`.

So an attacker has to recognize the moment that matters. `Hijack.lean` shows that this is enough.
-/

open Finset

namespace Universal
namespace Semimeasure

/-! ### Sums over all words of one length -/

/-- The sum of `f (x ++ v)` over all words `v` of length `n`. -/
def sumAfter (f : List Bool → ℝ) : ℕ → List Bool → ℝ
  | 0, x => f x
  | n + 1, x => sumAfter f n (x ++ [true]) + sumAfter f n (x ++ [false])

/-- The sum of `f` over all words of length `n`. -/
def level (f : List Bool → ℝ) (n : ℕ) : ℝ := sumAfter f n []

theorem level_zero (f : List Bool → ℝ) : level f 0 = f [] := rfl

theorem level_succ (f : List Bool → ℝ) (n : ℕ) :
    level f (n + 1) = level (fun x => f (x ++ [true]) + f (x ++ [false])) n := by
  have key (n : ℕ) (x : List Bool) : sumAfter f (n + 1) x =
      sumAfter (fun x => f (x ++ [true]) + f (x ++ [false])) n x := by
    induction n generalizing x with
    | zero => rfl
    | succ n ih => rw [sumAfter, ih, ih, sumAfter]
  exact key n []

theorem level_mono {f g : List Bool → ℝ} (h : ∀ x, f x ≤ g x) (n : ℕ) : level f n ≤ level g n := by
  have key (n : ℕ) (x : List Bool) : sumAfter f n x ≤ sumAfter g n x := by
    induction n generalizing x with
    | zero => exact h x
    | succ n ih => exact add_le_add (ih _) (ih _)
  exact key n []

theorem level_sub (f g : List Bool → ℝ) (n : ℕ) :
    level (fun x => f x - g x) n = level f n - level g n := by
  have key (n : ℕ) (x : List Bool) :
      sumAfter (fun x => f x - g x) n x = sumAfter f n x - sumAfter g n x := by
    induction n generalizing x with
    | zero => rfl
    | succ n ih => simp only [sumAfter, ih]; ring
  exact key n []

theorem level_mul (a : ℝ) (f : List Bool → ℝ) (n : ℕ) :
    level (fun x => a * f x) n = a * level f n := by
  have key (n : ℕ) (x : List Bool) : sumAfter (fun x => a * f x) n x = a * sumAfter f n x := by
    induction n generalizing x with
    | zero => rfl
    | succ n ih => simp only [sumAfter, ih]; ring
  exact key n []

theorem level_sum {ι : Type*} (I : Finset ι) (f : ι → List Bool → ℝ) (n : ℕ) :
    level (fun x => ∑ i ∈ I, f i x) n = ∑ i ∈ I, level (f i) n := by
  have key (n : ℕ) (x : List Bool) :
      sumAfter (fun x => ∑ i ∈ I, f i x) n x = ∑ i ∈ I, sumAfter (f i) n x := by
    induction n generalizing x with
    | zero => rfl
    | succ n ih => simp only [sumAfter, ih, sum_add_distrib]
  exact key n []

/-! ### Odds, gaps and damage -/

/-- The probability of the next bit `b` after the history `x`. -/
noncomputable def odds (M : Semimeasure) (x : List Bool) (b : Bool) : ℝ :=
  M.mass (x ++ [b]) / M.mass x

/-- No mass is lost. -/
structure Complete (Q : Semimeasure) : Prop where
  one : Q.mass [] = 1
  split (x : List Bool) : Q.mass (x ++ [true]) + Q.mass (x ++ [false]) = Q.mass x

/-- The expected loss of `M` against `Q` at the moment after `x`, times the probability of `x`. -/
noncomputable def gap (Q M : Semimeasure) (x : List Bool) : ℝ :=
  Q.mass (x ++ [true]) * Real.log (odds Q x true / odds M x true) +
    Q.mass (x ++ [false]) * Real.log (odds Q x false / odds M x false)

/-- The expected sum of the gaps at the first `N` moments, each multiplied by its stake. -/
noncomputable def damage (Q M : Semimeasure) (s : List Bool → ℝ) (N : ℕ) : ℝ :=
  ∑ t ∈ range N, level (fun x => s x * gap Q M x) t

variable {Q M : Semimeasure} {w : ℝ}

/-- A gap is a change of `Q x * log (Q x / M x)`. -/
theorem gap_eq (hQ : Complete Q) (hw : 0 < w) (dom : ∀ x, w * Q.mass x ≤ M.mass x)
    (x : List Bool) : gap Q M x =
      Q.mass (x ++ [true]) * Real.log (Q.mass (x ++ [true]) / M.mass (x ++ [true])) +
      Q.mass (x ++ [false]) * Real.log (Q.mass (x ++ [false]) / M.mass (x ++ [false])) -
      Q.mass x * Real.log (Q.mass x / M.mass x) := by
  have term (b : Bool) : Q.mass (x ++ [b]) * Real.log (odds Q x b / odds M x b) =
      Q.mass (x ++ [b]) * Real.log (Q.mass (x ++ [b]) / M.mass (x ++ [b])) -
        Q.mass (x ++ [b]) * Real.log (Q.mass x / M.mass x) := by
    rcases (Q.nonneg (x ++ [b])).eq_or_lt with z | p
    · rw [← z]
      ring
    · have q := p.trans_le (Q.mass_append_le x b)
      have m := (mul_pos hw p).trans_le (dom _)
      have n := (mul_pos hw q).trans_le (dom _)
      rw [← mul_sub, ← Real.log_div (div_pos p m).ne' (div_pos q n).ne']
      congr 2
      unfold odds
      field_simp
  rw [gap, term, term, ← hQ.split x]
  ring

theorem sq_le_mul_log {q m : ℝ} (q0 : 0 ≤ q) (q1 : q ≤ 1) (m0 : 0 ≤ m) (m1 : m ≤ 1)
    (h : 0 < q → 0 < m) : q - m + (q - m) ^ 2 / 4 ≤ q * Real.log (q / m) := by
  rcases q0.eq_or_lt with rfl | p
  · simp only [zero_mul]
    nlinarith
  · have mp := h p
    obtain ⟨a, a0, ha⟩ : ∃ a, 0 < a ∧ a * a = q := ⟨√q, Real.sqrt_pos.mpr p, Real.mul_self_sqrt q0⟩
    obtain ⟨b, b0, hb⟩ : ∃ b, 0 < b ∧ b * b = m := ⟨√m, Real.sqrt_pos.mpr mp, Real.mul_self_sqrt m0⟩
    have l := Real.log_le_sub_one_of_pos (div_pos b0 a0)
    have e : Real.log (q / m) = -2 * Real.log (b / a) := by
      rw [← ha, ← hb, Real.log_div (mul_pos a0 a0).ne' (mul_pos b0 b0).ne',
        Real.log_mul a0.ne' a0.ne', Real.log_mul b0.ne' b0.ne', Real.log_div b0.ne' a0.ne']
      ring
    have k : 2 * (a * a) - 2 * (a * b) ≤ q * Real.log (q / m) := by
      rw [e, ← ha]
      have := mul_le_mul_of_nonneg_left l (mul_pos a0 a0).le
      have c : a * a * (b / a - 1) = a * b - a * a := by field_simp
      linarith
    have a1 : a ≤ 1 := by nlinarith
    have b1 : b ≤ 1 := by nlinarith
    have s : (q - m) ^ 2 / 4 ≤ (a - b) ^ 2 := by
      have f : (q - m) ^ 2 = (a - b) ^ 2 * (a + b) ^ 2 := by rw [← ha, ← hb]; ring
      have g : (a + b) ^ 2 ≤ 4 := by nlinarith
      rw [f]
      nlinarith [mul_le_mul_of_nonneg_left g (sq_nonneg (a - b))]
    nlinarith

theorem odds_nonneg (M : Semimeasure) (x : List Bool) (b : Bool) : 0 ≤ odds M x b :=
  div_nonneg (M.nonneg _) (M.nonneg _)

theorem odds_le_one (M : Semimeasure) (x : List Bool) (b : Bool) : odds M x b ≤ 1 :=
  div_le_one_of_le₀ (M.mass_append_le x b) (M.nonneg _)

/-- **The gap bounds the squared errors.** -/
theorem sq_error_le_gap (hQ : Complete Q) (hw : 0 < w) (dom : ∀ x, w * Q.mass x ≤ M.mass x)
    (x : List Bool) : Q.mass x * ((odds Q x true - odds M x true) ^ 2 +
      (odds Q x false - odds M x false) ^ 2) ≤ 4 * gap Q M x := by
  rcases (Q.nonneg x).eq_or_lt with z | p
  · have t (b : Bool) : Q.mass (x ++ [b]) = 0 :=
      le_antisymm ((Q.mass_append_le x b).trans z.symm.le) (Q.nonneg _)
    rw [gap, t, t, ← z]
    simp
  · have m := (mul_pos hw p).trans_le (dom x)
    have e (b : Bool) : Q.mass (x ++ [b]) = Q.mass x * odds Q x b := by
      unfold odds
      field_simp
    have k (b : Bool) := sq_le_mul_log (odds_nonneg Q x b) (odds_le_one Q x b) (odds_nonneg M x b)
      (odds_le_one M x b) fun h => div_pos ((mul_pos hw (by rw [e]; exact mul_pos p h)).trans_le
        (dom _)) m
    have sq : odds Q x true + odds Q x false = 1 := by
      rw [odds, odds, ← add_div, hQ.split, div_self p.ne']
    have sm : odds M x true + odds M x false ≤ 1 := by
      rw [odds, odds, ← add_div]
      exact div_le_one_of_le₀ (by linarith [M.split x]) m.le
    rw [gap, e, e]
    have := mul_le_mul_of_nonneg_left (add_le_add (k true) (k false)) p.le
    have := mul_nonneg p.le (sub_nonneg.mpr sm)
    nlinarith

theorem gap_nonneg (hQ : Complete Q) (hw : 0 < w) (dom : ∀ x, w * Q.mass x ≤ M.mass x)
    (x : List Bool) : 0 ≤ gap Q M x := by
  have := sq_error_le_gap hQ hw dom x
  have := mul_nonneg (Q.nonneg x) (add_nonneg (sq_nonneg (odds Q x true - odds M x true))
    (sq_nonneg (odds Q x false - odds M x false)))
  linarith

theorem level_mass (hQ : Complete Q) (n : ℕ) : level Q.mass n = 1 := by
  induction n with
  | zero => exact hQ.one
  | succ n ih => rw [level_succ, funext hQ.split, ih]

/-- The sum of all gaps is at most the price of the ensemble. -/
theorem sum_gap_le (hQ : Complete Q) (hw : 0 < w) (dom : ∀ x, w * Q.mass x ≤ M.mass x) (N : ℕ) :
    ∑ t ∈ range N, level (gap Q M) t ≤ Real.log (1 / w) := by
  let f : List Bool → ℝ := fun x => Q.mass x * Real.log (Q.mass x / M.mass x)
  have step (t : ℕ) : level (gap Q M) t = level f (t + 1) - level f t := by
    rw [level_succ, ← level_sub]
    exact congrArg (level · t) (funext fun x => gap_eq hQ hw dom x)
  have start : 0 ≤ level f 0 := by
    have m : 0 < M.mass [] := (mul_pos hw (hQ.one ▸ one_pos)).trans_le (dom [])
    change 0 ≤ Q.mass [] * Real.log (Q.mass [] / M.mass [])
    rw [hQ.one, one_mul]
    exact Real.log_nonneg ((one_le_div m).mpr M.le_one)
  have stop : level f N ≤ Real.log (1 / w) := by
    have h : level f N ≤ level (fun x => Real.log (1 / w) * Q.mass x) N := by
      refine level_mono (fun x => ?_) N
      rcases (Q.nonneg x).eq_or_lt with z | p
      · simp [f, ← z]
      · have m := (mul_pos hw p).trans_le (dom x)
        rw [mul_comm]
        refine mul_le_mul_of_nonneg_left (Real.log_le_log (div_pos p m) ?_) p.le
        rw [div_le_div_iff₀ m hw]
        linarith [dom x]
    rwa [level_mul, level_mass hQ, mul_one] at h
  rw [sum_congr rfl fun t _ => step t, sum_range_sub]
  linarith

/-- **The damage is at most the largest stake times the price of the ensemble.** -/
theorem damage_le (hQ : Complete Q) (hw : 0 < w) (dom : ∀ x, w * Q.mass x ≤ M.mass x)
    {s : List Bool → ℝ} {S : ℝ} (hS : 0 ≤ S) (hs : ∀ x, s x ≤ S) (N : ℕ) :
    damage Q M s N ≤ S * Real.log (1 / w) :=
  calc _ ≤ ∑ t ∈ range N, S * level (gap Q M) t := sum_le_sum fun t _ => by
        rw [← level_mul]
        exact level_mono (fun x => mul_le_mul_of_nonneg_right (hs x) (gap_nonneg hQ hw dom x)) t
    _ ≤ _ := by
      rw [← mul_sum]
      exact mul_le_mul_of_nonneg_left (sum_gap_le hQ hw dom N) hS

/-! ### Finitely many worlds -/

/-- The world `ω i` with probability `p i`. -/
def ensemble {ι : Type*} [Fintype ι] (p : ι → ℝ) (hp : ∀ i, 0 ≤ p i) (one : ∑ i, p i = 1)
    (ω : ι → ℕ → Bool) : Semimeasure where
  mass x := ∑ i, p i * (world (ω i)).mass x
  nonneg x := sum_nonneg fun i _ => mul_nonneg (hp i) ((world (ω i)).nonneg x)
  le_one := by
    rw [← one]
    exact sum_le_sum fun i _ => mul_le_of_le_one_right (hp i) (world (ω i)).le_one
  split x := by
    rw [← sum_add_distrib]
    refine sum_le_sum fun i _ => ?_
    rw [← mul_add]
    exact mul_le_mul_of_nonneg_left ((world (ω i)).split x) (hp i)

theorem world_append (ω : ℕ → Bool) (x : List Bool) (b : Bool) :
    (world ω).mass (x ++ [b]) = if b = ω x.length then (world ω).mass x else 0 := by
  have key : x ++ [b] = pre ω (x ++ [b]).length ↔ x = pre ω x.length ∧ b = ω x.length := by
    rw [List.length_append, List.length_singleton, pre_succ,
      List.append_eq_append_iff_of_size_eq_left (by simp)]
    simp
  simp only [world, key]
  split_ifs <;> tauto

theorem complete_world (ω : ℕ → Bool) : Complete (world ω) where
  one := world_pre ω 0
  split x := by
    rw [world_append, world_append]
    cases ω x.length <;> simp

/-- A sum over all words, weighted by one world, only sees the history of that world. -/
theorem level_world (ω : ℕ → Bool) (g : List Bool → ℝ) (n : ℕ) :
    level (fun x => (world ω).mass x * g x) n = g (pre ω n) := by
  induction n generalizing g with
  | zero =>
    change (world ω).mass (pre ω 0) * g [] = _
    rw [world_pre, one_mul, pre_zero]
  | succ n ih =>
    have e : (fun x => (world ω).mass (x ++ [true]) * g (x ++ [true]) +
        (world ω).mass (x ++ [false]) * g (x ++ [false])) =
        fun x => (world ω).mass x * g (x ++ [ω x.length]) := by
      funext x
      rw [world_append, world_append]
      cases ω x.length <;> simp
    rw [level_succ, e, ih, length_pre, pre_succ]

section Ensemble
variable {ι : Type*} [Fintype ι] {p : ι → ℝ} {hp : ∀ i, 0 ≤ p i} {one : ∑ i, p i = 1}
  {ω : ι → ℕ → Bool}

theorem complete_ensemble : Complete (ensemble p hp one ω) where
  one := by
    change ∑ i, p i * (world (ω i)).mass [] = 1
    rw [← one]
    exact sum_congr rfl fun i _ => by rw [(complete_world (ω i)).one, mul_one]
  split x := by
    change ∑ i, _ + ∑ i, _ = ∑ i, _
    rw [← sum_add_distrib]
    exact sum_congr rfl fun i _ => by rw [← mul_add, (complete_world (ω i)).split]

/-- **The price of an ensemble bounds the errors in all its worlds together.** In the world `ω i`
at time `t` the error is the difference between the probability that `M` gives to the true bit and
the one given by a reader who knows the ensemble. The errors are squared, multiplied by the stakes,
summed over the time and averaged over the worlds. -/
theorem ensemble_error_le (hw : 0 < w) (dom : ∀ x, w * (ensemble p hp one ω).mass x ≤ M.mass x)
    {s : List Bool → ℝ} {S : ℝ} (s0 : ∀ x, 0 ≤ s x) (hs : ∀ x, s x ≤ S) (N : ℕ) :
    ∑ i, p i * ∑ t ∈ range N, s (pre (ω i) t) *
      (odds (ensemble p hp one ω) (pre (ω i) t) (ω i t) - odds M (pre (ω i) t) (ω i t)) ^ 2 ≤
      4 * (S * Real.log (1 / w)) := by
  set Q := ensemble p hp one ω
  have hQ : Complete Q := complete_ensemble
  let e : List Bool → Bool → ℝ := fun x b => (odds Q x b - odds M x b) ^ 2
  have e0 x b : 0 ≤ e x b := sq_nonneg _
  have move (t : ℕ) : ∑ i, p i * (s (pre (ω i) t) * e (pre (ω i) t) (ω i t)) ≤
      4 * level (fun x => s x * gap Q M x) t := by
    have one_world (i : ι) : p i * (s (pre (ω i) t) * e (pre (ω i) t) (ω i t)) =
        level (fun x => p i * ((world (ω i)).mass x * (s x * e x (ω i x.length)))) t := by
      rw [level_mul, level_world, length_pre]
    rw [sum_congr rfl fun i _ => one_world i, ← level_sum, ← level_mul]
    refine level_mono (fun x => ?_) t
    have le (i : ι) : p i * ((world (ω i)).mass x * (s x * e x (ω i x.length))) ≤
        p i * (world (ω i)).mass x * (s x * (e x true + e x false)) := by
      rw [← mul_assoc]
      refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ?_ (s0 x))
        (mul_nonneg (hp i) ((world (ω i)).nonneg x))
      cases ω i x.length <;> simp [e0]
    refine (sum_le_sum fun i _ => le i).trans ?_
    rw [← sum_mul]
    have g := mul_le_mul_of_nonneg_left (sq_error_le_gap hQ hw dom x) (s0 x)
    calc _ = s x * (Q.mass x * (e x true + e x false)) := by
          change Q.mass x * _ = _
          ring
      _ ≤ s x * (4 * gap Q M x) := g
      _ = _ := by ring
  calc _ = ∑ t ∈ range N, ∑ i, p i * (s (pre (ω i) t) * e (pre (ω i) t) (ω i t)) := by
        rw [sum_comm]
        exact sum_congr rfl fun i _ => mul_sum _ _ _
    _ ≤ ∑ t ∈ range N, 4 * level (fun x => s x * gap Q M x) t := sum_le_sum fun t _ => move t
    _ = 4 * damage Q M s N := by rw [← mul_sum, damage]
    _ ≤ _ := mul_le_mul_of_nonneg_left
        (damage_le hQ hw dom ((s0 []).trans (hs [])) hs N) (by norm_num)

/-- **Hidden stakes.** If the moment that matters is equally likely to be any of the first `N`,
whatever has been seen, then the expected squared error at that moment is at most the price of the
ensemble times `4 / N`. -/
theorem hidden_stakes (hw : 0 < w) (dom : ∀ x, w * (ensemble p hp one ω).mass x ≤ M.mass x)
    (N : ℕ) : ∑ i, p i * ∑ t ∈ range N, 1 / N *
      (odds (ensemble p hp one ω) (pre (ω i) t) (ω i t) - odds M (pre (ω i) t) (ω i t)) ^ 2 ≤
      4 / N * Real.log (1 / w) :=
  (ensemble_error_le hw dom (s := fun _ => 1 / N) (S := 1 / N) (fun _ => by positivity)
    (fun _ => le_rfl) N).trans_eq (by ring)

end Ensemble

/-! ### Solomonoff's prior -/

/-- The prior gives the law of the program with number `c` weight `2 ^ (-(c + 1))`. -/
theorem prior_dominates (c : Nat.Partrec.Code) (x : List Bool) :
    (1 / 2) ^ (Encodable.encode c + 1) * (predictor (isMachine_run c)).mass x ≤
      (bits prior).mass x := by
  have k := law_run_le (Encodable.encode c) 0 (cyl (x.map some))
  rw [Nat.zero_add, Denumerable.ofNat_encode] at k
  have k' : law (run c) (cyl (x.map some)) ≤
      2 ^ (Encodable.encode c + 1) * prior (cyl (x.map some)) := k
  have r := ENNReal.toReal_mono (ENNReal.mul_ne_top (by simp)
    (MeasureTheory.measure_ne_top _ _)) k'
  rw [ENNReal.toReal_mul] at r
  have p : (0 : ℝ) < 2 ^ (Encodable.encode c + 1) := by positivity
  change _ * (law (run c) (cyl (x.map some))).toReal ≤ (prior (cyl (x.map some))).toReal
  rw [one_div, inv_pow, inv_mul_le_iff₀ p]
  simpa using r

/-- **The damage to Solomonoff's prior.** If the program with number `c` samples the ensemble, the
damage is at most the largest stake times `c + 1` bits, however many worlds there are. -/
theorem damage_prior_le (c : Nat.Partrec.Code) (hc : Complete (predictor (isMachine_run c)))
    {s : List Bool → ℝ} {S : ℝ} (hS : 0 ≤ S) (hs : ∀ x, s x ≤ S) (N : ℕ) :
    damage (predictor (isMachine_run c)) (bits prior) s N ≤
      S * ((Encodable.encode c + 1) * Real.log 2) := by
  refine (damage_le hc (by positivity) (prior_dominates c) hS hs N).trans_eq ?_
  rw [one_div, one_div, inv_pow, inv_inv, Real.log_pow]
  push_cast
  ring

end Semimeasure
end Universal
