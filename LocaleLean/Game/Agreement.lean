/-
Copyright (c) 2026 LocaleLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LocaleLean contributors
-/
import LocaleLean.Game.Trader

/-! # Two markets that resist traders who see both must agree

Two markets price the same answers. One trader bets at the first market's prices and one at the
second's, and both see all prices. If the squared price differences have an infinite total, one
of the two becomes infinitely rich (`disagree_rich`).

The strategy is to bet at each market as if the true chance were the average of the two prices.
Vovk's *Merging of opinions in game-theoretic probability* has sharper versions.
-/

open unitInterval ENNReal Finset

namespace Game

/-- Two prices and one answer. -/
abbrev Duel := I × I × Bool

/-- The average of two prices. -/
noncomputable def average (p q : I) : I :=
  ⟨(p + q) / 2, by linarith [p.2.1, q.2.1], by linarith [p.2.2, q.2.2]⟩

/-- A trader at one of the markets, choosing which with `side`. It sees both prices. -/
structure Duelist (side : I → I → I) where
  money : List Duel → ℝ≥0∞
  start : money [] ≤ 1
  fair (h : List Duel) (p q : I) :
    chance (side p q) true * money (h ++ [(p, q, true)]) +
      chance (side p q) false * money (h ++ [(p, q, false)]) ≤ money h

/-- The payoff when betting on the average. A price of zero for what happened pays without limit. -/
noncomputable def ratio (side : I → I → I) (r : Duel) : ℝ≥0∞ :=
  if chance (side r.1 r.2.1) r.2.2 = 0 then ∞
  else chance (average r.1 r.2.1) r.2.2 / chance (side r.1 r.2.1) r.2.2

/-- Bets at each price as if the average were the true chance. -/
noncomputable def averager (side : I → I → I) : Duelist side where
  money h := (h.map (ratio side)).prod
  start := by simp
  fair h p q := by
    have pay (y : Bool) : chance (side p q) y * ratio side (p, q, y) ≤ chance (average p q) y := by
      unfold ratio
      split_ifs with z
      · simp [z]
      · exact ENNReal.mul_div_le
    simp only [List.map_append, List.map_singleton, List.prod_append, List.prod_singleton]
    calc _ = (h.map (ratio side)).prod * (chance (side p q) true * ratio side (p, q, true) +
          chance (side p q) false * ratio side (p, q, false)) := by ring
      _ ≤ (h.map (ratio side)).prod * (chance (average p q) true + chance (average p q) false) := by
          gcongr <;> exact pay _
      _ = _ := by rw [chance_add, mul_one]

/-- What the two traders make together in one round when the prices of what happened are `a`
and `b`. -/
theorem gain {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (a1 : a ≤ 1) (b1 : b ≤ 1) :
    1 + (a - b) ^ 2 / 4 ≤ (a + b) / 2 / a * ((a + b) / 2 / b) := by
  have ab : a * b ≤ 1 := (mul_le_of_le_one_left hb.le a1).trans b1
  rw [div_mul_div_comm, le_div_iff₀ (mul_pos ha hb)]
  nlinarith [mul_nonneg (sq_nonneg (a - b)) (sub_nonneg.mpr ab)]

/-- The price of an answer as a real number. -/
def cost (p : I) (y : Bool) : ℝ := if y then p else 1 - p

theorem chance_eq (p : I) (y : Bool) : chance p y = .ofReal (cost p y) := by
  cases y <;> simp [chance, cost]

theorem cost_mem (p : I) (y : Bool) : 0 ≤ cost p y ∧ cost p y ≤ 1 := by
  have := p.2.1
  have := p.2.2
  cases y <;> simp [cost, p.2.1, p.2.2]

theorem ratio_mul (r : Duel) : .ofReal (1 + ((r.1 : ℝ) - r.2.1) ^ 2 / 4) ≤
    ratio (fun p _ => p) r * ratio (fun _ q => q) r := by
  obtain ⟨p, q, y⟩ := r
  have mid : cost (average p q) y = (cost p y + cost q y) / 2 := by
    cases y <;> (simp [cost, average]; try ring)
  have dist : ((p : ℝ) - q) ^ 2 = (cost p y - cost q y) ^ 2 := by
    cases y <;> (simp [cost]; try ring)
  obtain ⟨p0, p1⟩ := cost_mem p y
  obtain ⟨q0, q1⟩ := cost_mem q y
  simp only [ratio, chance_eq, mid, dist, ENNReal.ofReal_eq_zero]
  split_ifs with hp hq hq
  · simp
  · rw [ENNReal.top_mul]
    · exact le_top
    · exact (ENNReal.div_pos (by simp; linarith) ENNReal.ofReal_ne_top).ne'
  · rw [ENNReal.mul_top]
    · exact le_top
    · exact (ENNReal.div_pos (by simp; linarith) ENNReal.ofReal_ne_top).ne'
  · push Not at hp hq
    rw [← ENNReal.ofReal_div_of_pos hp, ← ENNReal.ofReal_div_of_pos hq,
      ← ENNReal.ofReal_mul (by positivity)]
    exact ENNReal.ofReal_le_ofReal (gain hp hq p1 q1)

/-- The first `n` rounds. -/
def duels (π : ℕ → Duel) (n : ℕ) : List Duel := (List.range n).map π

theorem together (π : ℕ → Duel) (n : ℕ) :
    .ofReal (1 + (∑ i ∈ range n, ((π i).1 - (π i).2.1 : ℝ) ^ 2) / 4) ≤
      (averager fun p _ => p).money (duels π n) * (averager fun _ q => q).money (duels π n) := by
  induction n with
  | zero => simp [averager, duels]
  | succ n ih =>
    have snoc (side) : (averager side).money (duels π (n + 1)) =
        (averager side).money (duels π n) * ratio side (π n) := by
      simp [averager, duels, List.range_succ]
    rw [snoc, snoc, mul_mul_mul_comm]
    refine le_trans ?_ (mul_le_mul' ih (ratio_mul (π n)))
    have pos : 0 ≤ ∑ i ∈ range n, ((π i).1 - (π i).2.1 : ℝ) ^ 2 := sum_nonneg fun _ _ => sq_nonneg _
    rw [← ENNReal.ofReal_mul (by positivity), sum_range_succ]
    apply ENNReal.ofReal_le_ofReal
    nlinarith [mul_nonneg pos (sq_nonneg ((π n).1 - (π n).2.1 : ℝ))]

/-- **Markets that keep disagreeing cannot both resist.** If the squared price differences have
an infinite total, one of two fixed traders becomes infinitely rich, whatever the answers are. -/
theorem disagree_rich {π : ℕ → Duel} (h : ¬ Summable fun n => ((π n).1 - (π n).2.1 : ℝ) ^ 2) :
    ⨆ n, (averager fun p _ => p).money (duels π n) = ∞ ∨
      ⨆ n, (averager fun _ q => q).money (duels π n) = ∞ := by
  by_contra! fin
  have cap : (⨆ n, (averager fun p _ => p).money (duels π n)) *
      (⨆ n, (averager fun _ q => q).money (duels π n)) ≠ ∞ := ENNReal.mul_ne_top fin.1 fin.2
  refine h (summable_of_sum_range_le (fun _ => sq_nonneg _) (c := 4 * ENNReal.toReal
    ((⨆ n, (averager fun p _ => p).money (duels π n)) *
      (⨆ n, (averager fun _ q => q).money (duels π n)))) fun n => ?_)
  have := (ENNReal.ofReal_le_iff_le_toReal cap).mp ((together π n).trans
    (mul_le_mul' (le_iSup (fun n => (averager fun p _ => p).money (duels π n)) n)
      (le_iSup (fun n => (averager fun _ q => q).money (duels π n)) n)))
  linarith

end Game
