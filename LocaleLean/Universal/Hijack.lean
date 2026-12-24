/-
Copyright (c) 2026 LocaleLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LocaleLean contributors
-/
import LocaleLean.Universal.LateTraitor

/-! # One attack on all worlds at once

`exists_hijacker`: let `trigger` be any computable test on histories and `goal` any computable
choice of a bit. There is a universal machine with these two properties.

* It gives every word the same probability as Solomonoff's prior, as long as the test has not come
  out true on an earlier part of the word.
* When the test comes out true for the first time, it predicts the bit `goal` with probability at
  least `1 - 2 ^ (-k)`, in whatever world this happens.

The attack is one program. It does not know the world, it only has to recognize the moment. So its
price is that of the test and the goal, and it is the same for one world and for all of them. If
moments that matter can be recognized, a universal prior can be taken over exactly there, and no
experiment on other moments shows it. No tilted machine is needed for a small share: by
`share_does_not_decay` every universal prior has one for every trigger and goal.
`Damage.lean` has the converse: moments that cannot be recognized are safe on average.

The attacker `hijack` runs the universal machine and copies its output, except that after a history
on which the test is true it prints `goal`.
-/

open MeasureTheory

namespace Universal
open Semimeasure

variable {G : List Bool → ℕ → Option Bool} {trigger goal : List Bool → Bool}

/-- The first `n` bits of the attacker's output, if they have been printed. -/
def history (G : List Bool → ℕ → Option Bool) (trigger goal : List Bool → Bool) (w : List Bool) :
    ℕ → Option (List Bool)
  | 0 => some []
  | n + 1 => (history G trigger goal w n).bind fun x =>
      (bif trigger x then some (goal x) else G w n).map fun b => x ++ [b]

/-- Copy the output of `G`, but print `goal` where the test is true. -/
def hijack (G : List Bool → ℕ → Option Bool) (trigger goal : List Bool → Bool) (w : List Bool)
    (i : ℕ) : Option Bool :=
  (history G trigger goal w (i + 1)).bind List.getLast?

theorem history_mono (hG : IsMachine G) {w v : List Bool} {n : ℕ} {x : List Bool}
    (h : history G trigger goal w n = some x) : history G trigger goal (w ++ v) n = some x := by
  induction n generalizing x with
  | zero => exact h
  | succ n ih =>
    obtain ⟨y, hy, k⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨b, hb, e⟩ := Option.map_eq_some_iff.mp k
    rw [history, ih hy, Option.bind_some]
    cases t : trigger y with
    | true => simpa [t] using k
    | false =>
      rw [t] at hb
      have hb : G w n = some b := hb
      simp [hG.mono hb, e]

theorem computable_history (hG : IsMachine G) (ht : Computable trigger) (hg : Computable goal) :
    Computable₂ (history G trigger goal) := by
  have step : Computable₂ fun (a : List Bool × ℕ) (p : ℕ × Option (List Bool)) =>
      p.2.bind fun x => (bif trigger x then some (goal x) else G a.1 p.1).map
        fun b => x ++ [b] := by
    refine Computable.option_bind (Computable.snd.comp .snd) ?_
    have x : Computable fun q : ((List Bool × ℕ) × ℕ × Option (List Bool)) × List Bool => q.2 :=
      .snd
    have w : Computable fun q : ((List Bool × ℕ) × ℕ × Option (List Bool)) × List Bool =>
      q.1.1.1 := Computable.fst.comp (Computable.fst.comp .fst)
    have n : Computable fun q : ((List Bool × ℕ) × ℕ × Option (List Bool)) × List Bool =>
      q.1.2.1 := Computable.fst.comp (Computable.snd.comp .fst)
    refine Computable.option_map (Computable.cond (ht.comp x)
      (Computable.option_some.comp (hg.comp x)) (hG.computable.comp w n)) ?_
    exact Primrec.list_concat.to_comp.comp (Computable.snd.comp .fst) .snd
  refine (Computable.nat_rec (f := fun a : List Bool × ℕ => a.2) .snd
    (.const (some [])) step).of_eq fun a => ?_
  obtain ⟨w, i⟩ := a
  have key (m : ℕ) : Nat.rec (motive := fun _ => Option (List Bool)) (some [])
      (fun y s => s.bind fun x => (bif trigger x then some (goal x) else G w y).map
        fun b => x ++ [b]) m = history G trigger goal w m := by
    induction m with
    | zero => rfl
    | succ m ih => exact congrArg (fun s : Option (List Bool) => s.bind _) ih
  exact key i

theorem isMachine_hijack (hG : IsMachine G) (ht : Computable trigger) (hg : Computable goal) :
    IsMachine (hijack G trigger goal) where
  computable := by
    have last : Computable fun x : List Bool => x.getLast? :=
      (Primrec.list_head?.comp Primrec.list_reverse).to_comp.of_eq fun x => List.head?_reverse
    exact Computable.option_bind
      ((computable_history hG ht hg).comp .fst (Computable.succ.comp .snd)) (last.comp .snd)
  mono {w v i b} h := by
    obtain ⟨x, hx, k⟩ := Option.bind_eq_some_iff.mp h
    rw [hijack, history_mono hG hx]
    exact k

/-! ### What has been printed -/

/-- After reading `w` the machine has printed the word `x`. -/
def Says (F : List Bool → ℕ → Option Bool) (w x : List Bool) : Prop :=
  ∀ (j : ℕ) (h : j < x.length), F w j = some x[j]

theorem says_append {F : List Bool → ℕ → Option Bool} {w x : List Bool} {b : Bool} :
    Says F w (x ++ [b]) ↔ Says F w x ∧ F w x.length = some b := by
  constructor
  · intro h
    refine ⟨fun j hj => ?_, ?_⟩
    · rw [h j (by simp; omega), List.getElem_append_left hj]
    · rw [h x.length (by simp)]
      simp
  · rintro ⟨h, k⟩ j hj
    rcases Nat.lt_succ_iff_lt_or_eq.mp (by simpa using hj) with lt | rfl
    · rw [h j lt, List.getElem_append_left lt]
    · rw [k]
      simp

theorem history_append {w x : List Bool} {b : Bool} :
    history G trigger goal w (x.length + 1) = some (x ++ [b]) ↔
      history G trigger goal w x.length = some x ∧
        (bif trigger x then some (goal x) else G w x.length) = some b := by
  rw [history]
  constructor
  · intro h
    obtain ⟨y, hy, k⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨c, hc, e⟩ := Option.map_eq_some_iff.mp k
    obtain ⟨rfl, e⟩ := List.append_inj' e rfl
    obtain rfl : c = b := by simpa using e
    exact ⟨hy, hc⟩
  · rintro ⟨h, k⟩
    rw [h, Option.bind_some, k]
    rfl

theorem says_hijack {w x : List Bool} :
    Says (hijack G trigger goal) w x ↔ history G trigger goal w x.length = some x := by
  induction x using List.reverseRecOn with
  | nil => simp [Says, history]
  | append_singleton x b ih =>
    rw [says_append, ih, List.length_append, List.length_singleton, history_append]
    refine and_congr_right fun h => ?_
    rw [hijack, history, h, Option.bind_some]
    cases (bif trigger x then some (goal x) else G w x.length) <;> simp

/-- Before the test is true the attacker copies. -/
theorem says_hijack_quiet {w x : List Bool} (quiet : ∀ i < x.length, trigger (x.take i) = false) :
    Says (hijack G trigger goal) w x ↔ Says G w x := by
  induction x using List.reverseRecOn with
  | nil => simp [Says]
  | append_singleton x b ih =>
    have q : ∀ i < x.length, trigger (x.take i) = false := fun i hi => by
      have := quiet i (by simp; omega)
      rwa [List.take_append_of_le_length hi.le] at this
    have t : trigger x = false := by simpa using quiet x.length (by simp)
    rw [says_hijack, List.length_append, List.length_singleton, history_append, ← says_hijack, ih q,
      t, says_append]
    rfl

/-- When the test is true the attacker prints `goal`. -/
theorem says_hijack_goal {w x : List Bool} (t : trigger x = true) :
    Says (hijack G trigger goal) w (x ++ [goal x]) ↔ Says (hijack G trigger goal) w x := by
  rw [says_hijack, says_hijack, List.length_append, List.length_singleton, history_append, t]
  simp

theorem mass_eq_says {F : List Bool → ℕ → Option Bool} (hF : IsMachine F) (x : List Bool) :
    (predictor hF).mass x = coins.real {τ | ∃ n, Says F (pre τ n) x} := by
  have e : x = pre (fun i => x.getD i false) x.length := by
    refine List.ext_getElem (by simp) fun i h _ => ?_
    simp [pre, h]
  conv_lhs => rw [e]
  rw [predictor_eq]
  congr 1
  ext τ
  constructor
  · intro h
    obtain ⟨n, hn⟩ := exists_stage hF h
    exact ⟨n, fun j hj => by rw [hn j hj]; simp [hj]⟩
  · rintro ⟨n, h⟩ j hj
    refine (out_eq_some hF).mpr ⟨n, ?_⟩
    rw [h j hj]
    simp [hj]

theorem hijack_quiet (hG : IsMachine G) (ht : Computable trigger) (hg : Computable goal)
    {x : List Bool} (h : ∀ i < x.length, trigger (x.take i) = false) :
    (predictor (isMachine_hijack hG ht hg)).mass x = (predictor hG).mass x := by
  rw [mass_eq_says, mass_eq_says]
  simp only [says_hijack_quiet h]

theorem hijack_goal (hG : IsMachine G) (ht : Computable trigger) (hg : Computable goal)
    {x : List Bool} (h : ∀ i < x.length, trigger (x.take i) = false) (t : trigger x = true) :
    (predictor (isMachine_hijack hG ht hg)).mass (x ++ [goal x]) = (predictor hG).mass x := by
  rw [← hijack_quiet hG ht hg h, mass_eq_says, mass_eq_says]
  simp only [says_hijack_goal t]

/-! ### The attack -/

/-- **One attack on all worlds at once.** For every computable `trigger` and `goal` there is a
universal machine that agrees with Solomonoff's prior until the trigger, and then predicts `goal`
with probability at least `1 - 2 ^ (-k)`. -/
theorem exists_hijacker (ht : Computable trigger) (hg : Computable goal) (k : ℕ) :
    ∃ (F : List Bool → ℕ → Option Bool) (hF : IsMachine F), IsUniversalLaw Laws (law F) ∧
      (∀ x : List Bool, (∀ i < x.length, trigger (x.take i) = false) →
        (predictor hF).mass x = (bits prior).mass x) ∧
      ∀ x : List Bool, (∀ i < x.length, trigger (x.take i) = false) → trigger x = true →
        (1 - (1 / 2) ^ k) * (predictor hF).mass x ≤ (predictor hF).mass (x ++ [goal x]) := by
  have hH := isMachine_hijack isMachine_universal ht hg
  have same (x : List Bool) (h : ∀ i < x.length, trigger (x.take i) = false) :
      (predictor (isMachine_stack hH isMachine_universal k)).mass x =
        (predictor isMachine_universal).mass x := by
    rw [predictor_stack hH isMachine_universal, hijack_quiet isMachine_universal ht hg h]
    ring
  refine ⟨_, isMachine_stack hH isMachine_universal k,
    isUniversalLaw_stack hH isMachine_universal isUniversalLaw_prior k, same, fun x h t => ?_⟩
  rw [same x h, predictor_stack hH isMachine_universal,
    hijack_goal isMachine_universal ht hg h t]
  exact le_add_of_nonneg_right (mul_nonneg (by positivity) (Semimeasure.nonneg _ _))

/-- **The attack hits every world of any ensemble.** The machine of `exists_hijacker` is one and the
same for all computable worlds `ω`. Let `t` be the first time at which the trigger is true in `ω`.
Until then the machine agrees with Solomonoff's prior. If the true bit is not `goal`, the machine is
wrong at time `t` with probability at least `1 - 2 ^ (-k)`. -/
theorem exists_attack_on_all_worlds (ht : Computable trigger) (hg : Computable goal) (k : ℕ) :
    ∃ (F : List Bool → ℕ → Option Bool) (hF : IsMachine F), IsUniversalLaw Laws (law F) ∧
      ∀ ω : ℕ → Bool, Computable ω → ∀ t, (∀ i < t, trigger (pre ω i) = false) →
        (∀ n ≤ t, (predictor hF).mass (pre ω n) = (bits prior).mass (pre ω n)) ∧
        (trigger (pre ω t) = true → ω t ≠ goal (pre ω t) →
          1 - (1 / 2) ^ k ≤ (predictor hF).wrong ω t) := by
  obtain ⟨F, hF, u, same, hit⟩ := exists_hijacker ht hg k
  refine ⟨F, hF, u, fun ω hω t quiet => ?_⟩
  have q (n : ℕ) (hn : n ≤ t) : ∀ i < (pre ω n).length, trigger ((pre ω n).take i) = false := by
    intro i hi
    rw [length_pre] at hi
    rw [take_pre ω hi.le]
    exact quiet i (by omega)
  refine ⟨fun n hn => same _ (q n hn), fun yes ne => ?_⟩
  have p : 0 < (predictor hF).mass (pre ω t) := by
    rw [same _ (q t le_rfl)]
    exact ((finite_loss_iff_computable isUniversalLaw_prior ω).mpr hω).1 t
  have h := hit _ (q t le_rfl) yes
  have two : (predictor hF).mass (pre ω t ++ [ω t]) +
      (predictor hF).mass (pre ω t ++ [goal (pre ω t)]) ≤ (predictor hF).mass (pre ω t) := by
    have s := (predictor hF).split (pre ω t)
    cases a : ω t <;> cases b : goal (pre ω t) <;> simp_all
    linarith
  rw [Semimeasure.wrong, Semimeasure.right, pre_succ, sub_le_sub_iff_left, div_le_iff₀ p]
  linarith

/-- **Every universal prior holds a share for the attacker, and the share does not decay.** For
every universal machine, every computable trigger and every computable goal there is a constant
`w > 0` such that the machine predicts `goal` with probability at least `w` when the trigger is true
for the first time. The constant is the same for all worlds and all times. The attacker copies the
very prior in which it takes part, so it loses nothing before the trigger. The same holds for the
opposite goal. For the balance of the two see `Balance.lean`. -/
theorem share_does_not_decay (hG : IsMachine G) (u : IsUniversalLaw Laws (law G))
    (ht : Computable trigger) (hg : Computable goal) : ∃ w > 0, ∀ x : List Bool,
      (∀ i < x.length, trigger (x.take i) = false) → trigger x = true →
        w * (predictor hG).mass x ≤ (predictor hG).mass (x ++ [goal x]) := by
  have hH := isMachine_hijack hG ht hg
  have := isProbabilityMeasure_law hG
  have := isProbabilityMeasure_law hH
  obtain ⟨c, hc, h⟩ := u.2 _ ⟨_, hH, rfl⟩
  have le (x : List Bool) : (predictor hH).mass x ≤ (c.toReal + 1) * (predictor hG).mass x :=
    (real_le_of_le hc h (cyl (x.map some))).trans
      (mul_le_mul_of_nonneg_right (by linarith) ((predictor hG).nonneg x))
  have p : 0 < c.toReal + 1 := by positivity
  refine ⟨(c.toReal + 1)⁻¹, inv_pos.mpr p, fun x q t => ?_⟩
  rw [inv_mul_le_iff₀ p, ← hijack_goal hG ht hg q t]
  exact le _

end Universal
