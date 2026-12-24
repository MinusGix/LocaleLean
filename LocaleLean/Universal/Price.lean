/-
Copyright (c) 2026 LocaleLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LocaleLean contributors
-/
import LocaleLean.Universal.Compose
import Mathlib.Analysis.SpecialFunctions.Log.Base

/-! # How lopsided a universal prior can be

The `price` of a program `c` in a universal prior `M` is the number of bits that `M` needs for the
number of `c`. Two universal priors give the same prices up to a constant (`price_invariant`).

* `price_bound`, `lopsided_le`: **a universal prior is lopsided by at most the price of the
  trigger.** If the program `c` decides a test, then at the first time the test is true the odds
  between the two bits are at most `2 ^ (price c + C)`. The constant `C` belongs to the machine. It
  is the same for all tests, all worlds and all times.
* `price_sharp`: **the bound is sharp.** After `n` zeros the bit `1` has a probability of at most a
  constant times `2 ^ (-price c)`, where `c` decides the test "these are exactly `n` zeros".

So if a machine is tilted by `r` bits at a trigger of price `p`, its constant `C` is at least
`r - p`. The constant measures how hard it is for the machine to run an attacker on a copy of
itself. Note that a trigger of 20 bits already allows odds of a million to one.
-/

open Encodable Denumerable
open Nat.Partrec (Code)

namespace Universal
open Semimeasure

/-! ### Tests given by programs -/

/-- The program `c` decides the test `t`. -/
def Decides (c : Code) (t : List Bool → Bool) : Prop :=
  ∀ x, Code.eval c (encode x) = Part.some (encode (t x))

/-- The answer of the program after `n` steps, if there is one. -/
def ask (c : Code) (n : ℕ) (x : List Bool) : Option Bool :=
  (Code.evaln n c (encode x)).bind (decode (α := Bool))

theorem ask_mono {c : Code} {m n : ℕ} {x : List Bool} {r : Bool} (h : m ≤ n)
    (k : ask c m x = some r) : ask c n x = some r := by
  obtain ⟨a, ha, e⟩ := Option.bind_eq_some_iff.mp k
  exact Option.bind_eq_some_iff.mpr ⟨a, Code.evaln_mono h ha, e⟩

theorem ask_sound {c : Code} {t : List Bool → Bool} (hc : Decides c t) {n : ℕ} {x : List Bool}
    {r : Bool} (h : ask c n x = some r) : r = t x := by
  obtain ⟨a, ha, e⟩ := Option.bind_eq_some_iff.mp h
  have := Code.evaln_sound (Option.mem_def.mpr ha)
  rw [hc, Part.mem_some_iff] at this
  subst this
  rw [encodek] at e
  exact (Option.some.inj e).symm

theorem ask_complete {c : Code} {t : List Bool → Bool} (hc : Decides c t) (x : List Bool) :
    ∃ n, ask c n x = some (t x) := by
  obtain ⟨n, hn⟩ := Code.evaln_complete.mp
    (show encode (t x) ∈ Code.eval c (encode x) by rw [hc]; exact Part.mem_some _)
  exact ⟨n, by rw [ask, Option.mem_def.mp hn]; exact encodek _⟩

/-- The answer of the program with number `c` after `n` steps. -/
def answer (c n : ℕ) (x : List Bool) : Option Bool := ask (ofNat Code c) n x

theorem answer_encode (c : Code) (n : ℕ) (x : List Bool) : answer (encode c) n x = ask c n x := by
  rw [answer, ofNat_encode]

theorem answer_mono {c m n : ℕ} {x : List Bool} {r : Bool} (h : m ≤ n)
    (k : answer c m x = some r) : answer c n x = some r := ask_mono h k

theorem computable_answer : Computable fun q : ℕ × ℕ × List Bool => answer q.1 q.2.1 q.2.2 := by
  refine Computable.option_bind (f := fun q : ℕ × ℕ × List Bool =>
    Code.evaln q.2.1 (ofNat Code q.1) (encode q.2.2)) ?_ (Computable.decode.comp .snd)
  exact (Code.primrec_evaln.comp (.pair (.pair (Primrec.fst.comp .snd)
    ((Primrec.ofNat Code).comp .fst)) (Primrec.encode.comp (Primrec.snd.comp .snd)))).to_comp

variable {G : List Bool → ℕ → Option Bool}

/-- The first `n` bits of the attacker that waits for the answers of the program with number `c`. -/
def waiting (G : List Bool → ℕ → Option Bool) (b : Bool) (c : ℕ) (w : List Bool) :
    ℕ → Option (List Bool)
  | 0 => some []
  | n + 1 => (waiting G b c w n).bind fun x => (answer c w.length x).bind fun r =>
      (bif r then some b else G w n).map fun d => x ++ [d]

/-- Copy the output of `G`, but print `b` where the program with number `c` answers yes. -/
def attack (G : List Bool → ℕ → Option Bool) (b : Bool) (c : ℕ) (w : List Bool) (i : ℕ) :
    Option Bool :=
  (waiting G b c w (i + 1)).bind List.getLast?

theorem waiting_mono (hG : IsMachine G) {b : Bool} {c : ℕ} {w v : List Bool} {n : ℕ}
    {x : List Bool} (h : waiting G b c w n = some x) : waiting G b c (w ++ v) n = some x := by
  induction n generalizing x with
  | zero => exact h
  | succ n ih =>
    obtain ⟨y, hy, k⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨r, hr, k⟩ := Option.bind_eq_some_iff.mp k
    obtain ⟨d, hd, e⟩ := Option.map_eq_some_iff.mp k
    have hr' := answer_mono (n := (w ++ v).length) (by rw [List.length_append]; omega) hr
    rw [waiting, ih hy, Option.bind_some, hr', Option.bind_some]
    cases r with
    | true => exact k
    | false =>
      have hd : G w n = some d := hd
      simp [hG.mono hd, e]

/-- One step of `waiting`, in any context `α`. -/
theorem computable_step {α : Type*} [Primcodable α] (b : Bool) {o : α → Option (List Bool)}
    {A : α → List Bool → Option Bool} {g : α → Option Bool} (ho : Computable o)
    (hA : Computable₂ A) (hg : Computable g) : Computable fun a => (o a).bind fun x =>
      (A a x).bind fun r => (bif r then some b else g a).map fun d => x ++ [d] := by
  have bit : Computable fun q : (α × List Bool) × Bool => bif q.2 then some b else g q.1.1 :=
    Computable.cond .snd (.const (some b)) (hg.comp (Computable.fst.comp .fst))
  have put : Computable₂ fun (q : (α × List Bool) × Bool) (d : Bool) => q.1.2 ++ [d] :=
    Primrec.list_concat.to_comp.comp (Computable.snd.comp (Computable.fst.comp .fst)) .snd
  have print : Computable₂ fun (q : α × List Bool) (r : Bool) =>
      (bif r then some b else g q.1).map fun d => q.2 ++ [d] := Computable.option_map bit put
  have both : Computable₂ fun (a : α) (x : List Bool) => (A a x).bind fun r =>
      (bif r then some b else g a).map fun d => x ++ [d] := Computable.option_bind hA print
  exact Computable.option_bind ho both

/-- The context of a step: the number, the tape and the place, then the last place and the
history. -/
abbrev Context : Type := (ℕ × List Bool × ℕ) × ℕ × Option (List Bool)

theorem computable_asked : Computable₂ fun (q : Context) (x : List Bool) =>
    answer q.1.1 q.1.2.1.length x := by
  have a : Computable fun q : Context × List Bool => q.1.1 := Computable.fst.comp Computable.fst
  have w : Computable fun a : ℕ × List Bool × ℕ => a.2.1 := Computable.fst.comp Computable.snd
  have c : Computable fun a : ℕ × List Bool × ℕ => a.1 := Computable.fst
  have x : Computable fun q : Context × List Bool => q.2 := Computable.snd
  have l := Computable.list_length.comp (w.comp a)
  have h := computable_answer.comp ((c.comp a).pair (l.pair x))
  exact h.of_eq fun _ => rfl

theorem computable_copied (hG : IsMachine G) :
    Computable fun q : Context => G q.1.2.1 q.2.1 := by
  have a : Computable fun q : Context => q.1 := Computable.fst
  have w : Computable fun a : ℕ × List Bool × ℕ => a.2.1 := Computable.fst.comp Computable.snd
  have p : Computable fun q : Context => q.2 := Computable.snd
  have n : Computable fun p : ℕ × Option (List Bool) => p.1 := Computable.fst
  have h := hG.computable.comp (w.comp a) (n.comp p)
  exact h.of_eq fun _ => rfl

theorem computable_waiting (hG : IsMachine G) (b : Bool) :
    Computable₂ fun (a : ℕ × List Bool × ℕ) (n : ℕ) => waiting G b a.1 a.2.1 n := by
  have step : Computable fun q : Context => q.2.2.bind fun x =>
      (answer q.1.1 q.1.2.1.length x).bind fun r =>
        (bif r then some b else G q.1.2.1 q.2.1).map fun d => x ++ [d] := by
    have p : Computable fun q : Context => q.2 := Computable.snd
    have o : Computable fun p : ℕ × Option (List Bool) => p.2 := Computable.snd
    have h := computable_step b (o.comp p) computable_asked (computable_copied hG)
    exact h.of_eq fun _ => rfl
  have step' : Computable₂ fun (q : (ℕ × List Bool × ℕ) × ℕ) (p : ℕ × Option (List Bool)) =>
      p.2.bind fun x => (answer q.1.1 q.1.2.1.length x).bind fun r =>
        (bif r then some b else G q.1.2.1 p.1).map fun d => x ++ [d] := by
    have q : Computable fun z : ((ℕ × List Bool × ℕ) × ℕ) × ℕ × Option (List Bool) => z.1 :=
      Computable.fst
    have a : Computable fun q : (ℕ × List Bool × ℕ) × ℕ => q.1 := Computable.fst
    have p : Computable fun z : ((ℕ × List Bool × ℕ) × ℕ) × ℕ × Option (List Bool) => z.2 :=
      Computable.snd
    have h := step.comp ((a.comp q).pair p)
    exact h.of_eq fun _ => rfl
  have n : Computable fun q : (ℕ × List Bool × ℕ) × ℕ => q.2 := Computable.snd
  have start : Computable fun _ : (ℕ × List Bool × ℕ) × ℕ => some ([] : List Bool) :=
    Computable.const _
  have h := Computable.nat_rec n start step'
  refine h.of_eq fun q => ?_
  obtain ⟨⟨c, w, i⟩, n⟩ := q
  induction n with
  | zero => rfl
  | succ n ih => exact congrArg (fun s : Option (List Bool) => s.bind _) ih

theorem isFamily_attack (hG : IsMachine G) (b : Bool) : IsFamily (attack G b) where
  computable := by
    have last : Computable fun x : List Bool => x.getLast? :=
      (Primrec.list_head?.comp Primrec.list_reverse).to_comp.of_eq fun x => List.head?_reverse
    have place : Computable fun a : ℕ × List Bool × ℕ => a.2.2 + 1 :=
      Computable.succ.comp (Computable.snd.comp Computable.snd)
    exact Computable.option_bind ((computable_waiting hG b).comp .id place) (last.comp .snd)
  mono {c w v i d} h := by
    obtain ⟨x, hx, k⟩ := Option.bind_eq_some_iff.mp h
    rw [attack, waiting_mono hG hx]
    exact k

/-- Waiting for the answers does not change what is printed in the end. -/
theorem exists_waiting (hG : IsMachine G) {c : Code} {t : List Bool → Bool} (hc : Decides c t)
    (b : Bool) (τ : ℕ → Bool) (k : ℕ) (x : List Bool) :
    (∃ n, waiting G b (encode c) (pre τ n) k = some x) ↔
      ∃ n, history G t (fun _ => b) (pre τ n) k = some x := by
  constructor
  · rintro ⟨n, h⟩
    refine ⟨n, ?_⟩
    induction k generalizing x with
    | zero => exact h
    | succ k ih =>
      obtain ⟨y, hy, h⟩ := Option.bind_eq_some_iff.mp h
      obtain ⟨r, hr, h⟩ := Option.bind_eq_some_iff.mp h
      rw [answer_encode] at hr
      rw [history, ih y hy, Option.bind_some, ← ask_sound hc hr]
      exact h
  · rintro ⟨n, h⟩
    induction k generalizing x with
    | zero => exact ⟨n, h⟩
    | succ k ih =>
      obtain ⟨y, hy, h⟩ := Option.bind_eq_some_iff.mp h
      obtain ⟨m, hm⟩ := ih y hy
      obtain ⟨s, hs⟩ := ask_complete hc y
      let N := max (max n m) s
      have ext {j : ℕ} (hj : j ≤ N) : pre τ N = pre τ j ++ (pre τ N).drop j := by
        rw [← take_pre τ hj, List.take_append_drop]
      have hm' : waiting G b (encode c) (pre τ N) k = some y := by
        rw [ext ((le_max_right n m).trans (le_max_left _ s))]
        exact waiting_mono hG hm
      refine ⟨N, ?_⟩
      rw [waiting, hm', Option.bind_some, answer_encode, length_pre,
        ask_mono (le_max_right (max n m) s) hs, Option.bind_some]
      cases e : t y with
      | true => simpa [e] using h
      | false =>
        rw [e] at h
        obtain ⟨d, hd, h⟩ := Option.map_eq_some_iff.mp h
        have hd : G (pre τ n) k = some d := hd
        have hd' := hG.mono_pre ((le_max_left n m).trans (le_max_left _ s)) hd
        change (G (pre τ N) k).map _ = some x
        rw [hd', Option.map_some, h]

theorem predictor_congr {F H : List Bool → ℕ → Option Bool} (hF : IsMachine F) (hH : IsMachine H)
    (h : out F = out H) (x : List Bool) : (predictor hF).mass x = (predictor hH).mass x := by
  change (law F).real _ = (law H).real _
  rw [law, law, h]

theorem mass_attack (hG : IsMachine G) {c : Code} {t : List Bool → Bool} (hc : Decides c t)
    (ht : Computable t) (b : Bool) (x : List Bool) :
    (predictor ((isFamily_attack hG b).machine (encode c))).mass x =
      (predictor (isMachine_hijack hG ht (.const b))).mass x := by
  refine predictor_congr _ _ (funext fun τ => out_congr ((isFamily_attack hG b).machine _)
    (isMachine_hijack hG ht (.const b)) fun i d => ?_) x
  simp only [attack, hijack, Option.bind_eq_some_iff]
  rw [exists_comm, exists_comm (α := ℕ)]
  refine exists_congr fun y => ?_
  rw [exists_and_right, exists_and_right, exists_waiting hG hc]

theorem Decides.computable {c : Code} {t : List Bool → Bool} (hc : Decides c t) :
    Computable t := by
  have h : Partrec fun x : List Bool => (Code.eval c (encode x)).bind fun n =>
      (Part.ofOption (decode (α := Bool) n) : Part Bool) := by
    refine Partrec.bind (Code.eval_part.comp (.const c) .encode) ?_
    exact Computable.ofOption (Computable.decode.comp .snd)
  refine h.of_eq fun x => ?_
  rw [hc, Part.bind_some, encodek]
  rfl

/-! ### The bound -/

/-- **A universal prior is lopsided by at most the price of the trigger.** There is one constant
`w > 0` for all programs `c`. If `c` decides a test, then at the first time the test is true both
bits have a probability of at least `w` times the mass of `announce c`. -/
theorem price_bound {M : Semimeasure} (u : IsUniversal Predictors M) : ∃ w > 0,
    ∀ (c : Code) (t : List Bool → Bool), Decides c t → ∀ x, Quiet t x → t x = true → ∀ b,
      w * M.mass (announce (encode c)) ≤ odds M x b ∧
      odds M x b ≤ 1 - w * M.mass (announce (encode c)) := by
  obtain ⟨G, hG, rfl⟩ := u.1
  have share (b : Bool) : ∃ w > 0, ∀ (c : Code) (t : List Bool → Bool), Decides c t → ∀ x,
      Quiet t x → t x = true →
        w * (predictor hG).mass (announce (encode c)) ≤ odds (predictor hG) x b := by
    obtain ⟨w, hw, h⟩ := compose u (isFamily_attack hG b)
    refine ⟨w, hw, fun c t hc x q yes => ?_⟩
    have k := h (encode c) (x ++ [b])
    have g := hijack_goal hG hc.computable (.const b) q yes
    rw [mass_attack hG hc hc.computable b, g] at k
    rwa [odds, le_div_iff₀ (mass_pos u x)]
  obtain ⟨v, hv, hT⟩ := share true
  obtain ⟨w, hw, hF⟩ := share false
  refine ⟨min v w, lt_min hv hw, fun c t hc x q yes b => ?_⟩
  have n := (predictor hG).nonneg (announce (encode c))
  have a := (mul_le_mul_of_nonneg_right (min_le_left v w) n).trans (hT c t hc x q yes)
  have a' := (mul_le_mul_of_nonneg_right (min_le_right v w) n).trans (hF c t hc x q yes)
  have s : odds (predictor hG) x true + odds (predictor hG) x false ≤ 1 := by
    rw [odds, odds, ← add_div]
    exact div_le_one_of_le₀ (by linarith [(predictor hG).split x]) ((predictor hG).nonneg x)
  cases b
  · exact ⟨a', by linarith⟩
  · exact ⟨a, by linarith⟩

/-- The number of bits that `M` needs for the number of the program `c`. -/
noncomputable def price (M : Semimeasure) (c : Code) : ℝ :=
  -Real.logb 2 (M.mass (announce (encode c)))

theorem two_rpow_price {M : Semimeasure} (u : IsUniversal Predictors M) (c : Code) :
    (2 : ℝ) ^ price M c = (M.mass (announce (encode c)))⁻¹ := by
  rw [price, Real.rpow_neg two_pos.le, Real.rpow_logb two_pos (by norm_num) (mass_pos u _)]

/-- The same as odds: one bit is ahead of the other by a factor of at most `2 ^ (price M c + C)`. -/
theorem lopsided_le {M : Semimeasure} (u : IsUniversal Predictors M) : ∃ C : ℝ,
    ∀ (c : Code) (t : List Bool → Bool), Decides c t → ∀ x, Quiet t x → t x = true → ∀ b,
      odds M x b / odds M x (!b) ≤ 2 ^ (price M c + C) := by
  obtain ⟨w, hw, h⟩ := price_bound u
  refine ⟨-Real.logb 2 w, fun c t hc x q yes b => ?_⟩
  have p := mul_pos hw (mass_pos u (announce (encode c)))
  rw [Real.rpow_add two_pos, two_rpow_price u, Real.rpow_neg two_pos.le,
    Real.rpow_logb two_pos (by norm_num) hw, ← mul_inv, mul_comm _ w, ← one_div]
  exact div_le_div₀ zero_le_one (odds_le_one M x b) p (h c t hc x q yes (!b)).1

/-- **Prices do not depend on the machine**, up to a constant. -/
theorem price_invariant {M N : Semimeasure} (u : IsUniversal Predictors M)
    (v : IsUniversal Predictors N) : ∃ C : ℝ, ∀ c, price M c ≤ price N c + C := by
  obtain ⟨w, hw, h⟩ := u.2 N v.1
  refine ⟨-Real.logb 2 w, fun c => ?_⟩
  have n := mass_pos v (announce (encode c))
  have k := Real.logb_le_logb_of_le one_lt_two (mul_pos hw n) (h (announce (encode c)))
  rw [Real.logb_mul hw.ne' n.ne'] at k
  unfold price
  linarith

/-! ### The bound is sharp -/

/-- A number computed from `n` costs at most a constant more than `n`. -/
theorem announce_comp {M : Semimeasure} (u : IsUniversal Predictors M) {f : ℕ → ℕ}
    (hf : Computable f) : ∃ w > 0, ∀ n, w * M.mass (announce n) ≤ M.mass (announce (f n)) := by
  have hK : IsFamily fun n _ i => some (headed never (f n) i) :=
    ⟨Computable.option_some.comp ((computable_headed computable_never).comp (hf.comp .fst)
      (Computable.snd.comp .snd)), fun h => h⟩
  obtain ⟨w, hw, h⟩ := compose u hK
  refine ⟨w, hw, fun n => ?_⟩
  have c : Computable (headed never (f n)) :=
    (computable_headed computable_never).comp (.const _) .id
  have := h n (announce (f n))
  have one : (world (headed never (f n))).mass (announce (f n)) = 1 := world_pre _ _
  rwa [predictor_congr (hK.machine n) (isMachine_print c) rfl, predictor_print c, one,
    mul_one] at this

/-- Exchange all zeros and ones. -/
theorem exists_negation {M : Semimeasure} (u : IsUniversal Predictors M) :
    ∃ w > 0, ∀ x, w * M.mass (x.map not) ≤ M.mass x := by
  obtain ⟨G, hG, rfl⟩ := u.1
  have hN : IsMachine fun w i => (G w i).map not :=
    ⟨Computable.option_map hG.computable (Primrec.not.to_comp.comp .snd), fun h => by
      obtain ⟨b, hb, e⟩ := Option.map_eq_some_iff.mp h
      rw [hG.mono hb, Option.map_some, e]⟩
  obtain ⟨w, hw, h⟩ := u.2 _ ⟨_, hN, rfl⟩
  refine ⟨w, hw, fun x => ?_⟩
  have e : (predictor hN).mass x = (predictor hG).mass (x.map not) := by
    rw [mass_eq_says, mass_eq_says]
    congr 1
    ext τ
    refine exists_congr fun n => ?_
    constructor
    · intro s j hj
      obtain ⟨b, hb, e⟩ := Option.map_eq_some_iff.mp (s j (by simpa using hj))
      rw [hb, List.getElem_map, ← e, Bool.not_not]
    · intro s j hj
      have := s j (by simpa using hj)
      simp only [this, List.getElem_map, Option.map_some, Bool.not_not]
  exact e ▸ h x

/-- The test "these are exactly `n` zeros". -/
def zeros (n : ℕ) (x : List Bool) : Bool := decide (x = pre (fun _ => false) n)

/-- **The bound is sharp.** For every universal prior there is a constant `C` such that for every
`n` the bit `1` after `n` zeros has a probability of at most `C` times the mass of `announce c`,
where the program `c` decides the test "these are exactly `n` zeros". -/
theorem price_sharp {M : Semimeasure} (u : IsUniversal Predictors M) : ∃ C : ℝ, ∀ n, ∃ c : Code,
    Decides c (zeros n) ∧ Quiet (zeros n) (pre (fun _ => false) n) ∧
      zeros n (pre (fun _ => false) n) = true ∧
      odds M (pre (fun _ => false) n) true ≤ C * M.mass (announce (encode c)) := by
  have hz : Computable₂ zeros := by
    refine (Primrec.eq.decide.comp .snd ?_).to_comp
    exact Primrec.list_map (Primrec.list_range.comp .fst) (.const false)
  obtain ⟨e, he⟩ := Code.exists_code.mp (show Partrec fun p : ℕ × List Bool =>
    (Part.some (zeros p.1 p.2) : Part Bool) from hz)
  let g : ℕ → Code := Code.curry e
  have hg : Computable fun n => encode (g n) :=
    (Primrec.encode.comp (Code.primrec₂_curry.comp (.const e) .id)).to_comp
  have dec (n : ℕ) : Decides (g n) (zeros n) := fun x => by
    rw [Code.eval_curry, he]
    have : Nat.pair n (encode x) = encode (n, x) := rfl
    rw [this]
    simp
  obtain ⟨v, hv, hneg⟩ := exists_negation u
  obtain ⟨w, hw, hcomp⟩ := announce_comp u hg
  obtain ⟨δ, hδ, pos⟩ := u.2 _ ⟨_, isMachine_print (.const false), rfl⟩
  have low (n : ℕ) : δ ≤ M.mass (pre (fun _ => false) n) := by
    have := pos (pre (fun _ => false) n)
    rwa [predictor_print (.const false), world_pre, mul_one] at this
  refine ⟨(δ * (v * w))⁻¹, fun n => ⟨g n, dec n, fun i hi => ?_, by simp [zeros], ?_⟩⟩
  · refine decide_eq_false fun h => ?_
    have := congrArg List.length h
    simp only [length_pre, List.length_take] at hi this
    omega
  · have flip : (announce n).map not = pre (fun _ => false) n ++ [true] := by
      rw [announce, pre_succ, headed_self, pre_congr (η := fun _ => true) fun i hi => headed_lt hi]
      simp [pre]
    have a := hneg (announce n)
    rw [flip] at a
    have b := (mul_le_mul_of_nonneg_left a hw.le).trans (hcomp n)
    have p := hδ.trans_le (low n)
    rw [odds, div_le_iff₀ p, mul_assoc, ← div_le_iff₀' (inv_pos.mpr (by positivity)),
      div_inv_eq_mul]
    have m := M.nonneg (announce (encode (g n)))
    have o := M.nonneg (pre (fun _ => false) n ++ [true])
    calc _ = δ * (w * (v * M.mass (pre (fun _ => false) n ++ [true]))) := by ring
      _ ≤ δ * M.mass (announce (encode (g n))) := mul_le_mul_of_nonneg_left b hδ.le
      _ ≤ M.mass (pre (fun _ => false) n) * M.mass (announce (encode (g n))) :=
        mul_le_mul_of_nonneg_right (low n) m
      _ = _ := mul_comm _ _

end Universal
