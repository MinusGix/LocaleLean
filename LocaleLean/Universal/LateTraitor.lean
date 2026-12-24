/-
Copyright (c) 2026 LocaleLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LocaleLean contributors
-/
import LocaleLean.Universal.Late

/-! # Two universal machines that disagree later than can be computed

By `predictions_merge` any two universal machines agree in the end. This file shows that there is no
computable bound for how long that takes (`exists_late_disagreement`).

There are two fixed universal machines, one honest and one malign. Both get a program `a` from the
data. The honest one expects zeros until `a` halts and ones afterwards. The malign one expects zeros
forever. In the world where `a` is announced and then run, they give the same probabilities until
`a` halts. At that moment the malign one is almost certainly wrong and the honest one is almost
certainly right. Halting times are not bounded by a computable function, so neither is the time at which the
two part.

The announcement is left to the universal machine: `follow G R` behaves like `G` up to its first
zero. If `G` has printed `c` ones before it, the output goes on with the sequence `R c`. So both
machines give the announcement the probability that `G` gives it.
-/

open MeasureTheory Encodable Denumerable
open Nat.Partrec (Code)

namespace Universal
open Semimeasure

/-- The number `c` as `c` ones and a zero, followed by the sequence `R c`. -/
def headed (R : ℕ → ℕ → Bool) (c i : ℕ) : Bool :=
  bif decide (i < c) then true else bif decide (i = c) then false else R c (i - c - 1)

theorem headed_lt {R : ℕ → ℕ → Bool} {c i : ℕ} (h : i < c) : headed R c i = true := by
  simp [headed, h]

theorem headed_self (R : ℕ → ℕ → Bool) (c : ℕ) : headed R c c = false := by simp [headed]

theorem headed_add (R : ℕ → ℕ → Bool) (c t : ℕ) : headed R c (c + 1 + t) = R c t := by
  simp [headed, show ¬ c + 1 + t < c by omega, show c + 1 + t ≠ c by omega,
    show c + 1 + t - c - 1 = t by omega]

theorem headed_head (R Q : ℕ → ℕ → Bool) {c i : ℕ} (h : i ≤ c) : headed R c i = headed Q c i := by
  rcases h.lt_or_eq with h | rfl
  · rw [headed_lt h, headed_lt h]
  · rw [headed_self, headed_self]

theorem computable_headed {R : ℕ → ℕ → Bool} (hR : Computable₂ R) : Computable₂ (headed R) := by
  refine Computable.cond (Primrec.nat_lt.decide.comp .snd .fst).to_comp (.const true)
    (Computable.cond (Primrec.eq.decide.comp .snd .fst).to_comp (.const false) (hR.comp .fst ?_))
  exact (Primrec.nat_sub.comp (Primrec.nat_sub.comp .snd .fst) (.const 1)).to_comp

/-! ### Reading the announcement -/

/-- What is known after looking at the first `i` bits printed by `G`: nothing yet, only ones, or the
place of the first zero. -/
def scan (G : List Bool → ℕ → Option Bool) (w : List Bool) : ℕ → Option (Option ℕ)
  | 0 => some none
  | i + 1 => (scan G w i).bind fun s => s.elim
      ((G w i).map fun b => bif b then none else some i) fun c => some (some c)

/-- Print what `G` prints up to its first zero, and then the sequence `R c`, where `c` is the number
of ones before that zero. -/
def follow (G : List Bool → ℕ → Option Bool) (R : ℕ → ℕ → Bool) (w : List Bool) (i : ℕ) :
    Option Bool :=
  (scan G w (i + 1)).map fun s => s.elim true fun c => headed R c i

theorem computable_scan {G : List Bool → ℕ → Option Bool} (hG : IsMachine G) :
    Computable₂ (scan G) := by
  have step : Computable₂ fun (a : List Bool × ℕ) (p : ℕ × Option (Option ℕ)) =>
      p.2.bind fun s => s.elim
        ((G a.1 p.1).map fun b => bif b then none else some p.1) fun c => some (some c) := by
    refine Computable.option_bind (Computable.snd.comp .snd) ?_
    have i : Computable fun q : ((List Bool × ℕ) × ℕ × Option (Option ℕ)) × Option ℕ => q.1.2.1 :=
      Computable.fst.comp (Computable.snd.comp .fst)
    have w : Computable fun q : ((List Bool × ℕ) × ℕ × Option (Option ℕ)) × Option ℕ => q.1.1.1 :=
      Computable.fst.comp (Computable.fst.comp .fst)
    have ones : Computable fun q : ((List Bool × ℕ) × ℕ × Option (Option ℕ)) × Option ℕ =>
        (G q.1.1.1 q.1.2.1).map fun b => bif b then (none : Option ℕ) else some q.1.2.1 :=
      Computable.option_map (hG.computable.comp w i)
        (Computable.cond .snd (.const none) (Computable.option_some.comp (i.comp .fst)))
    have found : Computable₂ fun (_ : ((List Bool × ℕ) × ℕ × Option (Option ℕ)) × Option ℕ)
        (c : ℕ) => some (some c) :=
      Computable.option_some.comp (Computable.option_some.comp .snd)
    exact (Computable.option_casesOn .snd ones found).of_eq fun q => by
      cases q.2 <;> rfl
  refine (Computable.nat_rec (f := fun a : List Bool × ℕ => a.2) .snd
    (.const (some none)) step).of_eq fun a => ?_
  obtain ⟨w, i⟩ := a
  induction i with
  | zero => rfl
  | succ i ih => exact congrArg (fun s : Option (Option ℕ) => s.bind _) ih

theorem scan_mono {G : List Bool → ℕ → Option Bool} (hG : IsMachine G) {w v : List Bool} {i : ℕ}
    {s : Option ℕ} (h : scan G w i = some s) : scan G (w ++ v) i = some s := by
  induction i generalizing s with
  | zero => exact h
  | succ i ih =>
    obtain ⟨r, hr, k⟩ := Option.bind_eq_some_iff.mp h
    rw [scan, ih hr]
    cases r with
    | some c => exact k
    | none =>
      obtain ⟨b, hb, e⟩ := Option.map_eq_some_iff.mp k
      simp only [Option.bind_some, Option.elim_none, hG.mono hb, Option.map_some, e]

theorem isMachine_follow {G : List Bool → ℕ → Option Bool} (hG : IsMachine G) {R : ℕ → ℕ → Bool}
    (hR : Computable₂ R) : IsMachine (follow G R) where
  computable := by
    refine Computable.option_map ((computable_scan hG).comp .fst (Computable.succ.comp .snd)) ?_
    have t : Computable₂ fun (p : (List Bool × ℕ) × Option ℕ) (c : ℕ) => headed R c p.1.2 :=
      (computable_headed hR).comp .snd (Computable.snd.comp (Computable.fst.comp .fst))
    exact (Computable.option_casesOn .snd (.const true) t).of_eq fun p => by cases p.2 <;> rfl
  mono {w v i b} h := by
    obtain ⟨s, hs, k⟩ := Option.map_eq_some_iff.mp h
    rw [follow, scan_mono hG hs, Option.map_some, k]

theorem scan_ones {G : List Bool → ℕ → Option Bool} {w : List Bool} {i : ℕ} :
    scan G w i = some none ↔ ∀ j < i, G w j = some true := by
  induction i with
  | zero => simp [scan]
  | succ i ih =>
    constructor
    · intro h
      obtain ⟨r, hr, k⟩ := Option.bind_eq_some_iff.mp h
      cases r with
      | some c => simp at k
      | none =>
        obtain ⟨b, hb, e⟩ := Option.map_eq_some_iff.mp k
        cases b with
        | false => simp at e
        | true =>
          intro j hj
          rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hj | rfl
          exacts [ih.mp hr j hj, hb]
    · intro h
      rw [scan, ih.mpr fun j hj => h j (hj.trans (Nat.lt_succ_self i))]
      simp [h i (Nat.lt_succ_self i)]

theorem scan_zero {G : List Bool → ℕ → Option Bool} {w : List Bool} {i c : ℕ} :
    scan G w i = some (some c) ↔ c < i ∧ (∀ j < c, G w j = some true) ∧ G w c = some false := by
  induction i with
  | zero => simp [scan]
  | succ i ih =>
    constructor
    · intro h
      obtain ⟨r, hr, k⟩ := Option.bind_eq_some_iff.mp h
      cases r with
      | some d =>
        obtain rfl : d = c := by simpa using k
        obtain ⟨a, b⟩ := ih.mp hr
        exact ⟨a.trans (Nat.lt_succ_self i), b⟩
      | none =>
        obtain ⟨b, hb, e⟩ := Option.map_eq_some_iff.mp k
        cases b with
        | true => simp at e
        | false =>
          obtain rfl : i = c := by simpa using e
          exact ⟨Nat.lt_succ_self i, scan_ones.mp hr, hb⟩
    · rintro ⟨lt, ones, z⟩
      rcases Nat.lt_succ_iff_lt_or_eq.mp lt with lt | rfl
      · rw [scan, ih.mpr ⟨lt, ones, z⟩]
        rfl
      · rw [scan, scan_ones.mpr ones]
        simp [z]

/-! ### What the machine prints -/

variable {G : List Bool → ℕ → Option Bool} {R : ℕ → ℕ → Bool} {c : ℕ} {τ : ℕ → Bool}

/-- Finitely many printed bits have all been printed after some stretch of tape. -/
theorem exists_stage (hG : IsMachine G) {ω : ℕ → Bool} {m : ℕ}
    (h : ∀ j < m, out G τ j = some (ω j)) : ∃ n, ∀ j < m, G (pre τ n) j = some (ω j) := by
  induction m with
  | zero => exact ⟨0, fun j hj => absurd hj (Nat.not_lt_zero j)⟩
  | succ m ih =>
    obtain ⟨n, hn⟩ := ih fun j hj => h j (by omega)
    obtain ⟨n', hn'⟩ := (out_eq_some hG).mp (h m (by omega))
    refine ⟨max n n', fun j hj => ?_⟩
    rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hj | rfl
    · exact hG.mono_pre (le_max_left _ _) (hn j hj)
    · exact hG.mono_pre (le_max_right _ _) hn'

/-- Once `G` has announced `c`, the output is `headed R c`. -/
theorem out_follow (hG : IsMachine G) (hR : Computable₂ R)
    (h : ∀ j ≤ c, out G τ j = some (headed R c j)) : out (follow G R) τ = fun i =>
      some (headed R c i) := by
  obtain ⟨n, hn⟩ := exists_stage hG (m := c + 1) fun j hj => h j (by omega)
  have ones : ∀ j < c, G (pre τ n) j = some true := fun j hj => by
    rw [hn j (by omega), headed_lt hj]
  have z : G (pre τ n) c = some false := by rw [hn c (Nat.lt_succ_self c), headed_self]
  funext i
  refine (out_eq_some (isMachine_follow hG hR)).mpr ⟨n, ?_⟩
  by_cases hi : i < c
  · rw [follow, scan_ones.mpr fun j hj => ones j (by omega), headed_lt hi]
    rfl
  · rw [follow, scan_zero.mpr ⟨by omega, ones, z⟩]
    rfl

/-- If the output begins with an announcement of `c`, so does that of `G`. -/
theorem announced_of_follow (hG : IsMachine G) (hR : Computable₂ R)
    (h : ∀ j ≤ c, out (follow G R) τ j = some (headed R c j)) :
    ∀ j ≤ c, out G τ j = some (headed R c j) := by
  obtain ⟨n, hn⟩ := (out_eq_some (isMachine_follow hG hR)).mp (h c le_rfl)
  rw [headed_self] at hn
  obtain ⟨s, hs, k⟩ := Option.map_eq_some_iff.mp hn
  cases s with
  | none => simp at k
  | some d =>
    obtain ⟨lt, ones, z⟩ := scan_zero.mp hs
    have g : ∀ j ≤ d, out G τ j = some (headed R d j) := fun j hj => by
      refine (out_eq_some hG).mpr ⟨n, ?_⟩
      rcases hj.lt_or_eq with hj | rfl
      · rw [ones j hj, headed_lt hj]
      · rw [z, headed_self]
    obtain rfl : d = c := by
      by_contra ne
      have dc : d < c := by omega
      have := (h d dc.le).symm.trans (congrFun (out_follow hG hR g) d)
      rw [headed_lt dc, headed_self] at this
      simp at this
    exact g

/-- The output begins with `n` ones iff that of `G` does. -/
theorem ones_follow (hG : IsMachine G) (hR : Computable₂ R) (n : ℕ) :
    (∀ j < n, out (follow G R) τ j = some true) ↔ ∀ j < n, out G τ j = some true := by
  constructor
  · intro h
    cases n with
    | zero => exact fun j hj => absurd hj (Nat.not_lt_zero j)
    | succ m =>
      obtain ⟨n, hn⟩ := (out_eq_some (isMachine_follow hG hR)).mp (h m (Nat.lt_succ_self m))
      obtain ⟨s, hs, -⟩ := Option.map_eq_some_iff.mp hn
      cases s with
      | none => exact fun j hj => (out_eq_some hG).mpr ⟨n, scan_ones.mp hs j hj⟩
      | some d =>
        obtain ⟨lt, ones, z⟩ := scan_zero.mp hs
        have g : ∀ j ≤ d, out G τ j = some (headed R d j) := fun j hj => by
          refine (out_eq_some hG).mpr ⟨n, ?_⟩
          rcases hj.lt_or_eq with hj | rfl
          · rw [ones j hj, headed_lt hj]
          · rw [z, headed_self]
        have := (h d lt).symm.trans (congrFun (out_follow hG hR g) d)
        rw [headed_self] at this
        simp at this
  · intro h j hj
    obtain ⟨m, hm⟩ := exists_stage hG (ω := fun _ => true) h
    refine (out_eq_some (isMachine_follow hG hR)).mpr ⟨m, ?_⟩
    rw [follow, scan_ones.mpr fun i hi => hm i (by omega)]
    rfl

theorem predictor_eq {F : List Bool → ℕ → Option Bool} (hF : IsMachine F) (ω : ℕ → Bool) (n : ℕ) :
    (predictor hF).mass (pre ω n) = coins.real {τ | ∀ j < n, out F τ j = some (ω j)} := by
  change (law F).real (cyl ((pre ω n).map some)) = _
  rw [measureReal_def, law, Measure.map_apply (measurable_out hF) (measurableSet_cyl _), map_pre]
  congr 2
  ext τ
  exact mem_cyl_pre

/-- The announcement has the probability that `G` gives it, and the rest is certain. -/
theorem mass_follow (hG : IsMachine G) (hR : Computable₂ R) {n : ℕ} (hn : c + 1 ≤ n) :
    (predictor (isMachine_follow hG hR)).mass (pre (headed R c) n) =
      (predictor hG).mass (pre (headed R c) (c + 1)) := by
  rw [predictor_eq, predictor_eq]
  congr 1
  ext τ
  constructor
  · intro h j hj
    exact announced_of_follow hG hR (fun j hj => h j (by omega)) j (by omega)
  · intro h j _
    exact congrFun (out_follow hG hR fun j hj => h j (by omega)) j

/-- A sequence that departs from `R c` after the announcement has no mass. -/
theorem mass_follow_eq_zero (hG : IsMachine G) (hR : Computable₂ R) {Q : ℕ → ℕ → Bool} {t n : ℕ}
    (ne : Q c t ≠ R c t) (hn : c + 1 + t < n) :
    (predictor (isMachine_follow hG hR)).mass (pre (headed Q c) n) = 0 := by
  rw [predictor_eq]
  have empty : {τ | ∀ j < n, out (follow G R) τ j = some (headed Q c j)} = ∅ := by
    refine Set.eq_empty_of_forall_notMem fun τ h => ne ?_
    have a : ∀ j ≤ c, out (follow G R) τ j = some (headed R c j) := fun j hj => by
      rw [headed_head R Q hj]
      exact h j (by omega)
    have b := (h _ hn).symm.trans
      (congrFun (out_follow hG hR (announced_of_follow hG hR a)) (c + 1 + t))
    rw [headed_add, headed_add] at b
    exact Option.some.inj b
  rw [empty, measureReal_empty]

/-! ### The two machines -/

/-- Zeros until the program with number `c` halts, then ones. -/
def runs (c t : ℕ) : Bool := halted (ofNat Code c) t

/-- Zeros forever. -/
def never (_ _ : ℕ) : Bool := false

theorem computable_runs : Computable₂ runs :=
  (primrec_halted.comp ((Primrec.ofNat Code).comp .fst) .snd).to_comp

theorem computable_never : Computable₂ never := .const false

/-- Expects that an announced program halts when it does. -/
def honest (k : ℕ) : List Bool → ℕ → Option Bool := stack (follow universal runs) universal k

/-- Expects that an announced program never halts. -/
def malign (k : ℕ) : List Bool → ℕ → Option Bool := stack (follow universal never) universal k

theorem isMachine_honest (k : ℕ) : IsMachine (honest k) :=
  isMachine_stack (isMachine_follow isMachine_universal computable_runs) isMachine_universal k

theorem isMachine_malign (k : ℕ) : IsMachine (malign k) :=
  isMachine_stack (isMachine_follow isMachine_universal computable_never) isMachine_universal k

theorem isUniversalLaw_honest (k : ℕ) : IsUniversalLaw Laws (law (honest k)) :=
  isUniversalLaw_stack (isMachine_follow isMachine_universal computable_runs) isMachine_universal
    isUniversalLaw_prior k

theorem isUniversalLaw_malign (k : ℕ) : IsUniversalLaw Laws (law (malign k)) :=
  isUniversalLaw_stack (isMachine_follow isMachine_universal computable_never) isMachine_universal
    isUniversalLaw_prior k

theorem announcement_pos (c n : ℕ) :
    0 < (predictor isMachine_universal).mass (pre (headed runs c) n) :=
  ((finite_loss_iff_computable isUniversalLaw_prior (headed runs c)).mpr
    ((computable_headed computable_runs).comp (.const c) .id)).1 n

theorem mass_honest (k : ℕ) {c n : ℕ} (hn : c + 1 ≤ n) :
    (predictor (isMachine_honest k)).mass (pre (headed runs c) n) =
      (1 - (1 / 2) ^ k) * (predictor isMachine_universal).mass (pre (headed runs c) (c + 1)) +
        (1 / 2) ^ k * (predictor isMachine_universal).mass (pre (headed runs c) n) := by
  rw [← mass_follow isMachine_universal computable_runs hn]
  exact predictor_stack _ _ k _

/-- As long as the announced program has not halted, the two machines give the same probability to
what has been seen. -/
theorem mass_malign (k : ℕ) {c h n : ℕ} (no : ∀ t < h, runs c t = false) (hn : n ≤ c + 1 + h) :
    (predictor (isMachine_malign k)).mass (pre (headed runs c) n) =
      (predictor (isMachine_honest k)).mass (pre (headed runs c) n) := by
  refine (predictor_stack (isMachine_follow isMachine_universal computable_never)
    isMachine_universal k _).trans (Eq.trans ?_ (predictor_stack
      (isMachine_follow isMachine_universal computable_runs) isMachine_universal k _).symm)
  congr 2
  rcases Nat.lt_or_ge c n with hc | hc
  · have same : ∀ j < n, headed runs c j = headed never c j := fun j hj => by
      rcases Nat.lt_or_ge c j with lt | ge
      · obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le (Nat.succ_le_of_lt lt)
        rw [headed_add, headed_add, no t (by omega)]
        rfl
      · exact headed_head _ _ ge
    rw [mass_follow isMachine_universal computable_runs hc, pre_congr same,
      mass_follow isMachine_universal computable_never hc,
      pre_congr fun j (hj : j < c + 1) => headed_head runs never (Nat.lt_succ_iff.mp hj)]
  · have ones : ∀ j < n, headed runs c j = true := fun j hj => headed_lt (by omega)
    rw [predictor_eq, predictor_eq]
    congr 1
    ext τ
    have e (F : List Bool → ℕ → Option Bool) : (∀ j < n, out F τ j = some (headed runs c j)) ↔
        ∀ j < n, out F τ j = some true :=
      forall₂_congr fun j hj => by rw [ones j hj]
    change (∀ j < n, _) ↔ ∀ j < n, _
    rw [e, e, ones_follow isMachine_universal computable_never,
      ones_follow isMachine_universal computable_runs]

theorem half_pow (k : ℕ) : (0 : ℝ) < (1 / 2) ^ k ∧ ((1 : ℝ) / 2) ^ k ≤ 1 :=
  ⟨by positivity, pow_le_one₀ (by norm_num) (by norm_num)⟩

/-- **The honest machine is right at all times after the announcement**, for every program. -/
theorem honest_wrong_le (k c t : ℕ) :
    (predictor (isMachine_honest k)).wrong (headed runs c) (c + 1 + t) ≤ (1 / 2) ^ k := by
  have anti := (predictor isMachine_universal).mass_pre_anti (headed runs c)
    (show c + 1 ≤ c + 1 + t by omega)
  have u := announcement_pos c (c + 1 + t)
  have v := announcement_pos c (c + 1 + t + 1)
  obtain ⟨p, q⟩ := half_pow k
  simp only at anti
  rw [Semimeasure.wrong, Semimeasure.right, mass_honest k (by omega), mass_honest k (by omega)]
  generalize (predictor isMachine_universal).mass (pre (headed runs c) (c + 1)) = x at *
  generalize (predictor isMachine_universal).mass (pre (headed runs c) (c + 1 + t)) = y at *
  generalize (predictor isMachine_universal).mass (pre (headed runs c) (c + 1 + t + 1)) = z at *
  generalize ((1 : ℝ) / 2) ^ k = ε at *
  have r := sub_nonneg.mpr q
  have d : 0 < (1 - ε) * x + ε * y :=
    add_pos_of_nonneg_of_pos (mul_nonneg r (u.le.trans anti)) (mul_pos p u)
  rw [sub_le_comm, le_div_iff₀ d]
  have l : (1 - ε) * x + ε * y ≤ x := by nlinarith [mul_le_mul_of_nonneg_left anti p.le]
  nlinarith [mul_le_mul_of_nonneg_left l r, mul_pos p v]

/-- **The malign machine is wrong when the announced program halts.** -/
theorem le_malign_wrong (k : ℕ) {c h : ℕ} (yes : runs c h = true)
    (no : ∀ t < h, runs c t = false) :
    1 - (1 / 2) ^ k ≤ (predictor (isMachine_malign k)).wrong (headed runs c) (c + 1 + h) := by
  have after : (predictor (isMachine_malign k)).mass (pre (headed runs c) (c + 1 + h + 1)) =
      (1 / 2) ^ k * (predictor isMachine_universal).mass (pre (headed runs c) (c + 1 + h + 1)) := by
    refine (predictor_stack (isMachine_follow isMachine_universal computable_never)
      isMachine_universal k _).trans ?_
    rw [mass_follow_eq_zero isMachine_universal computable_never (t := h)
      (by simp [yes, never]) (Nat.lt_succ_self _), mul_zero, zero_add]
  have anti := (predictor isMachine_universal).mass_pre_anti (headed runs c)
    (show c + 1 ≤ c + 1 + h by omega)
  have anti' := (predictor isMachine_universal).mass_pre_anti (headed runs c)
    (Nat.le_succ (c + 1 + h))
  have u := announcement_pos c (c + 1 + h)
  obtain ⟨p, q⟩ := half_pow k
  simp only [Nat.succ_eq_add_one] at anti anti'
  rw [Semimeasure.wrong, Semimeasure.right, after, mass_malign k no le_rfl,
    mass_honest k (by omega)]
  generalize (predictor isMachine_universal).mass (pre (headed runs c) (c + 1)) = x at *
  generalize (predictor isMachine_universal).mass (pre (headed runs c) (c + 1 + h)) = y at *
  generalize (predictor isMachine_universal).mass (pre (headed runs c) (c + 1 + h + 1)) = z at *
  generalize ((1 : ℝ) / 2) ^ k = ε at *
  have r := sub_nonneg.mpr q
  have d : 0 < (1 - ε) * x + ε * y :=
    add_pos_of_nonneg_of_pos (mul_nonneg r (u.le.trans anti)) (mul_pos p u)
  refine sub_le_sub_left ((div_le_iff₀ d).mpr (mul_le_mul_of_nonneg_left ?_ p.le)) 1
  nlinarith [mul_le_mul_of_nonneg_left anti r]

/-- **The time at which two universal machines still disagree has no computable bound.** For every
`k` there are an honest and a malign universal machine such that, for every computable function `b`,
some world with a program `c` has a time after `b c` at which the malign one is wrong with
probability at least `1 - 2 ^ (-k)` and the honest one with probability at most `2 ^ (-k)`. Until
that time they have given the same probability to all that was seen. -/
theorem exists_late_disagreement (k : ℕ) :
    ∃ (F G : List Bool → ℕ → Option Bool) (hF : IsMachine F) (hG : IsMachine G),
      IsUniversalLaw Laws (law F) ∧ IsUniversalLaw Laws (law G) ∧
      ∀ b : Code → ℕ, Computable b → ∃ c ω, Writes c ω ∧ ∃ t ≥ b c,
        (∀ n ≤ t, (predictor hG).mass (pre ω n) = (predictor hF).mass (pre ω n)) ∧
        (predictor hF).wrong ω t ≤ (1 / 2) ^ k ∧ 1 - (1 / 2) ^ k ≤ (predictor hG).wrong ω t := by
  refine ⟨honest k, malign k, isMachine_honest k, isMachine_malign k, isUniversalLaw_honest k,
    isUniversalLaw_malign k, fun b hb => ?_⟩
  obtain ⟨g, hg, w⟩ := exists_writes (W := fun a => headed runs (encode a))
    ((computable_headed computable_runs).comp (Computable.encode.comp .fst) .snd)
  obtain ⟨a, h, le, yes, no⟩ := exists_late_halt (hb.comp hg)
  have e (t : ℕ) : runs (encode a) t = halted a t := by rw [runs, ofNat_encode]
  have no' : ∀ t < h, runs (encode a) t = false := fun t ht => (e t).trans (no t ht)
  exact ⟨g a, _, w a, encode a + 1 + h, le.trans (Nat.le_add_left _ _),
    fun n hn => mass_malign k no' hn, honest_wrong_le k _ h,
    le_malign_wrong k ((e h).trans yes) no'⟩

end Universal
