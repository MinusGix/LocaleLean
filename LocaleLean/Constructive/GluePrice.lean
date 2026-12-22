/-
Copyright (c) 2026 LocaleLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LocaleLean contributors
-/
import LocaleLean.Constructive.LocalNull
import LocaleLean.Constructive.Influence

/-! # The exact price of gluing null regions

Given excluded middle and unique choice, but no other form of choice, the following are equivalent
(`nullGlues_iff`).

* A region that is null on each part of bounded measure is null.
* *Finite multiple choice*: each sequence of inhabited sets `A n` has a sequence of finite inhabited
  subsets.

`LocalNull.lean` shows that the second gives the first. For the converse take fair coins for the
elements of all `A n × ℕ`, and one copy of this space for each `n`. In copy `n` the region consists
of the sets that contain all of `A n × ℕ`. Each `a` in `A n` gives neighbourhoods of measure
`2 ^ (-t)`, so the region is null on finitely many copies. A neighbourhood of the whole region of
measure at most one half gives in each copy a set of measure at most one half that contains a
finite subset of `A n × ℕ`. Some coin of this subset matters for it (`exists_matters`), and at the
first level where some coin of `A n × ℕ` matters there are only finitely many of them
(`matters_finite`).
-/

open SigmaCompleteLattice SigmaSublocale

namespace Constructive
open LowerValuation
variable {E : Type}

/-- "Contains all elements of the list". -/
def hasAll : List E → Subsets E
  | [] => ⊤
  | e :: R => Subsets.has e ⊓ hasAll R

theorem mem_hasAll {R : List E} {F : E → Prop} (h : (hasAll R).1 F) : ∀ e, e ∈ R → F e := by
  induction R with
  | nil => exact fun _ h => absurd h List.not_mem_nil
  | cons a R ih => exact fun e he => (List.mem_cons.mp he).elim (fun k => k ▸ h.1) (ih h.2 e)

theorem hits_all_le {R C : List E} (d : (R ++ C).Nodup) {T : (E → Prop) → Prop}
    (h : ∀ F, T F → ∀ e, e ∈ R → F e) {c : ℤ} (hit : Hits (R ++ C) T c) : c ≤ 2 ^ C.length := by
  induction R generalizing T c with
  | nil => exact hit.le_two_pow
  | cons a R ih =>
    obtain ⟨no, d⟩ := List.nodup_cons.mp d
    obtain ⟨i, j, le, hi, hj⟩ := hit
    have hi : i ≤ 0 := hi.empty fun v k => no (mem_of_headSet (h _ k a List.mem_cons_self))
    have hj := ih (T := add a T) (c := j) d (fun F k e he =>
      (h _ k e (List.mem_cons_of_mem a he)).resolve_left fun k =>
        no (List.mem_append.mpr (.inl (k ▸ he)))) hj
    omega

section EM
variable (em : ∀ p : Prop, p ∨ ¬ p)
include em

theorem coins_isUnit (E : Type) : (coins em E).IsUnit where
  atMost n k := by
    rintro ⟨L, c, _, h, l⟩
    have := mul_two_pow_le l.le_two_pow n
    rw [Int.pow_zero, Int.mul_one, Int.one_mul]
    refine Int.lt_of_mul_lt_mul_right (a := 2 ^ L.length) ?_ (Int.le_of_lt (two_pow_pos _))
    rw [Int.mul_comm (2 ^ n)]
    exact Int.lt_of_lt_of_le h this
  atLeast n := ⟨[], 1, List.nodup_nil, by
    change (1 * 2 ^ n - 1) * 2 ^ 0 < 1 * 2 ^ n
    rw [Int.pow_zero, Int.mul_one]; omega, .inr ⟨Int.le_refl _, trivial⟩⟩

/-- Containing `t` given elements has probability `2 ^ (-t)`. -/
theorem small_hasAll {R : List E} (d : R.Nodup) : Small (coins em E) R.length (hasAll R) := by
  rintro ⟨L, c, dL, h, l⟩
  obtain ⟨C, dC, sub⟩ := exists_extend em R L d
  obtain ⟨c, h, l⟩ := chance_lt_of_extend (hasAll R).up dL dC sub h l
  have k := mul_two_pow_le (hits_all_le dC (fun _ => mem_hasAll) l) R.length
  rw [List.length_append, Int.one_mul, Nat.add_comm, Int.pow_add] at h
  omega

end EM

/-- The first terms of a sequence as a list. -/
def firsts (f : ℕ → E) : ℕ → List E
  | 0 => []
  | t + 1 => f t :: firsts f t

theorem firsts_length (f : ℕ → E) (t : ℕ) : (firsts f t).length = t := by
  induction t with
  | zero => rfl
  | succ t ih => exact congrArg Nat.succ ih

theorem mem_firsts {f : ℕ → E} {t : ℕ} {e : E} (h : e ∈ firsts f t) : ∃ i, i < t ∧ e = f i := by
  induction t with
  | zero => exact absurd h List.not_mem_nil
  | succ t ih =>
    rcases List.mem_cons.mp h with h | h
    · exact ⟨t, Nat.lt_succ_self t, h⟩
    · exact (ih h).imp fun _ h => ⟨Nat.lt_succ_of_lt h.1, h.2⟩

theorem firsts_nodup {f : ℕ → E} (inj : ∀ i j, f i = f j → i = j) (t : ℕ) :
    (firsts f t).Nodup := by
  induction t with
  | zero => exact List.nodup_nil
  | succ t ih =>
    refine List.nodup_cons.mpr ⟨fun h => ?_, ih⟩
    obtain ⟨i, lt, h⟩ := mem_firsts h
    exact Nat.ne_of_gt lt (inj _ _ h)

theorem region_le_hasAll {B : ℕ → Type} {n : ℕ} (R : List (Σ n, B n)) (h : ∀ e, e ∈ R → e.1 = n) :
    region B ≤ openSub (onCopy n (hasAll R)) := by
  induction R with
  | nil =>
    have e : onCopy n (hasAll []) = (⊤ : ℕ → Subsets (Σ n, B n)) := funext fun m => by
      unfold onCopy
      split <;> rfl
    rw [e, openSub_top]
    exact le_top
  | cons a R ih =>
    have k := le_inf (region_le a) (ih fun e he => h e (List.mem_cons_of_mem a he))
    rw [h a List.mem_cons_self, ← openSub_inf] at k
    refine k.trans (openSub_mono fun m => ?_)
    change onCopy n _ m ⊓ onCopy n _ m ≤ onCopy n _ m
    unfold onCopy
    split
    · exact le_rfl
    · exact le_top

/-- The first members of the pairs in a list that belong to index `n`. -/
theorem exists_fibre {A : ℕ → Type} (n : ℕ) (l : List (Σ n, A n × ℕ)) :
    ∃ l' : List (A n), ∀ a, a ∈ l' ↔ ∃ i, (⟨n, a, i⟩ : Σ n, A n × ℕ) ∈ l := by
  induction l with
  | nil => exact ⟨[], fun a => ⟨fun h => absurd h List.not_mem_nil, fun ⟨_, h⟩ =>
      absurd h List.not_mem_nil⟩⟩
  | cons e l ih =>
    obtain ⟨l', hl⟩ := ih
    obtain ⟨m, b, j⟩ := e
    rcases Decidable.em (m = n) with e | ne
    · subst e
      refine ⟨b :: l', fun a => ⟨fun h => ?_, fun ⟨i, h⟩ => ?_⟩⟩
      · rcases List.mem_cons.mp h with rfl | h
        · exact ⟨j, List.mem_cons_self⟩
        · exact ((hl a).mp h).imp fun _ => List.mem_cons_of_mem _
      · rcases List.mem_cons.mp h with h | h
        · cases h
          exact List.mem_cons_self
        · exact List.mem_cons_of_mem _ ((hl a).mpr ⟨i, h⟩)
    · refine ⟨l', fun a => (hl a).trans (exists_congr fun i => ?_)⟩
      refine ⟨List.mem_cons_of_mem _, fun h => (List.mem_cons.mp h).resolve_left fun h => ?_⟩
      exact ne (congrArg Sigma.fst h).symm

variable (em : ∀ p : Prop, p ∨ ¬ p)
include em

/-- An inhabited set of numbers has a first element. -/
theorem exists_first {P : ℕ → Prop} (h : ∃ k, P k) : ∃ k, P k ∧ ∀ j, P j → k ≤ j := by
  obtain ⟨k, hk⟩ := h
  induction k using Nat.strongRecOn with
  | ind k ih =>
    rcases em (∃ j, j < k ∧ P j) with ⟨j, lt, hj⟩ | no
    · exact ih j lt hj
    · exact ⟨k, hk, fun j hj => Nat.not_lt.mp fun lt => no ⟨j, lt, hj⟩⟩

/-- **Gluing null regions gives finite multiple choice.** -/
theorem finiteChoice_of_nullGlues (h : NullGlues) : FiniteMultipleChoice := by
  intro A hA
  let B (n : ℕ) : Type := A n × ℕ
  let μ := coins em (Σ n, B n)
  have one : μ.IsUnit := coins_isUnit em _
  have loc : one.exhaustion.LocallyNull (region B) := by
    intro N s
    have some (M : ℕ) : ∃ V : ℕ → Subsets (Σ n, B n), region B ≤ openSub V ∧
        ∀ n, n < M → Small μ (s + N) (V n) := by
      induction M with
      | zero =>
        exact ⟨⊤, by rw [openSub_top]; exact le_top, fun n h => absurd h (Nat.not_lt_zero n)⟩
      | succ M ih =>
        obtain ⟨V, hV, small⟩ := ih
        obtain ⟨a⟩ := hA M
        let f (i : ℕ) : Σ n, B n := ⟨M, a, i⟩
        have inj (i j : ℕ) (h : f i = f j) : i = j := by cases h; rfl
        refine ⟨V ⊓ onCopy M (hasAll (firsts f (s + N))), ?_, fun n hn k => ?_⟩
        · rw [openSub_inf]
          exact le_inf hV (region_le_hasAll _ fun e he => (mem_firsts he).elim fun _ h => h.2 ▸ rfl)
        · rcases Nat.lt_or_ge n M with lt | ge
          · exact small n lt (μ.mono inf_le_left _ _ k)
          · obtain rfl := Nat.le_antisymm (Nat.le_of_lt_succ hn) ge
            have k := μ.mono inf_le_right _ _ k
            rw [onCopy_self] at k
            have l := small_hasAll em (firsts_nodup inj (s + N))
            rw [firsts_length] at l
            exact l k
    obtain ⟨V, hV, small⟩ := some N
    refine ⟨V ⊓ cutAt N ⊤, by rw [openSub_inf]; exact inf_le_inf_right _ hV, fun lt => ?_⟩
    have le : V ⊓ cutAt N ⊤ ≤ cutAt N V := by
      rw [inf_comm]
      exact (cutAt_inf N ⊤ V).trans_eq (by rw [top_inf_eq])
    have k := sumTo_atMost (fun n hn => LowerReal.atMost_of_not_lt (small n hn)) _ _
      (copies_cutAt_le N _ _ _ ((copies μ).mono le _ _ lt))
    rw [Int.one_mul, Int.mul_one, Int.pow_add, Int.mul_comm] at k
    have k := Int.lt_of_mul_lt_mul_right k (Int.le_of_lt (two_pow_pos s))
    have p := Int.ofNat_le.mpr (Nat.le_of_lt (Nat.lt_two_pow_self (n := N)))
    rw [Int.natCast_pow] at p
    exact absurd k (Int.not_lt.mpr p)
  obtain ⟨W, hW, small⟩ := h _ _ one.exhaustion _ loc 1
  let M (n k : ℕ) (e : Σ n, B n) : Prop := e.1 = n ∧ Matters (W n).1 k e
  have some (n : ℕ) : ∃ k e, M n k e := by
    obtain ⟨l, hl, hl'⟩ := (Contains.finite (W n).2).2 _ (mem_of_region_le hW n)
    obtain ⟨e, he, k, hk⟩ := exists_matters em (W n).up
      (fun k => small (le_copies W n _ _ k)) l hl'
    exact ⟨k, e, hl e he, hk⟩
  -- The elements that matter at the first possible level.
  refine ⟨fun n a => ∃ k, (∃ i, M n k ⟨n, a, i⟩) ∧ ∀ j, (∃ e, M n j e) → k ≤ j, fun n => ?_⟩
  obtain ⟨k, ⟨⟨m, a, i⟩, hm, ha⟩, first⟩ := exists_first em (some n)
  obtain rfl : m = n := hm
  obtain ⟨l, hl⟩ := matters_finite em (W m).up k fun e => e.1 = m
  obtain ⟨l', hl'⟩ := exists_fibre m l
  refine ⟨a, l', fun b => ⟨fun ⟨j, ⟨i, hb⟩, low⟩ => List.mem_cons_of_mem _ ((hl' b).mpr ⟨i, ?_⟩),
    fun hb => ?_⟩⟩
  · obtain rfl := Nat.le_antisymm (low k ⟨_, rfl, ha⟩) (first j ⟨_, hb⟩)
    exact (hl _).mpr hb
  · rcases List.mem_cons.mp hb with rfl | hb
    · exact ⟨k, ⟨i, rfl, ha⟩, first⟩
    · obtain ⟨i, hi⟩ := (hl' b).mp hb
      exact ⟨k, ⟨i, (hl _).mp hi⟩, first⟩

/-- **The exact price of gluing null regions.** With excluded middle and unique choice, but no other
form of choice, a region that is null on each part of bounded measure is always null exactly when
finite multiple choice holds. -/
theorem nullGlues_iff (uc : UniqueChoice) : NullGlues ↔ FiniteMultipleChoice :=
  ⟨finiteChoice_of_nullGlues em, nullGlues_of_finite uc⟩

/-- Finite multiple choice gives countable multiple choice. -/
theorem multipleChoice_of_finite (uc : UniqueChoice) (mc : FiniteMultipleChoice) :
    CountableMultipleChoice :=
  multipleChoice_of_nullGlues em (nullGlues_of_finite uc mc)

end Constructive
