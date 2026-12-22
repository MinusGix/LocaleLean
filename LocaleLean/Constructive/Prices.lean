/-
Copyright (c) 2026 LocaleLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LocaleLean contributors
-/
import LocaleLean.Constructive.ListedOpen
import LocaleLean.Constructive.WeakRandom

/-! # What the classical statements about coins cost

Three classical statements about flips of coins are compared with logical principles, once for
all opens and once for listed opens.

| Statement | all opens | listed opens |
|---|---|---|
| A nonempty open covers the space under flips | excluded middle | Markov |
| An open that is not of less than full measure is full | excluded middle | Markov |
| One finite set of flips suffices | bounded partial numbers | LPO |

The first holds outright if "nonempty" is replaced by "contains a word" (`flips_cover_iff`).
-/

open SigmaCompleteLattice SigmaSublocale

namespace Constructive
open LowerValuation

/-- **Flips of an open cover the space exactly when the open contains a word.** -/
theorem flips_cover_iff (U : CoinOpen) :
    σSup (fun n => flips (word n) U) = ⊤ ↔ ∃ w, U.mem w := by
  constructor
  · intro h
    have k : (σSup fun n => flips (word n) U).mem [] := by rw [h]; trivial
    change Cover _ _ at k
    generalize ([] : List Bool) = v at k
    induction k with
    | base k => obtain ⟨n, k⟩ := k; exact ⟨_, k⟩
    | glue _ ih => exact ih true
  · rintro ⟨w, hw⟩
    refine top_unique fun v _ => ?_
    -- Every word as long as `w` can be flipped to `w`.
    have reach (w : List Bool) : ∀ v : List Bool, v.length = w.length → ∃ s, flip s v = w := by
      induction w with
      | nil => exact fun v hv => ⟨[], List.eq_nil_of_length_eq_zero hv⟩
      | cons b w ih =>
        intro v hv
        cases v with
        | nil => exact absurd hv (Nat.succ_ne_zero _).symm
        | cons c v =>
          obtain ⟨s, hs⟩ := ih v (Nat.succ.inj hv)
          refine ⟨xor b c :: s, ?_⟩
          rw [flip, hs, Bool.xor_assoc, Bool.xor_self, Bool.xor_false]
    have long (n : ℕ) : ∀ v : List Bool, w.length ≤ v.length + n →
        Cover (fun v => ∃ i, (flips (word i) U).mem v) v := by
      induction n with
      | zero =>
        intro v hv
        obtain ⟨s, hs⟩ := reach w (v.take w.length) (by rw [List.length_take]; omega)
        obtain ⟨i, rfl⟩ := word_surjective s
        refine .base ⟨i, ?_⟩
        have k := (flips (word i) U).append (w := v.take w.length) (v.drop w.length)
          (show U.mem (flip (word i) _) by rwa [hs])
        rwa [List.take_append_drop] at k
      | succ n ih =>
        exact fun v hv => .glue fun b => ih _ (by
          rw [List.length_append]
          change _ ≤ v.length + 1 + n
          omega)
    exact long w.length v (Nat.le_add_left _ _)

/-- The open that is the whole space if `p` holds and empty if it does not. -/
def constant (p : Prop) : CoinOpen := ⟨fun _ => p, fun _ h => h, fun h => h true⟩

theorem ne_bot_iff {U : CoinOpen} : U ≠ ⊥ ↔ ¬ ∀ w, ¬ U.mem w := by
  refine not_congr ⟨?_, fun h => bot_unique h⟩
  rintro rfl
  exact fun _ h => h

/-- For all opens, minimality with "nonempty" is excluded middle. -/
theorem flips_minimal_em :
    (∀ U : CoinOpen, U ≠ ⊥ → σSup (fun n => flips (word n) U) = ⊤) ↔ ∀ p : Prop, p ∨ ¬ p := by
  constructor
  · intro h p
    have k := (flips_cover_iff _).mp (h (constant (p ∨ ¬ p)) (ne_bot_iff.mpr fun no =>
      no [] (.inr fun hp => no [] (.inl hp))))
    exact k.elim fun _ => id
  · intro em U hU
    refine (flips_cover_iff U).mpr ((em _).resolve_right fun no => ne_bot_iff.mp hU ?_)
    exact fun w hw => no ⟨w, hw⟩

/-- "`α` has a `1`", as a listed open. -/
theorem listed_constant (α : ℕ → Bool) : Listed (constant (∃ n, α n = true)) :=
  ⟨fun n _ => α n, fun _ => Iff.rfl⟩

/-- **For listed opens, minimality with "nonempty" is Markov's principle.** -/
theorem listed_minimal_iff :
    (∀ U : CoinOpen, Listed U → U ≠ ⊥ → σSup (fun n => flips (word n) U) = ⊤) ↔ Markov := by
  constructor
  · intro h α no
    have ne : constant (∃ n, α n = true) ≠ ⊥ := ne_bot_iff.mpr fun none => no fun n => by
      cases e : α n with
      | false => rfl
      | true => exact (none [] ⟨n, e⟩).elim
    exact ((flips_cover_iff _).mp (h _ (listed_constant α) ne)).elim fun _ => id
  · rintro markov U ⟨α, hα⟩ hU
    -- Search through all words and all stages at once.
    let β (i : ℕ) : Bool := found (fun j => found (fun k => α k (word j)) i) i
    have hβ {i : ℕ} (h : β i = true) : ∃ w, U.mem w := by
      obtain ⟨j, _, h⟩ := found_iff.mp h
      obtain ⟨k, _, h⟩ := found_iff.mp h
      exact ⟨_, (hα _).mpr ⟨k, h⟩⟩
    obtain ⟨i, hi⟩ := markov β fun none => ne_bot_iff.mp hU fun w hw => by
      obtain ⟨j, rfl⟩ := word_surjective w
      obtain ⟨k, hk⟩ := (hα _).mp hw
      have l : β (j + k + 1) = true :=
        found_iff.mpr ⟨j, by omega, found_iff.mpr ⟨k, by omega, hk⟩⟩
      exact Bool.false_ne_true ((none _).symm.trans l)
    exact (flips_cover_iff U).mpr (hβ hi)

theorem stable_constant (p : Prop) : Stable flips (openSub (constant p)) := by
  intro s
  rw [pullback_openSub]
  rfl

theorem full_constant {p : Prop} : Full fair (constant p) ↔ p := by
  constructor
  · intro h
    obtain ⟨m, c, hc, l⟩ := h 0 0 (fair_top_lt (by decide))
    rw [Int.zero_mul] at hc
    have l' : Many (fun _ => False ∨ p) (0 + m) c := l.mono fun _ => .inr
    rcases l'.or_split with ⟨_, hp⟩ | none
    · exact hp
    · exact absurd (none.empty fun _ => id) (Int.not_le.mpr hc)
  · exact fun h => fair.mono fun _ _ => h

/-- **The classical dichotomy for coins is excluded middle.** -/
theorem dichotomy_em :
    (∀ Z, Stable flips Z → Null fair Z ∨ ∀ U, Z ≤ openSub U → Full fair U) ↔
      ∀ p : Prop, p ∨ ¬ p := by
  constructor
  · intro h p
    rcases h _ (stable_constant p) with null | full
    · refine .inr fun hp => ?_
      obtain ⟨U, hU, small⟩ := null 1
      have e : constant p = ⊤ := top_unique fun _ _ => hp
      rw [e, openSub_top] at hU
      have full := (ran_le_openSub_iff fair_finite).mp (le_top.trans hU)
      exact small (full _ _ (fair_top_lt (by decide)))
    · exact .inl (full_constant.mp (full _ le_rfl))
  · intro em Z st
    refine (em (Deficient fair Z)).imp (tail_zero_one st) fun no U hU n k ht => ?_
    exact (em _).resolve_right fun hn => no ⟨U, hU, n, k, hn, ht⟩

/-- For all opens, "not of less than full measure implies full" is excluded middle. -/
theorem full_em : (∀ U, ¬ LessThanFull fair U → Full fair U) ↔ ∀ p : Prop, p ∨ ¬ p := by
  constructor
  · refine fun h p => full_constant.mp (h _ fun ⟨n, k, no, ht⟩ => ?_)
    refine no (full_constant.mpr (.inr fun hp => no (full_constant.mpr (.inl hp) _ _ ht)) _ _ ht)
  · exact fun em U h n k ht => (em _).resolve_right fun no => h ⟨n, k, no, ht⟩

/-- **For listed opens it is Markov's principle.** -/
theorem listed_full_iff :
    (∀ U, Listed U → ¬ LessThanFull fair U → Full fair U) ↔ Markov := by
  constructor
  · refine fun h α no => full_constant.mp (h _ (listed_constant α) fun ⟨n, k, nl, ht⟩ => ?_)
    refine no fun i => ?_
    cases e : α i with
    | false => rfl
    | true => exact (nl (full_constant.mpr ⟨i, e⟩ _ _ ht)).elim
  · intro markov U hU h n k ht
    obtain ⟨β, hβ⟩ := hU.search n k
    refine hβ.mpr (markov β fun none => h ⟨n, k, fun l => ?_, ht⟩)
    obtain ⟨i, hi⟩ := hβ.mp l
    exact Bool.false_ne_true ((none i).symm.trans hi)

/-- **Kolmogorov's law, second half.** A sublocale that is stable under flips is not null
exactly when its neighbourhoods contain the weak random part. -/
theorem not_null_iff_weakRan {Z : SigmaSublocale CoinOpen} (st : Stable flips Z) :
    ¬ Null fair Z ↔ ∀ U, Z ≤ openSub U → weakRan fair fair_finite ≤ openSub U :=
  not_null_iff fair_finite ⟨1, fair_top_lt (by decide)⟩ (fun _ => tail_zero_one) st

end Constructive
