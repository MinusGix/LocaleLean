/-
Copyright (c) 2026 LocaleLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LocaleLean contributors
-/
import LocaleLean.Constructive.Pick

/-! # Many rounds of rules make a region nearly independent of the first coins

A rule `σ : ℕ → ℕ` turns a sequence of coins `x` into the sequence `x ∘ σ`. This is a map of the
space of coin sequences (`reindex`).

Take finitely many one-to-one rules that send the first `n` places to disjoint sets of places. Let
`rounds h K A i` be the part of `A` that stays in `A` under `i` rounds of these rules. Its measure
decreases with `i`, so in a long chain there is a round in which it hardly drops. In that round the
part is nearly unchanged by each rule. So an event of the first `n` coins has nearly the same chance
inside it as its translates by the rules. The translates are independent of each other, and their
average is close to its mean (`rounds_indep`). Which round is the right one depends on `A`, but the
last part is inside all of them.
-/

open SigmaCompleteLattice SigmaSublocale

namespace Constructive
open CoinOpen LowerValuation

/-! ### Reading by a rule, as a map of the space of coin sequences -/

theorem mem_pick_mono {U : CoinOpen} {σ : ℕ → ℕ} {m n : ℕ} (le : m ≤ n) {v : List Bool}
    (h : U.mem (pick σ m v)) : U.mem (pick σ n v) := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le le
  rw [pick_add]
  exact U.append _ h

/-- The sequences `x` with `x ∘ σ` in `U`. -/
def reindexOpen (σ : ℕ → ℕ) (U : CoinOpen) : CoinOpen where
  mem v := ∃ m, ∀ u, Fits σ m (v ++ u).length → U.mem (pick σ m (v ++ u))
  append w h := h.imp fun m h u hu => by
    rw [List.append_assoc] at hu ⊢
    exact h _ hu
  glue {v} h := by
    obtain ⟨m, hm⟩ := h true
    obtain ⟨n, hn⟩ := h false
    refine ⟨m + n, fun u hu => ?_⟩
    have key : ∀ b u, Fits σ (m + n) (v ++ [b] ++ u).length →
        U.mem (pick σ (m + n) (v ++ [b] ++ u)) := fun b u hu => by
      cases b with
      | true =>
        exact mem_pick_mono (Nat.le_add_right m n)
          (hm u (hu.mono (Nat.le_add_right m n) (Nat.le_refl _)))
      | false =>
        exact mem_pick_mono (Nat.le_add_left n m)
          (hn u (hu.mono (Nat.le_add_left n m) (Nat.le_refl _)))
    cases u with
    | nil =>
      rw [List.append_nil] at hu ⊢
      have k := key true [] (hu.mono (Nat.le_refl _) (by
        rw [List.append_nil, List.length_append]; exact Nat.le_add_right _ _))
      rwa [List.append_nil, pick_append hu] at k
    | cons b u =>
      have k := key b u (by rwa [List.append_assoc])
      rwa [List.append_assoc] at k

theorem mem_reindexOpen {σ : ℕ → ℕ} {U : CoinOpen} {m : ℕ} {v : List Bool}
    (fit : Fits σ m v.length) (h : U.mem (pick σ m v)) : (reindexOpen σ U).mem v :=
  ⟨m, fun u _ => by rwa [pick_append fit]⟩

theorem cover_of_pick {σ : ℕ → ℕ} {A B : List Bool → Prop}
    (le : ∀ m v, Fits σ m v.length → A (pick σ m v) → B v) {w : List Bool} (h : Cover A w) :
    ∀ v m, Fits σ m v.length → pick σ m v = w → Cover B v := by
  induction h with
  | base h => exact fun v m fit e => .base (le m v fit (by rwa [e]))
  | glue _ ih =>
    intro v m fit e
    obtain ⟨T, hT⟩ := exists_fits σ (m + 1)
    refine cover_of_later T fun u hu => ?_
    refine ih ((v ++ u).getD (σ m) false) (v ++ u) (m + 1) (hT.mono (Nat.le_refl _) ?_) ?_
    · rw [List.length_append, hu]
      exact Nat.le_add_left _ _
    · rw [pick_add, pick_append fit, e]
      rfl

/-- The rule `σ`, as a map of the space of coin sequences. -/
def reindex (σ : ℕ → ℕ) : CoinOpen →σ CoinOpen where
  toFun := reindexOpen σ
  map_inf' U V := by
    apply CoinOpen.ext
    funext v
    refine propext ⟨fun ⟨m, h⟩ => ⟨⟨m, fun u hu => (h u hu).1⟩, ⟨m, fun u hu => (h u hu).2⟩⟩, ?_⟩
    rintro ⟨⟨m, hm⟩, ⟨n, hn⟩⟩
    exact ⟨m + n, fun u hu => ⟨mem_pick_mono (Nat.le_add_right m n)
      (hm u (hu.mono (Nat.le_add_right m n) (Nat.le_refl _))),
      mem_pick_mono (Nat.le_add_left n m)
        (hn u (hu.mono (Nat.le_add_left n m) (Nat.le_refl _)))⟩⟩
  map_top' := CoinOpen.ext <| funext fun _ => propext
    ⟨fun _ => trivial, fun _ => ⟨0, fun _ _ => trivial⟩⟩
  map_bot' := by
    apply CoinOpen.ext
    funext v
    refine propext ⟨fun ⟨m, h⟩ => ?_, False.elim⟩
    obtain ⟨T, hT⟩ := exists_fits σ m
    exact h (List.replicate T true) (hT.mono (Nat.le_refl _) (by
      rw [List.length_append, List.length_replicate]; exact Nat.le_add_left _ _))
  map_σSup' f := by
    apply CoinOpen.ext
    funext v
    refine propext ⟨fun ⟨m, h⟩ => ?_, fun h => ?_⟩
    · obtain ⟨T, hT⟩ := exists_fits σ m
      refine cover_of_later T fun u hu => ?_
      have fit : Fits σ m (v ++ u).length := hT.mono (Nat.le_refl _) (by
        rw [List.length_append, hu]; exact Nat.le_add_left _ _)
      exact cover_of_pick (fun m v fit ⟨i, h⟩ => ⟨i, mem_reindexOpen fit h⟩) (h u fit) _ m fit rfl
    · refine Cover.le (U := reindexOpen σ (σSup f)) ?_ h
      rintro w ⟨i, m, h⟩
      exact ⟨m, fun u hu => .base ⟨i, h u hu⟩⟩

/-! ### Rounds of rules -/

/-- The places read by the first `n` steps of `σ` are before `reach σ n`. -/
def reach (σ : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | n + 1 => reach σ n + (σ n + 1)

theorem reach_mono (σ : ℕ → ℕ) {m n : ℕ} (h : m ≤ n) : reach σ m ≤ reach σ n := by
  induction h with
  | refl => exact Nat.le_refl _
  | step _ ih => exact Nat.le_trans ih (Nat.le_add_right _ _)

theorem fits_reach (σ : ℕ → ℕ) (n : ℕ) : Fits σ n (reach σ n) := fun i hi =>
  Nat.lt_of_lt_of_le (Nat.lt_of_lt_of_le (Nat.lt_succ_self _) (Nat.le_add_left _ (reach σ i)))
    (reach_mono σ hi)

/-- Enough coins to read the first `n` places by each of the first `K` rules. -/
def reachAll (h : ℕ → ℕ → ℕ) (n : ℕ) : ℕ → ℕ
  | 0 => n
  | K + 1 => reachAll h n K + reach (h K) n

theorem le_reachAll (h : ℕ → ℕ → ℕ) (n K : ℕ) : n ≤ reachAll h n K := by
  induction K with
  | zero => exact Nat.le_refl _
  | succ K ih => exact Nat.le_trans ih (Nat.le_add_right _ _)

theorem fits_reachAll {h : ℕ → ℕ → ℕ} {n K j : ℕ} (hj : j < K) :
    Fits (h j) n (reachAll h n K) := by
  induction K with
  | zero => exact absurd hj (Nat.not_lt_zero j)
  | succ K ih =>
    rcases Nat.lt_or_ge j K with lt | ge
    · exact (ih lt).mono (Nat.le_refl _) (Nat.le_add_right _ _)
    · obtain rfl := Nat.le_antisymm (Nat.le_of_lt_succ hj) ge
      exact (fits_reach _ n).mono (Nat.le_refl _) (Nat.le_add_left _ _)

/-- How many coins are read in `i` rounds of the first `K` rules, starting from `m` coins. -/
def lengths (h : ℕ → ℕ → ℕ) (K m : ℕ) : ℕ → ℕ
  | 0 => m
  | i + 1 => reachAll h (lengths h K m i) K

theorem lengths_mono (h : ℕ → ℕ → ℕ) (K m : ℕ) {i j : ℕ} (le : i ≤ j) :
    lengths h K m i ≤ lengths h K m j := by
  induction le with
  | refl => exact Nat.le_refl _
  | step _ ih => exact Nat.le_trans ih (le_reachAll _ _ _)

/-- The meet of the first `n` opens. -/
def below (f : ℕ → CoinOpen) : ℕ → CoinOpen
  | 0 => ⊤
  | n + 1 => below f n ⊓ f n

theorem mem_below {f : ℕ → CoinOpen} {n : ℕ} {v : List Bool} (h : (below f n).mem v) :
    ∀ i, i < n → (f i).mem v := by
  induction n with
  | zero => exact fun i hi => absurd hi (Nat.not_lt_zero i)
  | succ n ih =>
    intro i hi
    rcases Nat.lt_or_ge i n with lt | ge
    · exact ih h.1 i lt
    · obtain rfl := Nat.le_antisymm (Nat.le_of_lt_succ hi) ge
      exact h.2

theorem le_below {Z : SigmaSublocale CoinOpen} {f : ℕ → CoinOpen} (h : ∀ i, Z ≤ openSub (f i))
    (n : ℕ) : Z ≤ openSub (below f n) := by
  induction n with
  | zero => rw [below, openSub_top]; exact le_top
  | succ n ih => rw [below, openSub_inf]; exact le_inf ih (h n)

/-- The part that stays in `A` under `i` rounds of the first `K` rules. -/
def rounds (h : ℕ → ℕ → ℕ) (K : ℕ) (A : CoinOpen) : ℕ → CoinOpen
  | 0 => A
  | i + 1 => rounds h K A i ⊓ below (fun j => reindex (h j) (rounds h K A i)) K

theorem le_rounds {Z : SigmaSublocale CoinOpen} {h : ℕ → ℕ → ℕ}
    (st : ∀ j U, Z ≤ openSub U → Z ≤ openSub (reindex (h j) U)) {A : CoinOpen}
    (hA : Z ≤ openSub A) (K i : ℕ) : Z ≤ openSub (rounds h K A i) := by
  induction i with
  | zero => exact hA
  | succ i ih => rw [rounds, openSub_inf]; exact le_inf ih (le_below (fun j => st j _ ih) K)

/-! ### Deciding membership from finitely many coins -/

/-- Whether all of the first `n` tests succeed. -/
def allBelow (f : ℕ → Bool) : ℕ → Bool
  | 0 => true
  | n + 1 => allBelow f n && f n

theorem allBelow_iff {f : ℕ → Bool} {n : ℕ} : allBelow f n = true ↔ ∀ i, i < n → f i = true := by
  induction n with
  | zero => exact ⟨fun _ i hi => absurd hi (Nat.not_lt_zero i), fun _ => rfl⟩
  | succ n ih =>
    rw [allBelow, Bool.and_eq_true, ih]
    refine ⟨fun h i hi => ?_, fun h => ⟨fun i hi => h i (Nat.lt_succ_of_lt hi), h n
      (Nat.lt_succ_self n)⟩⟩
    rcases Nat.lt_or_ge i n with lt | ge
    · exact h.1 i lt
    · obtain rfl := Nat.le_antisymm (Nat.le_of_lt_succ hi) ge
      exact h.2

/-- The test for `rounds`, if `a` tests the words of length `m`. -/
def holds (h : ℕ → ℕ → ℕ) (K m : ℕ) (a : List Bool → Bool) : ℕ → List Bool → Bool
  | 0, v => a (v.take m)
  | i + 1, v => holds h K m a i v &&
      allBelow (fun j => holds h K m a i (pick (h j) (lengths h K m i) v)) K

section Holds
variable {h : ℕ → ℕ → ℕ} {K m : ℕ} {a : List Bool → Bool}

theorem holds_append {i : ℕ} : ∀ {v : List Bool}, lengths h K m i ≤ v.length → ∀ u,
    holds h K m a i (v ++ u) = holds h K m a i v := by
  induction i with
  | zero => exact fun hv u => congrArg a (List.take_append_of_le_length hv)
  | succ i ih =>
    intro v hv u
    have le := Nat.le_trans (lengths_mono h K m (Nat.le_succ i)) hv
    have e : ∀ n, n ≤ K →
        allBelow (fun j => holds h K m a i (pick (h j) (lengths h K m i) (v ++ u))) n =
          allBelow (fun j => holds h K m a i (pick (h j) (lengths h K m i) v)) n := by
      intro n hn
      induction n with
      | zero => rfl
      | succ n ihn =>
        rw [allBelow, allBelow, ihn (Nat.le_of_succ_le hn),
          pick_append ((fits_reachAll hn).mono (Nat.le_refl _) hv)]
    rw [holds, holds, ih le, e K (Nat.le_refl K)]

theorem holds_take {i : ℕ} {v : List Bool} (hv : lengths h K m i ≤ v.length) :
    holds h K m a i (v.take (lengths h K m i)) = holds h K m a i v := by
  have e := holds_append (a := a) (h := h) (K := K) (m := m) (i := i)
    (v := v.take (lengths h K m i)) (Nat.le_of_eq (List.length_take_of_le hv).symm)
    (v.drop (lengths h K m i))
  rw [List.take_append_drop] at e
  exact e.symm

theorem holds_mono {i j : ℕ} (le : i ≤ j) {v : List Bool} (k : holds h K m a j v = true) :
    holds h K m a i v = true := by
  induction le with
  | refl => exact k
  | step _ ih =>
    rw [holds, Bool.and_eq_true] at k
    exact ih k.1

theorem holds_pick {i j : ℕ} (hj : j < K) {v : List Bool}
    (k : holds h K m a (i + 1) v = true) :
    holds h K m a i (pick (h j) (lengths h K m i) v) = true := by
  rw [holds, Bool.and_eq_true] at k
  exact allBelow_iff.mp k.2 j hj

end Holds

/-- A property that holds from some number on, for each of finitely many things, holds for all of
them from some number on. -/
theorem late_list {α : Type*} {P : α → ℕ → Prop} (l : List α)
    (h : ∀ x ∈ l, ∃ m₀, ∀ m, m₀ ≤ m → P x m) : ∃ m₀, ∀ m, m₀ ≤ m → ∀ x ∈ l, P x m := by
  induction l with
  | nil => exact ⟨0, fun _ _ _ h => absurd h List.not_mem_nil⟩
  | cons x l ih =>
    obtain ⟨m, hm⟩ := h x (.head _)
    obtain ⟨n, hn⟩ := ih fun y hy => h y (.tail _ hy)
    refine ⟨m + n, fun k hk y hy => ?_⟩
    rcases List.mem_cons.mp hy with rfl | hy
    · exact hm k (Nat.le_trans (Nat.le_add_right _ _) hk)
    · exact hn k (Nat.le_trans (Nat.le_add_left _ _) hk) y hy

theorem late_below {P : ℕ → ℕ → Prop} (n : ℕ) (h : ∀ i, i < n → ∃ m₀, ∀ m, m₀ ≤ m → P i m) :
    ∃ m₀, ∀ m, m₀ ≤ m → ∀ i, i < n → P i m := by
  induction n with
  | zero => exact ⟨0, fun _ _ i hi => absurd hi (Nat.not_lt_zero i)⟩
  | succ n ih =>
    obtain ⟨m, hm⟩ := h n (Nat.lt_succ_self n)
    obtain ⟨k, hk⟩ := ih fun i hi => h i (Nat.lt_succ_of_lt hi)
    refine ⟨m + k, fun j hj i hi => ?_⟩
    rcases Nat.lt_or_ge i n with lt | ge
    · exact hk j (Nat.le_trans (Nat.le_add_left _ _) hj) i lt
    · obtain rfl := Nat.le_antisymm (Nat.le_of_lt_succ hi) ge
      exact hm j (Nat.le_trans (Nat.le_add_right _ _) hj)

theorem Many.late {P : ℕ → List Bool → Prop} {n : ℕ} {c : ℤ}
    (h : Many (fun v => ∃ m₀, ∀ m, m₀ ≤ m → P m v) n c) :
    ∃ m₀, ∀ m, m₀ ≤ m → Many (P m) n c := by
  induction n generalizing P c with
  | zero =>
    rcases h with h | ⟨h, m, hm⟩
    · exact ⟨0, fun _ _ => .inl h⟩
    · exact ⟨m, fun k hk => .inr ⟨h, hm k hk⟩⟩
  | succ n ih =>
    obtain ⟨i, j, e, hi, hj⟩ := h
    obtain ⟨m, hm⟩ := ih hi
    obtain ⟨k, hk⟩ := ih hj
    exact ⟨m + k, fun l hl => ⟨i, j, e, hm l (Nat.le_trans (Nat.le_add_right _ _) hl),
      hk l (Nat.le_trans (Nat.le_add_left _ _) hl)⟩⟩

/-- `a` accepts all words of length `m` in `A`. -/
def Accepts (A : CoinOpen) (m : ℕ) (a : List Bool → Bool) : Prop :=
  ∀ w : List Bool, w.length = m → A.mem w → a w = true

/-- If a word is in `rounds`, then the test succeeds once it looks at enough coins. -/
theorem late_holds (h : ℕ → ℕ → ℕ) (K : ℕ) (A : CoinOpen) (i : ℕ) : ∀ {v : List Bool},
    (rounds h K A i).mem v → ∃ m₀, ∀ m, m₀ ≤ m → ∀ a, Accepts A m a → ∀ u,
      lengths h K m i ≤ (v ++ u).length → holds h K m a i (v ++ u) = true := by
  induction i with
  | zero =>
    intro v hv
    refine ⟨v.length, fun m hm a ha u hu => ha _ (List.length_take_of_le hu) ?_⟩
    rw [List.take_append, List.take_of_length_le hm]
    exact A.append _ hv
  | succ i ih =>
    intro v hv
    obtain ⟨m₁, h₁⟩ := ih hv.1
    have each (j : ℕ) (hj : j < K) : ∃ m₀, ∀ m, m₀ ≤ m → ∀ a, Accepts A m a → ∀ u,
        lengths h K m (i + 1) ≤ (v ++ u).length →
          holds h K m a i (pick (h j) (lengths h K m i) (v ++ u)) = true := by
      obtain ⟨q, hq⟩ : (reindexOpen (h j) (rounds h K A i)).mem v := mem_below hv.2 j hj
      obtain ⟨r, hr⟩ := exists_fits (h j) q
      have fit (x : List Bool) (hx : x.length = r) : Fits (h j) q (v ++ x).length :=
        hr.mono (Nat.le_refl _) (by rw [List.length_append, hx]; exact Nat.le_add_left _ _)
      obtain ⟨m₂, h₂⟩ := late_list (words r) fun x hx => ih (hq x (fit x (length_of_mem_words hx)))
      refine ⟨m₂ + q, fun m hm a ha u hu => ?_⟩
      have lq : q ≤ lengths h K m i := Nat.le_trans (Nat.le_trans (Nat.le_add_left _ _) hm)
        (lengths_mono h K m (Nat.zero_le i))
      obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le lq
      let u' := u ++ List.replicate r true
      have hu' : r ≤ u'.length := by
        rw [List.length_append, List.length_replicate]; exact Nat.le_add_left _ _
      have e : pick (h j) (lengths h K m i) (v ++ u) =
          pick (h j) q (v ++ u'.take r) ++ pick (fun k => h j (q + k)) d (v ++ u') := by
        rw [← pick_append ((fits_reachAll hj).mono (Nat.le_refl _) hu) (List.replicate r true),
          List.append_assoc]
        change pick (h j) (lengths h K m i) (v ++ u') = _
        rw [hd, pick_add]
        congr 1
        conv_lhs => rw [← List.take_append_drop r u', ← List.append_assoc]
        exact pick_append (fit _ (List.length_take_of_le hu')) _
      rw [e]
      refine h₂ m (Nat.le_trans (Nat.le_add_right _ _) hm) _ (mem_words
        (List.length_take_of_le hu')) a ha _ ?_
      rw [← e, length_pick]
    obtain ⟨m₂, h₂⟩ := late_below K each
    refine ⟨m₁ + m₂, fun m hm a ha u hu => ?_⟩
    rw [holds, Bool.and_eq_true]
    exact ⟨h₁ m (Nat.le_trans (Nat.le_add_right _ _) hm) a ha u
      (Nat.le_trans (lengths_mono h K m (Nat.le_succ i)) hu),
      allBelow_iff.mpr fun j hj => h₂ m (Nat.le_trans (Nat.le_add_left _ _) hm) j hj a ha u hu⟩

/-! ### Near independence -/

/-- A long decreasing chain has a step that hardly drops. -/
theorem exists_small_drop {s : ℕ → ℤ} {D : ℤ} {t : ℕ} (ht : 0 < t) (h : s 0 - s t ≤ D) :
    ∃ i, i < t ∧ t * (s i - s (i + 1)) ≤ D := by
  have key (k : ℕ) : (∃ i, i < k ∧ t * (s i - s (i + 1)) ≤ D) ∨
      k * D + k ≤ t * (s 0 - s k) := by
    induction k with
    | zero => exact .inr (Int.le_of_eq (by rw [Int.natCast_zero]; ring))
    | succ k ih =>
      rcases ih with ⟨i, hi, h⟩ | ih
      · exact .inl ⟨i, Nat.lt_succ_of_lt hi, h⟩
      · rcases Decidable.em (D < t * (s k - s (k + 1))) with lt | ge
        · refine .inr (Int.le_trans (Int.le_of_eq ?_) (Int.le_trans
            (Int.add_le_add ih (Int.add_one_le_iff.mpr lt)) (Int.le_of_eq ?_)))
          · rw [Int.natCast_add]
            push_cast
            ring
          · ring
        · exact .inl ⟨k, Nat.lt_succ_self k, Int.not_lt.mp ge⟩
  rcases key t with h | k
  · exact h
  · have tpos : (0 : ℤ) < t := Int.natCast_pos.mpr ht
    have l := Int.mul_le_mul_of_nonneg_left h (Int.le_of_lt tpos)
    exact absurd (Int.le_trans k l) (Int.not_le.mpr (Int.lt_add_of_pos_right _ tpos))

theorem take_pick {σ : ℕ → ℕ} {n l : ℕ} (h : n ≤ l) (v : List Bool) :
    (pick σ l v).take n = pick σ n v := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h
  rw [pick_add, List.take_left' (length_pick n σ v)]

section Independent
variable {h : ℕ → ℕ → ℕ} {m n t T : ℕ} {a : List Bool → Bool} {x : List Bool → ℤ}

/-- One round that hardly drops. Here `X` is the measure of an event together with `rounds`, `s` and
`s'` are the measures before and after the round. All are counts of words of length `T`. -/
theorem round_indep (inj : ∀ j p q, h j p = h j q → p = q)
    (disj : ∀ i j, i < j → j < t * t → ∀ p q, p < n → q < n → h i p ≠ h j q)
    (ht : 0 < t) (hn : n ≤ m) {i : ℕ} (hT : lengths h (t * t) m (i + 1) ≤ T)
    (hx : ∀ w : List Bool, w.length = n → 0 ≤ x w ∧ x w ≤ 1) :
    t * (2 ^ n * (total T (fun v => ind (holds h (t * t) m a i v) * x (v.take n)) -
        (total T (fun v => ind (holds h (t * t) m a i v)) -
          total T fun v => ind (holds h (t * t) m a (i + 1) v))) -
      total n x * total T fun v => ind (holds h (t * t) m a (i + 1) v)) ≤ 2 ^ n * 2 ^ T := by
  let l := lengths h (t * t) m i
  let P (v : List Bool) : ℤ := ind (holds h (t * t) m a i v)
  let P' (v : List Bool) : ℤ := ind (holds h (t * t) m a (i + 1) v)
  let s := total T P
  let s' := total T P'
  let X := total T fun v => P v * x (v.take n)
  have nl : n ≤ l := Nat.le_trans hn (lengths_mono h (t * t) m (Nat.zero_le i))
  have lT : l ≤ T := Nat.le_trans (lengths_mono h (t * t) m (Nat.le_succ i)) hT
  have fitl {j : ℕ} (hj : j < t * t) : Fits (h j) l T :=
    (fits_reachAll hj).mono (Nat.le_refl _) hT
  have fitn {j : ℕ} (hj : j < t * t) : Fits (h j) n T := (fitl hj).mono nl (Nat.le_refl _)
  have dis (j k : ℕ) : Distinct (h j) k := fun p q _ _ e => inj j p q e
  have move {j : ℕ} (hj : j < t * t) (f : List Bool → ℤ) :
      total T (fun v => f (v.take l)) = total T fun v => f (pick (h j) l v) := by
    rw [← total_pick_eq (σ := fun i => i) (fun i hi => Nat.lt_of_lt_of_le hi lT)
      (fun _ _ _ _ e => e) (fitl hj) (dis j l)]
    exact total_congr fun v hv => by rw [take_eq_pick (by rw [hv]; exact lT)]
  have eP (v : List Bool) (hv : v.length = T) : P (v.take l) = P v :=
    congrArg ind (holds_take (by rw [hv]; exact lT))
  have eX {j : ℕ} (hj : j < t * t) :
      X = total T fun v => P (pick (h j) l v) * x (pick (h j) n v) := by
    refine (total_congr fun v hv => ?_).trans ((move hj fun w => P w * x (w.take n)).trans
      (total_congr fun v _ => by rw [take_pick nl]))
    rw [eP v hv, List.take_take, Nat.min_eq_left nl]
  have es {j : ℕ} (hj : j < t * t) : s = total T fun v => P (pick (h j) l v) :=
    (total_congr fun v hv => (eP v hv).symm).trans (move hj P)
  have one {j : ℕ} (hj : j < t * t) :
      2 ^ n * (X - (s - s')) - total n x * s' ≤
        total T fun v => P' v * centered n x (pick (h j) n v) := by
    have le : X ≤ total T (fun v => P' v * x (pick (h j) n v)) + (s - s') := by
      have k : total T (fun v => P (pick (h j) l v) * x (pick (h j) n v)) ≤
          total T fun v => P' v * x (pick (h j) n v) + (P (pick (h j) l v) + -1 * P' v) := by
        refine total_mono fun v _ => ?_
        have hy := hx _ (length_pick n (h j) v)
        change ind _ * _ ≤ ind _ * _ + (ind _ + -1 * ind _)
        cases k' : holds h (t * t) m a (i + 1) v with
        | true =>
          rw [holds_pick hj k']
          exact Int.le_of_eq (by change 1 * _ = 1 * _ + (1 + -1 * 1); ring)
        | false =>
          cases holds h (t * t) m a i (pick (h j) (lengths h (t * t) m i) v) with
          | true => change 1 * _ ≤ 0 * _ + (1 + -1 * 0); omega
          | false => exact Int.le_of_eq (by change 0 * _ = 0 * _ + (0 + -1 * 0); ring)
      rw [total_add, total_add, total_mul, ← eX hj, ← es hj] at k
      refine Int.le_trans k (Int.le_of_eq ?_)
      ring
    have e : total T (fun v => P' v * centered n x (pick (h j) n v)) =
        2 ^ n * total T (fun v => P' v * x (pick (h j) n v)) + -total n x * s' := by
      rw [← total_mul, ← total_mul, ← total_add]
      exact total_congr fun v _ => by rw [centered]; ring
    have k := Int.mul_le_mul_of_nonneg_left (Int.sub_right_le_of_le_add le)
      (Int.le_of_lt (two_pow_pos n))
    rw [e, Int.neg_mul]
    exact Int.sub_le_sub_right k _
  have sum : ∀ J : ℕ, J ≤ t * t → J * (2 ^ n * (X - (s - s')) - total n x * s') ≤
      total T fun v => P' v * picks h n (centered n x) J v := by
    intro J hJ
    induction J with
    | zero =>
      have e : total T (fun v => P' v * picks h n (centered n x) 0 v) = 0 :=
        (total_congr fun v _ => Int.mul_zero _).trans ((total_const T 0).trans (Int.zero_mul _))
      rw [e, Int.natCast_zero, Int.zero_mul]
    | succ J ih =>
      have e : total T (fun v => P' v * picks h n (centered n x) (J + 1) v) =
          total T (fun v => P' v * picks h n (centered n x) J v) +
            total T fun v => P' v * centered n x (pick (h J) n v) :=
        (total_congr fun v _ => Int.mul_add _ _ _).trans (total_add _ _ _)
      rw [e]
      refine Int.le_trans (Int.le_of_eq ?_) (Int.add_le_add (ih (Nat.le_of_succ_le hJ)) (one hJ))
      rw [Int.natCast_add]
      push_cast
      ring
  exact le_of_variance ht (fun v _ => ind_cases _) (sum (t * t) (Nat.le_refl _))
    (total_picks_sq (fun _ hj => fitn hj) (fun j _ => dis j n) disj (total_centered n x)
      (centered_sq hx))

/-- **After many rounds, what stays in `A` is nearly independent of the first coins.** -/
theorem rounds_indep (inj : ∀ j p q, h j p = h j q → p = q)
    (disj : ∀ i j, i < j → j < t * t → ∀ p q, p < n → q < n → h i p ≠ h j q)
    (ht : 0 < t) (hn : n ≤ m) (hT : lengths h (t * t) m t ≤ T)
    (hx : ∀ w : List Bool, w.length = n → 0 ≤ x w ∧ x w ≤ 1) :
    t * (total T (fun v => ind (holds h (t * t) m a t v) * x (v.take n)) * 2 ^ T -
      total T (fun v => x (v.take n)) * total T fun v => ind (a (v.take m))) ≤
        2 * (2 ^ T * 2 ^ T) := by
  let s (i : ℕ) : ℤ := total T fun v => ind (holds h (t * t) m a i v)
  let X (i : ℕ) : ℤ := total T fun v => ind (holds h (t * t) m a i v) * x (v.take n)
  let b := total T fun v => x (v.take n)
  let N : ℤ := 2 ^ T
  have Npos : 0 < N := two_pow_pos T
  have tpos : (0 : ℤ) < t := Int.natCast_pos.mpr ht
  have ppos : (0 : ℤ) < 2 ^ n := two_pow_pos n
  have nT : n ≤ T := Nat.le_trans (Nat.le_trans hn (lengths_mono h (t * t) m (Nat.zero_le t))) hT
  have hx' (v : List Bool) (hv : v.length = T) := hx (v.take n)
    (List.length_take_of_le (by rw [hv]; exact nT))
  have s0 : s 0 ≤ N := by
    have k : s 0 ≤ total T fun _ => 1 := total_mono fun v _ => by
      cases holds h (t * t) m a 0 v <;> decide
    rwa [total_const, Int.one_mul] at k
  have st : 0 ≤ s t := total_nonneg fun _ _ => ind_nonneg _
  obtain ⟨i, hi, drop⟩ := exists_small_drop (s := s) (D := N) ht (by omega)
  have step := round_indep (a := a) inj disj ht hn (i := i)
    (Nat.le_trans (lengths_mono h (t * t) m hi) hT) hx
  change t * (2 ^ n * (X i - (s i - s (i + 1))) - total n x * s (i + 1)) ≤ 2 ^ n * N at step
  have eb : b * 2 ^ n = total n x * N := by
    rw [← total_pick n T (fun i => i) (fun i hi => Nat.lt_of_lt_of_le hi nT)
      (fun _ _ _ _ e => e) x]
    exact congrArg (· * 2 ^ n) (total_congr fun v hv => by
      rw [take_eq_pick (by rw [hv]; exact nT)])
  have b0 : 0 ≤ b := total_nonneg fun v hv => (hx' v hv).1
  have leX : X t ≤ X i := total_mono fun v hv => Int.mul_le_mul_of_nonneg_right
    (ind_mono fun k => holds_mono (Nat.le_of_lt hi) k) (hx' v hv).1
  have les : s (i + 1) ≤ s 0 := total_mono fun v _ => ind_mono fun k =>
    holds_mono (Nat.zero_le _) k
  have main : t * (X i * N - b * s (i + 1)) ≤ 2 * (N * N) := by
    refine Int.le_of_mul_le_mul_left ?_ ppos
    have k1 := Int.mul_le_mul_of_nonneg_left step (Int.le_of_lt Npos)
    have k2 := Int.mul_le_mul_of_nonneg_left drop
      (Int.mul_nonneg (Int.le_of_lt ppos) (Int.le_of_lt Npos))
    calc 2 ^ n * (t * (X i * N - b * s (i + 1)))
        = t * (2 ^ n * X i * N - b * 2 ^ n * s (i + 1)) := by ring
      _ = N * (t * (2 ^ n * (X i - (s i - s (i + 1))) - total n x * s (i + 1))) +
          2 ^ n * N * (t * (s i - s (i + 1))) := by rw [eb]; ring
      _ ≤ N * (2 ^ n * N) + 2 ^ n * N * N := Int.add_le_add k1 k2
      _ = 2 ^ n * (2 * (N * N)) := by ring
  refine Int.le_trans (Int.mul_le_mul_of_nonneg_left ?_ (Int.le_of_lt tpos)) main
  exact Int.sub_le_sub (Int.mul_le_mul_of_nonneg_right leX (Int.le_of_lt Npos))
    (Int.mul_le_mul_of_nonneg_left les b0)

end Independent
end Constructive
