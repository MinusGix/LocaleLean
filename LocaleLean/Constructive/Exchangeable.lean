/-
Copyright (c) 2026 LocaleLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LocaleLean contributors
-/
import LocaleLean.Constructive.ListedOpen
import LocaleLean.Constructive.Fan
import LocaleLean.Constructive.Total

/-! # The zero-one law for rearrangements, without choice

A sublocale of the space of coin sequences that is stable under exchanging neighbouring coins, and
that has less than full measure, is null (`exchangeable_zero_one`). This is the law of Hewitt and
Savage for arbitrary regions.

The proof gives small neighbourhoods explicitly, like the one for flips. Let the region be inside
`U` and inside `A`. For a word `w` of `U` of length `n`, keep the sequences that begin with `w` and
stay in `A` under every rearrangement of the first `M` coins. If `M` is large compared to `n`, then
being in this smaller set hardly depends on the first `n` coins (`mixing`). So the bounds for `U`
and `A` multiply, up to an error that can be chosen in advance (`AtMost.improveSwap`).

Two words are rearrangements of each other if they have the same length and equally many heads. This
is easy to decide, while the test for `List.Perm` in Lean uses choice.
-/

open SigmaCompleteLattice SigmaSublocale

namespace Constructive
open CoinOpen LowerValuation

/-! ### Exchanging neighbours -/

/-- Exchange the letters at places `k` and `k + 1`. -/
def adj : ℕ → List Bool → List Bool
  | 0 => swap
  | k + 1 => under (adj k)

theorem adj_append {k : ℕ} : ∀ {x : List Bool}, k + 2 ≤ x.length → ∀ r,
    adj k (x ++ r) = adj k x ++ r := by
  induction k with
  | zero =>
    intro x h r
    match x, h with
    | _ :: _ :: _, _ => rfl
  | succ k ih =>
    intro x h r
    match x, h with
    | a :: x, h => exact congrArg (a :: ·) (ih (Nat.le_of_succ_le_succ h) r)

theorem length_adj (k : ℕ) : ∀ x, (adj k x).length = x.length := by
  induction k with
  | zero =>
    intro x
    match x with
    | [] => rfl
    | [_] => rfl
    | _ :: _ :: _ => rfl
  | succ k ih =>
    intro x
    match x with
    | [] => rfl
    | a :: x => exact congrArg Nat.succ (ih x)

/-- Being covered can be tested on all later words of one length. -/
theorem cover_of_later {A : List Bool → Prop} (n : ℕ) {w : List Bool}
    (h : ∀ u : List Bool, u.length = n → Cover A (w ++ u)) : Cover A w := by
  have k := cover_of_depth (A := Cover A) h
  clear h
  induction k with
  | base h => exact h
  | glue _ ih => exact .glue ih

/-- Exchanging two neighbouring coins, as a map of the space of coin sequences. -/
def swaps (k : ℕ) : CoinOpen →σ CoinOpen where
  toFun U :=
    { mem v := ∀ u, k + 2 ≤ (v ++ u).length → U.mem (adj k (v ++ u))
      append := fun {v} w h u hu => by
        rw [List.append_assoc] at hu ⊢
        exact h _ hu
      glue := fun {v} h u hu => by
        cases u with
        | nil =>
          rw [List.append_nil] at hu ⊢
          refine U.glue fun b => ?_
          have l := h b [] (by rw [List.append_nil, List.length_append]; omega)
          rwa [List.append_nil, adj_append hu] at l
        | cons b u =>
          have l := h b u (by rwa [List.append_assoc])
          rwa [List.append_assoc] at l }
  map_inf' _ _ := CoinOpen.ext <| funext fun _ => propext
    ⟨fun h => ⟨fun u hu => (h u hu).1, fun u hu => (h u hu).2⟩,
      fun h u hu => ⟨h.1 u hu, h.2 u hu⟩⟩
  map_top' := CoinOpen.ext <| funext fun _ => propext ⟨fun _ => trivial, fun _ _ _ => trivial⟩
  map_bot' := CoinOpen.ext <| funext fun v => propext
    ⟨fun h => h (List.replicate (k + 2) true)
      (by rw [List.length_append, List.length_replicate]; omega), False.elim⟩
  map_σSup' f := by
    apply CoinOpen.ext
    funext v
    refine propext ⟨fun h => ?_, fun h => ?_⟩
    · refine cover_of_later (k + 2) fun u hu => ?_
      have long : k + 2 ≤ (v ++ u).length := by rw [List.length_append]; omega
      have c : Cover (fun w => ∃ i, (f i).mem w) (adj k (v ++ u)) := h u long
      obtain ⟨m, hm⟩ := c.depth fun _ u h => h.imp fun i => (f i).append u
      refine cover_of_depth (n := m) fun t ht => ?_
      obtain ⟨i, hi⟩ := hm t ht
      refine ⟨i, fun s _ => ?_⟩
      rw [← adj_append long] at hi
      rw [adj_append (by rw [List.length_append]; omega)]
      exact (f i).append s hi
    · intro u hu
      change Cover (fun w => ∃ i, ∀ u, k + 2 ≤ (w ++ u).length → (f i).mem (adj k (w ++ u))) v at h
      obtain ⟨m, hm⟩ := h.depth fun w t ⟨i, h⟩ => ⟨i, fun u hu => by
        rw [List.append_assoc] at hu ⊢
        exact h _ hu⟩
      refine cover_of_depth (n := m) fun t ht => ?_
      rw [← adj_append hu]
      obtain ⟨i, hi⟩ := hm ((u ++ t).take m)
        (List.length_take_of_le (by rw [List.length_append]; omega))
      refine ⟨i, ?_⟩
      have l := hi ((u ++ t).drop m) (by
        rw [List.append_assoc, List.take_append_drop, ← List.append_assoc, List.length_append]
        omega)
      rwa [List.append_assoc, List.take_append_drop, ← List.append_assoc] at l

theorem mem_swaps {k : ℕ} {U : CoinOpen} {v : List Bool} (h : k + 2 ≤ v.length) :
    (swaps k U).mem v ↔ U.mem (adj k v) := by
  refine ⟨fun l => ?_, fun l u _ => ?_⟩
  · have := l [] (by rwa [List.append_nil])
    rwa [List.append_nil] at this
  · rw [adj_append h]
    exact U.append u l

/-- Exchange neighbours at the listed places, one after the other. -/
def act : List ℕ → List Bool → List Bool
  | [], v => v
  | k :: l, v => act l (adj k v)

/-- The same as a map of the space of coin sequences. -/
def perms : List ℕ → CoinOpen →σ CoinOpen
  | [] => SigmaFrameHom.id
  | k :: l => (swaps k).comp (perms l)

theorem mem_perms {l : List ℕ} {U : CoinOpen} : ∀ {v : List Bool}, (∀ k ∈ l, k + 2 ≤ v.length) →
    ((perms l U).mem v ↔ U.mem (act l v)) := by
  induction l with
  | nil => exact fun _ => Iff.rfl
  | cons k l ih =>
    intro v h
    refine (mem_swaps (h k (.head _))).trans (ih fun j hj => ?_)
    rw [length_adj]
    exact h j (.tail _ hj)

theorem act_append {l : List ℕ} : ∀ {x : List Bool}, (∀ k ∈ l, k + 2 ≤ x.length) → ∀ r,
    act l (x ++ r) = act l x ++ r := by
  induction l with
  | nil => exact fun _ _ => rfl
  | cons k l ih =>
    intro x h r
    rw [act, act, adj_append (h k (.head _))]
    refine ih (fun j hj => ?_) r
    rw [length_adj]
    exact h j (.tail _ hj)

theorem perms_append (l l' : List ℕ) (U : CoinOpen) :
    perms (l ++ l') U = perms l (perms l' U) := by
  induction l with
  | nil => rfl
  | cons k l ih => exact congrArg (swaps k) ih

theorem perms_acting : IsActing perms :=
  ⟨⟨[], fun _ => rfl⟩, fun l l' => ⟨l ++ l', perms_append l l'⟩⟩

/-- Exchanging neighbours generates all finite rearrangements. -/
theorem stable_perms {Z : SigmaSublocale CoinOpen} (st : Stable swaps Z) : Stable perms Z := by
  intro l
  induction l with
  | nil => exact (pullback_id Z).ge
  | cons k l ih =>
    refine (st k).trans ((pullback_mono (swaps k) ih).trans ?_)
    exact (pullback_comp (swaps k) (perms l) Z).ge

/-! ### Words with equally many heads -/

/-- The number of heads. -/
def ones : List Bool → ℕ
  | [] => 0
  | true :: w => ones w + 1
  | false :: w => ones w

theorem ones_append (u v : List Bool) : ones (u ++ v) = ones u + ones v := by
  induction u with
  | nil => exact (Nat.zero_add _).symm
  | cons b u ih =>
    cases b with
    | false => exact ih
    | true => change ones (u ++ v) + 1 = ones u + 1 + ones v; omega

/-- One word is turned into the other by exchanging neighbours. -/
def Rearr (x t : List Bool) : Prop := ∃ l : List ℕ, (∀ k ∈ l, k + 2 ≤ x.length) ∧ act l x = t

namespace Rearr

theorem length_act (l : List ℕ) : ∀ x, (act l x).length = x.length := by
  induction l with
  | nil => exact fun _ => rfl
  | cons k l ih => exact fun x => (ih _).trans (length_adj k x)

theorem act_concat (l l' : List ℕ) : ∀ x, act (l ++ l') x = act l' (act l x) := by
  induction l with
  | nil => exact fun _ => rfl
  | cons k l ih => exact fun x => ih _

theorem refl (x : List Bool) : Rearr x x := ⟨[], fun _ h => absurd h List.not_mem_nil, rfl⟩

theorem trans {x y z : List Bool} (h : Rearr x y) (k : Rearr y z) : Rearr x z := by
  obtain ⟨l, hl, rfl⟩ := h
  obtain ⟨l', hl', rfl⟩ := k
  refine ⟨l ++ l', fun k hk => (List.mem_append.mp hk).elim (hl k) fun h => ?_, act_concat _ _ _⟩
  have := hl' k h
  rwa [length_act] at this

theorem cons (b : Bool) {x y : List Bool} (h : Rearr x y) : Rearr (b :: x) (b :: y) := by
  obtain ⟨l, hl, rfl⟩ := h
  refine ⟨l.map Nat.succ, fun k hk => ?_, ?_⟩
  · obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hk
    exact Nat.succ_le_succ (hl j hj)
  · clear hl
    induction l generalizing x with
    | nil => rfl
    | cons k l ih => exact ih

theorem swap (a b : Bool) (x : List Bool) : Rearr (a :: b :: x) (b :: a :: x) :=
  ⟨[0], fun k hk => by rw [List.mem_singleton.mp hk]; exact Nat.le_add_left 2 _, rfl⟩

/-- A letter that occurs can be brought to the front. -/
theorem exists_cons (b : Bool) : ∀ x : List Bool, (∃ u r, x = u ++ b :: r) →
    ∃ y, Rearr x (b :: y) ∧ Rearr (b :: y) x := by
  rintro _ ⟨u, r, rfl⟩
  induction u with
  | nil => exact ⟨r, refl _, refl _⟩
  | cons a u ih =>
    obtain ⟨y, h, k⟩ := ih
    exact ⟨a :: y, (h.cons a).trans (swap _ _ _), (swap _ _ _).trans (k.cons a)⟩

theorem ones_adj (k : ℕ) : ∀ x, ones (adj k x) = ones x := by
  induction k with
  | zero =>
    intro x
    match x with
    | [] => rfl
    | [_] => rfl
    | a :: b :: x => cases a <;> cases b <;> rfl
  | succ k ih =>
    intro x
    match x with
    | [] => rfl
    | true :: x => exact congrArg Nat.succ (ih x)
    | false :: x => exact ih x

theorem ones_act (l : List ℕ) : ∀ x, ones (act l x) = ones x := by
  induction l with
  | nil => exact fun _ => rfl
  | cons k l ih => exact fun x => (ih _).trans (ones_adj k x)

theorem ones_eq {x t : List Bool} (h : Rearr x t) : ones t = ones x := by
  obtain ⟨l, _, rfl⟩ := h
  exact ones_act l x

theorem length_eq {x t : List Bool} (h : Rearr x t) : t.length = x.length := by
  obtain ⟨l, _, rfl⟩ := h
  exact length_act l x

theorem ones_le : ∀ x : List Bool, ones x ≤ x.length
  | [] => Nat.le_refl _
  | true :: x => Nat.succ_le_succ (ones_le x)
  | false :: x => Nat.le_succ_of_le (ones_le x)

theorem has_true : ∀ x : List Bool, 0 < ones x → ∃ u r, x = u ++ true :: r
  | true :: x, _ => ⟨[], x, rfl⟩
  | false :: x, h => by
    obtain ⟨u, r, rfl⟩ := has_true x h
    exact ⟨false :: u, r, rfl⟩

theorem has_false : ∀ x : List Bool, ones x < x.length → ∃ u r, x = u ++ false :: r
  | false :: x, _ => ⟨[], x, rfl⟩
  | true :: x, h => by
    obtain ⟨u, r, rfl⟩ := has_false x (Nat.lt_of_succ_lt_succ h)
    exact ⟨true :: u, r, rfl⟩

/-- **Words of the same length with equally many heads are rearrangements of each other.** -/
theorem of_ones : ∀ (t x : List Bool), t.length = x.length → ones t = ones x → Rearr x t
  | [], x, h, _ => by rw [List.eq_nil_of_length_eq_zero h.symm]; exact refl _
  | b :: t, x, h, e => by
    have occurs : ∃ u r, x = u ++ b :: r := by
      cases b with
      | true => exact has_true x (by rw [← e]; exact Nat.succ_pos _)
      | false =>
        exact has_false x (by rw [← e, ← h]; exact Nat.lt_succ_of_le (ones_le t))
    obtain ⟨y, k, _⟩ := exists_cons b x occurs
    have l1 := k.length_eq
    have l2 := k.ones_eq
    refine k.trans ((of_ones t y ?_ ?_).cons b)
    · exact Nat.succ.inj (h.trans l1.symm)
    · cases b with
      | true => exact Nat.succ.inj (e.trans l2.symm)
      | false => exact e.trans l2.symm

end Rearr

/-! ### All rearrangements of the first coins -/

/-- The sequences for which all rearrangements of the first `M` coins are in `A`. -/
def allPerms (M : ℕ) (A : CoinOpen) : CoinOpen where
  mem v := ∀ u, M ≤ (v ++ u).length → ∀ t : List Bool, t.length = M →
    ones t = ones ((v ++ u).take M) → A.mem (t ++ (v ++ u).drop M)
  append w h u := by
    rw [List.append_assoc]
    exact h _
  glue {v} h u hu t ht e := by
    cases u with
    | nil =>
      rw [List.append_nil] at hu e ⊢
      refine A.glue fun b => ?_
      have l := h b [] (by rw [List.append_nil, List.length_append]; omega) t ht (by
        rwa [List.append_nil, List.take_append_of_le_length hu])
      rwa [List.append_nil, List.drop_append_of_le_length hu, ← List.append_assoc] at l
    | cons b u =>
      have l := h b u (by rwa [List.append_assoc]) t ht (by rwa [List.append_assoc])
      rwa [List.append_assoc] at l

theorem exists_list {α β : Type*} {P : α → β → Prop} (l : List α) (h : ∀ a ∈ l, ∃ b, P a b) :
    ∃ L : List β, ∀ a ∈ l, ∃ b ∈ L, P a b := by
  induction l with
  | nil => exact ⟨[], fun _ h => absurd h List.not_mem_nil⟩
  | cons a l ih =>
    obtain ⟨L, hL⟩ := ih fun a ha => h a (.tail _ ha)
    obtain ⟨b, hb⟩ := h a (.head _)
    refine ⟨b :: L, fun c hc => ?_⟩
    rcases List.mem_cons.mp hc with rfl | hc
    · exact ⟨b, .head _, hb⟩
    · obtain ⟨d, hd, k⟩ := hL c hc
      exact ⟨d, .tail _ hd, k⟩

/-- Finitely many lists of exchanges give all rearrangements of words of length `M`. -/
theorem exists_rearrangements (M : ℕ) : ∃ L : List (List ℕ), ∀ t x : List Bool, t.length = M →
    x.length = M → ones t = ones x → ∃ l ∈ L, (∀ k ∈ l, k + 2 ≤ M) ∧ act l x = t := by
  have inner (t : List Bool) (ht : t.length = M) : ∃ L : List (List ℕ), ∀ x ∈ words M,
      ∃ l ∈ L, ones t = ones x → (∀ k ∈ l, k + 2 ≤ M) ∧ act l x = t := by
    refine exists_list (words M) fun x hx => ?_
    have hx := length_of_mem_words hx
    rcases Decidable.em (ones t = ones x) with e | no
    · obtain ⟨l, hl, k⟩ := Rearr.of_ones t x (ht.trans hx.symm) e
      rw [hx] at hl
      exact ⟨l, fun _ => ⟨hl, k⟩⟩
    · exact ⟨[], fun e => absurd e no⟩
  obtain ⟨LL, h⟩ := exists_list (words M) fun t ht => inner t (length_of_mem_words ht)
  refine ⟨LL.flatten, fun t x ht hx e => ?_⟩
  obtain ⟨L, hL, k⟩ := h t (mem_words ht)
  obtain ⟨l, hl, k⟩ := k x (mem_words hx)
  exact ⟨l, List.mem_flatten.mpr ⟨L, hL, hl⟩, k e⟩

theorem mem_stays {A : CoinOpen} {L : List (List ℕ)} {v : List Bool}
    (h : (stays perms A L).mem v) : ∀ l ∈ L, (perms l A).mem v := by
  induction L with
  | nil => exact fun _ h => absurd h List.not_mem_nil
  | cons l L ih =>
    intro k hk
    rcases List.mem_cons.mp hk with rfl | hk
    exacts [h.1, ih h.2 k hk]

theorem rel_allPerms {Z : SigmaSublocale CoinOpen} (st : Stable perms Z) {A : CoinOpen}
    (h : Z.rel ⊤ A) (M : ℕ) : Z.rel ⊤ (allPerms M A) := by
  obtain ⟨L, hL⟩ := exists_rearrangements M
  rw [← le_openSub_iff] at h ⊢
  refine (?_ : Z ≤ openSub (stays perms A L)).trans (openSub_mono ?_)
  · clear hL
    induction L with
    | nil => rw [stays, openSub_top]; exact le_top
    | cons s l ih =>
      rw [stays, openSub_inf]
      exact le_inf (st.le_openSub h s) ih
  · intro v hv u hu t ht e
    have hx : ((v ++ u).take M).length = M := List.length_take_of_le hu
    obtain ⟨l, hl, hk, rfl⟩ := hL t _ ht hx e
    have k := mem_stays ((stays perms A L).append u hv) l hl
    rw [mem_perms fun k h => Nat.le_trans (hk k h) hu] at k
    rw [← act_append (fun k h => by rw [hx]; exact hk k h), List.take_append_drop]
    exact k

/-! ### The measure of the improved neighbourhood -/

/-- How many coins are rearranged for a word of length `n`, for the precision `r`. -/
def size (r n : ℕ) : ℕ := 2 ^ (n + 1 + r) * 2 ^ (n + 1 + r) * n

theorem size_mono (r : ℕ) {n m : ℕ} (h : n ≤ m) : size r n ≤ size r m := by
  have k : 2 ^ (n + 1 + r) ≤ 2 ^ (m + 1 + r) := Nat.pow_le_pow_right (by decide) (by omega)
  exact Nat.mul_le_mul (Nat.mul_le_mul k k) h

theorem le_size (r n : ℕ) : n ≤ size r n :=
  Nat.le_mul_of_pos_left n (Nat.mul_pos (Nat.pow_pos (by decide)) (Nat.pow_pos (by decide)))

/-- The improved neighbourhood. -/
def improveSwap (r : ℕ) (U A : CoinOpen) : CoinOpen :=
  σSup fun n => piece (U.mem (word n)) (word n) (allPerms (size r (word n).length) A)

theorem rel_improveSwap {Z : SigmaSublocale CoinOpen} (st : Stable perms Z) (r : ℕ)
    {U A : CoinOpen} (hU : Z.rel ⊤ U) (hA : Z.rel ⊤ A) : Z.rel ⊤ (improveSwap r U A) :=
  rel_pieces hU fun _ => rel_allPerms st hA _

-- The linter suggests `classical` here, which would use choice.
set_option linter.unusedDecidableInType false in
/-- Finitely many statements can be decided, up to a double negation. -/
theorem not_not_decides {α : Type*} [DecidableEq α] (P : α → Prop) (l : List α) :
    ¬ ¬ ∃ χ : α → Bool, ∀ a ∈ l, χ a = true ↔ P a := by
  induction l with
  | nil => exact fun no => no ⟨fun _ => true, fun _ h => absurd h List.not_mem_nil⟩
  | cons b l ih =>
    refine fun no => ih fun ⟨χ, h⟩ => ?_
    have key (c : Bool) (hc : c = true ↔ P b) : False := by
      refine no ⟨fun a => if a = b then c else χ a, fun a ha => ?_⟩
      rcases Decidable.em (a = b) with rfl | ne
      · change (if a = a then c else χ a) = true ↔ P a
        rwa [ite_eq_left rfl]
      · change (if a = b then c else χ a) = true ↔ P a
        rw [ite_eq_right ne]
        exact h a ((List.mem_cons.mp ha).resolve_left ne)
    exact key false ⟨fun h => absurd h Bool.false_ne_true, fun hb => (key true ⟨fun _ => hb,
      fun _ => rfl⟩).elim⟩

/-- `1` for true and `0` for false. -/
def ind (b : Bool) : ℤ := cond b 1 0

theorem ind_cases (b : Bool) : ind b = 0 ∨ ind b = 1 := by
  cases b
  exacts [.inl rfl, .inr rfl]

theorem ind_nonneg (b : Bool) : 0 ≤ ind b := by cases b <;> decide

theorem ind_mono {b c : Bool} (h : b = true → c = true) : ind b ≤ ind c := by
  cases b with
  | false => cases c <;> decide
  | true => rw [h rfl]

section Finite
variable (u a : List Bool → Bool) (r : ℕ)

/-- The test that all rearrangements of the first coins are in `a`. -/
def rearranged (n : ℕ) (v : List Bool) : Bool :=
  decide (∀ t ∈ words (size r n), ones t = ones (v.take (size r n)) →
    a (t ++ v.drop (size r n)) = true)

/-- The words of length `n` in `u` whose initial word is not in `u`. -/
def fresh : ℕ → List Bool → ℤ
  | 0, w => ind (u w)
  | n + 1, w => ind (u w) - ind (u (w.take n))

/-- An upper bound for the indicator of the improved neighbourhood. -/
def bound : ℕ → List Bool → ℤ
  | 0, v => ind (rearranged a r 0 v) * fresh u 0 (v.take 0)
  | n + 1, v => bound n v + ind (rearranged a r (n + 1) v) * fresh u (n + 1) (v.take (n + 1))

variable {u a r}

theorem rearranged_iff {n : ℕ} {v : List Bool} : rearranged a r n v = true ↔
    ∀ t : List Bool, t.length = size r n → ones t = ones (v.take (size r n)) →
      a (t ++ v.drop (size r n)) = true :=
  decide_eq_true_iff.trans ⟨fun h t ht => h t (mem_words ht),
    fun h t ht => h t (length_of_mem_words ht)⟩

theorem take_add (k : ℕ) : ∀ (n : ℕ) (v : List Bool),
    v.take (n + k) = v.take n ++ (v.drop n).take k
  | 0, _ => by rw [Nat.zero_add]; rfl
  | _ + 1, [] => by rw [List.take_nil, List.take_nil, List.drop_nil, List.take_nil]; rfl
  | n + 1, b :: v => by
    rw [Nat.add_right_comm]
    exact congrArg (b :: ·) (take_add k n v)

theorem rearranged_mono {n m : ℕ} (h : n ≤ m) {v : List Bool} (hv : size r m ≤ v.length)
    (k : rearranged a r m v = true) : rearranged a r n v = true := by
  rw [rearranged_iff] at k ⊢
  intro t ht e
  have le := size_mono r h
  let y := (v.drop (size r n)).take (size r m - size r n)
  have hy : v.take (size r m) = v.take (size r n) ++ y := by
    rw [← take_add, Nat.add_sub_cancel' le]
  have hz : v.drop (size r n) = y ++ v.drop (size r m) := by
    conv_lhs => rw [← List.take_append_drop (size r m - size r n) (v.drop (size r n))]
    rw [List.drop_drop, Nat.add_sub_cancel' le]
  rw [hz, ← List.append_assoc]
  refine k _ ?_ ?_
  · rw [List.length_append, ht, List.length_take_of_le (by rw [List.length_drop]; omega)]
    omega
  · rw [hy, ones_append, ones_append, e]

theorem rearranged_le {n : ℕ} {v : List Bool} (hv : size r n ≤ v.length)
    (k : rearranged a r n v = true) : a v = true := by
  have h := rearranged_iff.mp k _ (List.length_take_of_le hv) rfl
  rwa [List.take_append_drop] at h

theorem block_take {n p M : ℕ} (h : p + n ≤ M) {v : List Bool} (hv : M ≤ v.length) :
    (block n p v).drop M = v.drop M ∧ ones ((block n p v).take M) = ones (v.take M) := by
  let x := v.take p
  let w := (v.drop p).take n
  let y := ((v.drop p).drop n).take (M - (p + n))
  let z := v.drop M
  have hx : x.length = p := List.length_take_of_le (by omega)
  have hw : w.length = n := List.length_take_of_le (by rw [List.length_drop]; omega)
  have hy : y.length = M - (p + n) := List.length_take_of_le (by
    rw [List.length_drop, List.length_drop]; omega)
  have e : v = x ++ (w ++ (y ++ z)) := by
    have h0 : z = ((v.drop p).drop n).drop (M - (p + n)) := by
      rw [List.drop_drop, List.drop_drop, show p + (n + (M - (p + n))) = M by omega]
    have h1 : y ++ z = (v.drop p).drop n := by
      rw [h0]
      exact List.take_append_drop _ _
    rw [h1, List.take_append_drop, List.take_append_drop]
  have b : block n p v = w ++ (x ++ (y ++ z)) := by
    conv_lhs => rw [e, ← hx, ← hw]
    exact block_append x w (y ++ z)
  have b' : block n p v = (w ++ (x ++ y)) ++ z := by
    rw [b, List.append_assoc, List.append_assoc]
  have e' : v = (x ++ (w ++ y)) ++ z := by
    rw [List.append_assoc, List.append_assoc]; exact e
  have l : (w ++ (x ++ y)).length = M := by
    rw [List.length_append, List.length_append, hx, hw, hy]; omega
  have l' : (x ++ (w ++ y)).length = M := by
    rw [List.length_append, List.length_append, hx, hw, hy]; omega
  constructor
  · rw [b', List.drop_left' l]
  · rw [b', List.take_left' l, show v.take M = x ++ (w ++ y) by
      conv_lhs => rw [e']
      exact List.take_left' l']
    rw [ones_append, ones_append, ones_append, ones_append]
    omega

theorem rearranged_block {n p : ℕ} (h : p + n ≤ size r n) {v : List Bool}
    (hv : size r n ≤ v.length) : rearranged a r n (block n p v) = rearranged a r n v := by
  obtain ⟨h1, h2⟩ := block_take h hv
  rw [rearranged, rearranged, h1, h2]

theorem fresh_cases {i : ℕ} (mono : ∀ n w, n < i → w.length = n + 1 → u (w.take n) = true →
    u w = true) {n : ℕ} (hn : n ≤ i) {w : List Bool} (hw : w.length = n) :
    0 ≤ fresh u n w ∧ fresh u n w ≤ 1 := by
  cases n with
  | zero => rcases ind_cases (u w) with h | h <;> rw [fresh, h] <;> decide
  | succ n =>
    have h1 := ind_mono (mono n w hn hw)
    rw [fresh]
    rcases ind_cases (u w) with h | h <;> rcases ind_cases (u (w.take n)) with k | k <;>
      rw [h, k] at h1 ⊢ <;> (clear mono; constructor) <;> omega

variable {i T : ℕ} (mono : ∀ n w, n < i → w.length = n + 1 → u (w.take n) = true → u w = true)
  (hT : size r i ≤ T)
include mono hT

theorem bound_step {n : ℕ} (hn : n ≤ i) {v : List Bool} (hv : v.length = T) :
    0 ≤ ind (rearranged a r n v) * fresh u n (v.take n) := by
  have l : (v.take n).length = n := List.length_take_of_le (by
    have := le_size r i; omega)
  exact Int.mul_nonneg (ind_nonneg _) (fresh_cases mono hn l).1

theorem bound_nonneg {n : ℕ} (hn : n ≤ i) {v : List Bool} (hv : v.length = T) :
    0 ≤ bound u a r n v := by
  induction n with
  | zero => exact bound_step mono hT hn hv
  | succ n ih => exact Int.add_nonneg (ih (by omega)) (bound_step mono hT hn hv)

theorem le_bound {m : ℕ} (hm : m ≤ i) {v : List Bool} (hv : v.length = T) : ∀ n, n ≤ m →
    u (v.take n) = true → rearranged a r n v = true → 1 ≤ bound u a r m v := by
  induction m with
  | zero =>
    intro n hn hu hs
    obtain rfl := Nat.le_zero.mp hn
    rw [bound, fresh, hu, hs]
    decide
  | succ m ih =>
    intro n hn hu hs
    have b0 := bound_nonneg (a := a) mono hT (by omega : m ≤ i) hv
    have s0 := bound_step (a := a) mono hT hm hv
    rw [bound]
    rcases Nat.lt_or_ge n (m + 1) with lt | ge
    · have := ih (by omega) n (by omega) hu hs
      omega
    · obtain rfl := Nat.le_antisymm hn ge
      cases k : u (v.take m) with
      | true =>
        have := ih (by omega) m (Nat.le_refl _) k (rearranged_mono (Nat.le_succ m)
          (by rw [hv]; exact Nat.le_trans (size_mono r hm) hT) hs)
        omega
      | false =>
        have e : fresh u (m + 1) (v.take (m + 1)) = 1 := by
          rw [fresh, hu, List.take_take, Nat.min_eq_left (Nat.le_succ m), k]
          rfl
        rw [hs, e]
        change 1 ≤ _ + 1 * 1
        omega

/-- The measure of the improved neighbourhood exceeds the product by at most `1 / 2 ^ r`. -/
theorem total_bound {n : ℕ} (hn : n ≤ i) :
    2 ^ r * 2 ^ (n + 1) * (total T (bound u a r n) * 2 ^ T -
      total T (fun v => ind (u (v.take n))) * total T fun v => ind (a v)) ≤
        (2 ^ (n + 1) - 1) * (2 ^ T * 2 ^ T) := by
  let α := total T fun v => ind (a v)
  let N : ℤ := 2 ^ T
  have piece {n : ℕ} (hn : n ≤ i) : 2 ^ (n + 1 + r) *
      (total T (fun v => ind (rearranged a r n v) * fresh u n (v.take n)) * N -
        total T (fun v => fresh u n (v.take n)) * α) ≤ N * N := by
    have le := size_mono r hn
    have m := mixing (n := n) (t := 2 ^ (n + 1 + r)) (Nat.pow_pos (by decide))
      (s := fun v => ind (rearranged a r n v)) (x := fresh u n) (Nat.le_trans le hT)
      (fun p hp v hv => congrArg ind (rearranged_block hp (by rw [hv]; exact Nat.le_trans le hT)))
      (fun v _ => ind_cases _) fun w hw => fresh_cases mono hn hw
    rw [Int.natCast_pow] at m
    refine Int.le_trans (Int.mul_le_mul_of_nonneg_left ?_ (Int.le_of_lt (two_pow_pos _))) m
    refine Int.sub_le_sub_left (Int.mul_le_mul_of_nonneg_left ?_ ?_) _
    · exact total_mono fun v hv => ind_mono (rearranged_le (by
        rw [hv]; exact Nat.le_trans le hT))
    · exact total_nonneg fun v hv => (fresh_cases mono hn (List.length_take_of_le (by
        have := le_size r i; omega))).1
  induction n with
  | zero =>
    have h := piece hn
    refine Int.le_trans (Int.le_of_eq ?_) (Int.le_trans h (Int.le_of_eq ?_))
    · rw [Int.pow_add 2 (0 + 1) r, Int.mul_comm (2 ^ r)]
      rfl
    · change _ = (2 - 1) * (N * N)
      ring
  | succ n ih =>
    have h1 := ih (by omega)
    have h2 := piece hn
    have e : total T (fun v => fresh u (n + 1) (v.take (n + 1))) =
        total T (fun v => ind (u (v.take (n + 1)))) - total T fun v => ind (u (v.take n)) := by
      have k := total_add T (fun v => fresh u (n + 1) (v.take (n + 1)))
        fun v => ind (u (v.take n))
      rw [total_congr (g := fun v => ind (u (v.take (n + 1)))) fun v _ => by
        rw [fresh, List.take_take, Nat.min_eq_left (Nat.le_succ n)]; ring] at k
      omega
    have b : total T (bound u a r (n + 1)) = total T (bound u a r n) +
        total T fun v => ind (rearranged a r (n + 1) v) * fresh u (n + 1) (v.take (n + 1)) :=
      total_add _ _ _
    rw [e] at h2
    rw [b]
    have h1 := Int.mul_le_mul_of_nonneg_left h1 (by decide : (0 : ℤ) ≤ 2)
    refine Int.le_trans (Int.le_of_eq ?_) (Int.le_trans (Int.add_le_add h1 h2)
      (Int.le_of_eq ?_))
    · change _ = 2 * (2 ^ r * 2 ^ (n + 1) * (_ * 2 ^ T - _ * α)) + _
      ring
    · ring

end Finite

theorem AtMost.mono {A : List Bool → Prop} {m : ℕ} {p q : ℤ} (h : AtMost A m p) (le : p ≤ q) :
    AtMost A m q := fun n c l =>
  Int.le_trans (h n c l) (Int.mul_le_mul_of_nonneg_right le (Int.le_of_lt (two_pow_pos n)))

/-- The words of length at most `i`. -/
def shortWords : ℕ → List (List Bool)
  | 0 => words 0
  | i + 1 => words (i + 1) ++ shortWords i

theorem mem_shortWords {i : ℕ} {w : List Bool} (h : w.length ≤ i) : w ∈ shortWords i := by
  induction i with
  | zero => exact mem_words (Nat.le_zero.mp h)
  | succ i ih =>
    rcases Nat.lt_or_ge i w.length with lt | ge
    · exact List.mem_append.mpr (.inl (mem_words (Nat.le_antisymm h lt)))
    · exact List.mem_append.mpr (.inr (ih ge))

/-- The improved neighbourhood, seen from words of length at most `i`. -/
def ImprovedTo (r i : ℕ) (U A : CoinOpen) (v : List Bool) : Prop :=
  ∃ w, w.length ≤ i ∧ w <+: v ∧ U.mem w ∧ (allPerms (size r w.length) A).mem v

/-- The count behind `AtMost.improveSwap`. -/
theorem many_improvedTo {U A : CoinOpen} {m n : ℕ} {p q : ℤ} (hU : AtMost U.mem m p)
    (hA : AtMost A.mem n q) {r j : ℕ} (e : r + j = m + n) {i T : ℕ} (hT : size r i ≤ T) {c : ℤ}
    (h : Many (ImprovedTo r i U A) T c) : c * 2 ^ (m + n) ≤ (p * q + 2 ^ j) * 2 ^ T := by
  refine Decidable.byContradiction fun no => ?_
  refine not_not_decides U.mem (shortWords i) fun ⟨u, hu⟩ => ?_
  refine not_not_decides A.mem (words T) fun ⟨a, ha⟩ => no ?_
  clear no
  have hi : i ≤ T := Nat.le_trans (le_size r i) hT
  have mono (n : ℕ) (w : List Bool) (hn : n < i) (hw : w.length = n + 1)
      (k : u (w.take n) = true) : u w = true := by
    refine (hu w (mem_shortWords (by rw [hw]; exact hn))).mpr ?_
    have l := (hu _ (mem_shortWords (by rw [List.length_take]; omega))).mp k
    have l := U.append (w.drop n) l
    rwa [List.take_append_drop] at l
  have hc : c ≤ total T (bound u a r i) := by
    refine h.le_total (fun v hv => bound_nonneg mono hT (Nat.le_refl i) hv) ?_
    rintro v hv ⟨w, hw, ⟨t, rfl⟩, hUw, hAw⟩
    have le := Nat.le_trans (size_mono r hw) hT
    refine le_bound mono hT (Nat.le_refl i) hv w.length hw ?_ ?_
    · rw [List.take_left]
      exact (hu w (mem_shortWords hw)).mpr hUw
    · refine rearranged_iff.mpr fun s hs e => ?_
      have k := hAw [] (by rw [List.append_nil, hv]; exact le) s hs (by rwa [List.append_nil])
      rw [List.append_nil] at k
      refine (ha _ (mem_words ?_)).mpr k
      rw [List.length_append, hs, List.length_drop, hv]
      omega
  let N : ℤ := 2 ^ T
  let α := total T fun v => ind (a v)
  let β := total T fun v => ind (u (v.take i))
  have Npos : 0 < N := two_pow_pos T
  have nn (b : List Bool → Bool) : 0 ≤ total T fun v => ind (b v) :=
    total_nonneg fun v _ => ind_nonneg _
  have hα : α * 2 ^ n ≤ q * N := hA T α (many_total fun v hv => by
    cases k : a v with
    | false => exact .inl (Int.le_refl _)
    | true => exact .inr ⟨Int.le_refl _, (ha v (mem_words hv)).mp k⟩)
  have hβ : β * 2 ^ m ≤ p * N := hU T β (many_total fun v hv => by
    cases k : u (v.take i) with
    | false => exact .inl (Int.le_refl _)
    | true =>
      have l := (hu _ (mem_shortWords (by rw [List.length_take]; omega))).mp k
      have l := U.append (v.drop i) l
      rw [List.take_append_drop] at l
      exact .inr ⟨Int.le_refl _, l⟩)
  have excess : 2 ^ r * (total T (bound u a r i) * N - β * α) ≤ N * N := by
    have h := total_bound (a := a) mono hT (Nat.le_refl i)
    have P := two_pow_pos (i + 1)
    refine Int.le_of_mul_le_mul_left ?_ P
    refine Int.le_trans (Int.le_of_eq ?_) (Int.le_trans h ?_)
    · change _ = 2 ^ r * 2 ^ (i + 1) * (_ * N - β * α)
      ring
    · exact Int.mul_le_mul_of_nonneg_right (Int.sub_le_self _ (by decide))
        (Int.mul_nonneg (Int.le_of_lt Npos) (Int.le_of_lt Npos))
  have prod : β * α * 2 ^ (m + n) ≤ p * q * (N * N) := by
    have h1 := Int.mul_le_mul_of_nonneg_right hβ
      (Int.mul_nonneg (nn a) (Int.le_of_lt (two_pow_pos n)))
    have h2 := Int.mul_le_mul_of_nonneg_left hα
      (Int.mul_nonneg hU.nonneg (Int.le_of_lt Npos))
    calc β * α * 2 ^ (m + n) = β * 2 ^ m * (α * 2 ^ n) := by ring
      _ ≤ p * N * (α * 2 ^ n) := h1
      _ ≤ p * N * (q * N) := h2
      _ = p * q * (N * N) := by ring
  have h3 := Int.mul_le_mul_of_nonneg_left excess (Int.le_of_lt (two_pow_pos j))
  have h4 := Int.mul_le_mul_of_nonneg_right hc
    (Int.mul_nonneg (Int.le_of_lt (two_pow_pos (m + n))) (Int.le_of_lt Npos))
  refine Int.le_of_mul_le_mul_right ?_ Npos
  calc c * 2 ^ (m + n) * N = c * (2 ^ (m + n) * N) := by ring
    _ ≤ total T (bound u a r i) * (2 ^ (m + n) * N) := h4
    _ = 2 ^ j * (2 ^ r * (total T (bound u a r i) * N - β * α)) + β * α * 2 ^ (m + n) := by
        rw [← e]; ring
    _ ≤ 2 ^ j * (N * N) + p * q * (N * N) := Int.add_le_add h3 prod
    _ = (p * q + 2 ^ j) * N * N := by ring

/-- **The bounds multiply, up to an error chosen in advance.** The error is
`2 ^ j / 2 ^ (m + n) = 1 / 2 ^ r`. -/
theorem AtMost.improveSwap {U A : CoinOpen} {m n : ℕ} {p q : ℤ} (hU : AtMost U.mem m p)
    (hA : AtMost A.mem n q) {r j : ℕ} (e : r + j = m + n) :
    AtMost (improveSwap r U A).mem (m + n) (p * q + 2 ^ j) := by
  intro l c h
  let B (v : List Bool) : Prop := ∃ w, w <+: v ∧ U.mem w ∧ (allPerms (size r w.length) A).mem v
  have hB : Extends B := fun v t ⟨w, hw, hU, h⟩ =>
    ⟨w, hw.trans (List.prefix_append v t), hU, (allPerms _ A).append t h⟩
  have h' : Many (Cover B) l c := by
    refine h.mono fun v hv => ?_
    change Cover _ v at hv
    exact hv.le (U := generate _ hB) fun w ⟨i, h1, h2, h3⟩ => .base ⟨word i, h2, h1, h3⟩
  obtain ⟨d, hd⟩ := h'.of_cover hB
  have hE : Extends (ImprovedTo r (l + d) U A) := fun v t ⟨w, len, hw, hU, h⟩ =>
    ⟨w, len, hw.trans (List.prefix_append v t), hU, (allPerms _ A).append t h⟩
  have k := (hd.mono_length (B := ImprovedTo r (l + d) U A) fun v hv ⟨w, hw, hU, h⟩ =>
    ⟨w, by rw [← hv]; exact hw.length_le, hw, hU, h⟩).refine hE (size r (l + d))
  have k := many_improvedTo hU hA e (Nat.le_add_left _ _) k
  refine le_of_mul_two_pow_le (m := d + size r (l + d)) ?_
  refine Int.le_trans (Int.le_of_eq ?_) (Int.le_trans k (Int.le_of_eq ?_)) <;> ring

/-! ### The zero-one law -/

/-- Repeated improvement, starting from the whole space. -/
def iterateSwap (r : ℕ) (U : CoinOpen) : ℕ → CoinOpen
  | 0 => ⊤
  | k + 1 => improveSwap r U (iterateSwap r U k)

theorem rel_iterateSwap {Z : SigmaSublocale CoinOpen} (st : Stable perms Z) (r : ℕ)
    {U : CoinOpen} (hU : Z.rel ⊤ U) (k : ℕ) : Z.rel ⊤ (iterateSwap r U k) := by
  induction k with
  | zero => exact Z.refl _
  | succ k ih => exact rel_improveSwap st r hU ih

theorem atMost_iterateSwap {U : CoinOpen} {m : ℕ} {q : ℤ} (hq : q ≤ 2 ^ m)
    (hU : AtMost U.mem m q) (r k : ℕ) :
    AtMost (iterateSwap r U k).mem (m * k + r) (q ^ k * 2 ^ r + k * 2 ^ (m * k)) := by
  induction k with
  | zero =>
    rw [Nat.mul_zero, Nat.zero_add]
    refine AtMost.mono (not_fair_lt.mp (fair_top_le r)) (Int.le_of_eq ?_)
    rw [Int.natCast_zero]
    ring
  | succ k ih =>
    have h := (hU.improveSwap ih (r := r) (j := m * (k + 1)) (by ring)).mono
      (q := q ^ (k + 1) * 2 ^ r + (k + 1 : ℕ) * 2 ^ (m * (k + 1))) (by
        have le := Int.mul_le_mul_of_nonneg_right hq
          (Int.mul_nonneg (Int.natCast_nonneg k) (Int.le_of_lt (two_pow_pos (m * k))))
        refine Int.le_trans (Int.le_of_eq ?_) (Int.le_trans (Int.add_le_add_left le
          (q ^ (k + 1) * 2 ^ r + 2 ^ (m * (k + 1)))) (Int.le_of_eq ?_))
        · ring
        · rw [Int.natCast_add]
          push_cast
          ring)
    rwa [show m + (m * k + r) = m * (k + 1) + r by ring] at h

namespace LowerValuation

theorem exists_small_iterateSwap {U : CoinOpen} (less : LessThanFull fair U) (n : ℕ) :
    ∃ r k, Small fair n (iterateSwap r U k) := by
  obtain ⟨m, q, hq, hU⟩ := lessThanFull_fair.mp less
  obtain ⟨k, hk⟩ := pow_small hU.nonneg hq (n + 1)
  refine ⟨n + 1 + k, k, not_fair_lt.mpr fun l c h => ?_⟩
  have b := atMost_iterateSwap (Int.le_of_lt hq) hU (n + 1 + k) k l c h
  have hk' : (k : ℤ) ≤ 2 ^ k := by
    have := Int.ofNat_le.mpr (Nat.le_of_lt (Nat.lt_two_pow_self (n := k)))
    rwa [Int.natCast_pow] at this
  have P : (0 : ℤ) ≤ 2 ^ l := Int.le_of_lt (two_pow_pos l)
  have s : (q ^ k * 2 ^ (n + 1 + k) + k * 2 ^ (m * k)) ≤ 2 ^ (m * k) * 2 ^ k * 2 := by
    have h1 := mul_two_pow_le hk k
    have h2 := Int.mul_le_mul_of_nonneg_left hk' (Int.le_of_lt (two_pow_pos (m * k)))
    rw [show q ^ k * 2 ^ (n + 1 + k) = q ^ k * 2 ^ (n + 1) * 2 ^ k by ring,
      Int.mul_comm (k : ℤ)]
    omega
  refine le_of_mul_two_pow_le (m := m * k + (1 + k)) ?_
  calc c * 2 ^ n * 2 ^ (m * k + (1 + k)) = c * 2 ^ (m * k + (n + 1 + k)) := by ring
    _ ≤ _ := b
    _ ≤ 2 ^ (m * k) * 2 ^ k * 2 * 2 ^ l := Int.mul_le_mul_of_nonneg_right s P
    _ = 1 * 2 ^ l * 2 ^ (m * k + (1 + k)) := by ring

/-- **The zero-one law of Hewitt and Savage, without choice.** A sublocale of the space of coin
sequences that is stable under exchanging neighbouring coins and has less than full measure is
null. -/
theorem exchangeable_zero_one {Z : SigmaSublocale CoinOpen} (st : Stable swaps Z)
    (less : Deficient fair Z) : Null fair Z := by
  obtain ⟨U, le, less⟩ := less
  intro n
  obtain ⟨r, k, hk⟩ := exists_small_iterateSwap less n
  exact ⟨iterateSwap r U k, le_openSub_iff.mpr
    (rel_iterateSwap (stable_perms st) r (le_openSub_iff.mp le) k), hk⟩

theorem stable_swaps {Z : SigmaSublocale CoinOpen} (st : Stable perms Z) : Stable swaps Z :=
  fun k => st [k]

/-- Every open of less than full measure can be left by rearranging coins, with a strategy. -/
theorem exits_perms {U : CoinOpen} (less : LessThanFull fair U) : Exits fair perms U :=
  (zero_one_iff perms_acting).mpr (fun _ st h => exchangeable_zero_one (stable_swaps st) h) U less

end LowerValuation
end Constructive
