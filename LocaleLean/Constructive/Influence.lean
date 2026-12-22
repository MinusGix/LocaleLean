/-
Copyright (c) 2026 LocaleLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LocaleLean contributors
-/
import LocaleLean.Constructive.UnlistedCoins
import LocaleLean.Constructive.Located

/-! # Few coins have a large influence

There is a fair coin for each element of a set `E`, and `S` is a set of subsets of `E` that contains
every larger set with each of its members. The coin `e` *matters at level* `k` for `S` if turning it
to heads raises the measure of `S` by more than `2 ^ (-k)`, on the grid of multiples of `2 ^ (-k)`
(`Matters`). Two facts are proved with excluded middle, but without choice.

* At most `4 ^ k` coins matter at level `k` (`matters_le`). The sum of `K` coins with values `1` and
  `-1` has variance `K`, so `S` cannot be correlated with too many of them.
* If a finite set is in `S`, and the measure of `S` is less than one, then an element of this finite
  set matters at some level (`exists_matters`).

So a set of measure less than one determines finite sets of coins, although no coin can be named.
-/

namespace Constructive
variable {E : Type}

/-! ### Single letters of a word -/

/-- Change the letter at place `i` to `true`. -/
def raise : ℕ → List Bool → List Bool
  | _, [] => []
  | 0, _ :: v => true :: v
  | i + 1, b :: v => b :: raise i v

/-- The letter at place `i`, as `1` or `-1`. -/
def bit : ℕ → List Bool → ℤ
  | _, [] => 0
  | 0, b :: _ => cond b 1 (-1)
  | i + 1, _ :: v => bit i v

/-- The sum of the first `K` letters. -/
def bits : ℕ → List Bool → ℤ
  | 0, _ => 0
  | K + 1, v => bits K v + bit K v

theorem total_raise {i n : ℕ} (h : i < n) (f : List Bool → ℤ) :
    total n (fun v => f (raise i v)) = total n f + total n fun v => f v * bit i v := by
  induction i generalizing n f with
  | zero =>
    obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt h)
    change total n (fun v => f (true :: v)) + total n (fun v => f (true :: v)) =
      total n (fun v => f (false :: v)) + total n (fun v => f (true :: v)) +
        (total n (fun v => f (false :: v) * -1) + total n (fun v => f (true :: v) * 1))
    have e1 : total n (fun v => f (false :: v) * -1) = -1 * total n fun v => f (false :: v) := by
      rw [← total_mul]; exact total_congr fun v _ => Int.mul_comm _ _
    have e2 : total n (fun v => f (true :: v) * 1) = total n fun v => f (true :: v) :=
      total_congr fun v _ => Int.mul_one _
    rw [e1, e2]
    omega
  | succ i ih =>
    obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt (Nat.zero_lt_of_lt h))
    have h := Nat.lt_of_succ_lt_succ h
    have e0 := ih h fun v => f (false :: v)
    have e1 := ih h fun v => f (true :: v)
    change total n (fun v => f (false :: raise i v)) + total n (fun v => f (true :: raise i v)) =
      total n (fun v => f (false :: v)) + total n (fun v => f (true :: v)) +
        (total n (fun v => f (false :: v) * bit i v) + total n (fun v => f (true :: v) * bit i v))
    rw [e0, e1]
    omega

theorem headSet_raise (A : List E) (e : E) (C : List E) (v : List Bool)
    (h : v.length = (A ++ e :: C).length) (x : E) :
    headSet (A ++ e :: C) (raise A.length v) x ↔ x = e ∨ headSet (A ++ e :: C) v x := by
  induction A generalizing v with
  | nil =>
    match v with
    | [] => exact absurd h (Nat.succ_ne_zero _).symm
    | true :: v => exact ⟨.inr, fun h => h.elim .inl id⟩
    | false :: v => exact Iff.rfl
  | cons a A ih =>
    match v with
    | [] => exact absurd h (Nat.succ_ne_zero _).symm
    | true :: v => exact (or_congr_right (ih v (Nat.succ.inj h))).trans or_left_comm
    | false :: v => exact ih v (Nat.succ.inj h)

theorem bits_cons (K : ℕ) (b : Bool) (v : List Bool) :
    bits (K + 1) (b :: v) = bit 0 (b :: v) + bits K v := by
  induction K with
  | zero => exact Int.add_comm _ _
  | succ K ih =>
    rw [bits, ih, bits, Int.add_assoc]
    rfl

theorem blocks_eq_bits (K : ℕ) (v : List Bool) (h : K ≤ v.length) :
    blocks 1 (bit 0) K v = bits K v := by
  induction K generalizing v with
  | zero => rfl
  | succ K ih =>
    match v with
    | [] => exact absurd h (Nat.not_succ_le_zero _)
    | b :: v => rw [bits_cons, ← ih v (Nat.le_of_succ_le_succ h)]; rfl

/-- The variance of a sum of coins. -/
theorem total_bits_sq (K m : ℕ) :
    total (K + m) (fun v => bits K v * bits K v) ≤ K * 2 ^ (K + m) := by
  have k := total_blocks_sq (n := 1) (y := bit 0) (B := 1) rfl (fun w hw => by
    match w with
    | [] => decide
    | true :: _ => exact Int.le_refl 1
    | false :: _ => exact Int.le_refl 1) K m
  rw [Nat.mul_one, Int.mul_one] at k
  refine Int.le_trans (Int.le_of_eq (total_congr fun v hv => ?_)) k
  rw [blocks_eq_bits K v (by omega)]

/-! ### Coins that matter -/

/-- Turning the coin `e` to heads raises the measure by more than `2 ^ (-k)`. -/
def Matters (S : (E → Prop) → Prop) (k : ℕ) (e : E) : Prop :=
  ∃ j, (chance (add e S)).lt k (j + 1) ∧ ¬ (chance S).lt k j

variable (em : ∀ p : Prop, p ∨ ¬ p) {S : (E → Prop) → Prop}
include em

theorem exists_indicator (n : ℕ) (A : List Bool → Prop) : ∃ f : List Bool → ℤ,
    ∀ v : List Bool, v.length = n → f v = 0 ∧ ¬ A v ∨ f v = 1 ∧ A v := by
  induction n generalizing A with
  | zero =>
    rcases em (A []) with h | h
    · exact ⟨fun _ => 1, fun v hv => .inr ⟨rfl, by rwa [List.eq_nil_of_length_eq_zero hv]⟩⟩
    · exact ⟨fun _ => 0, fun v hv => .inl ⟨rfl, by rwa [List.eq_nil_of_length_eq_zero hv]⟩⟩
  | succ n ih =>
    obtain ⟨f, hf⟩ := ih fun v => A (false :: v)
    obtain ⟨g, hg⟩ := ih fun v => A (true :: v)
    refine ⟨fun
      | [] => 0
      | false :: v => f v
      | true :: v => g v, fun v hv => ?_⟩
    match v with
    | [] => exact absurd hv (Nat.succ_ne_zero _).symm
    | false :: v => exact hf v (Nat.succ.inj hv)
    | true :: v => exact hg v (Nat.succ.inj hv)

/-- Coins that matter at one level show this on one common list. -/
theorem exists_common (up : Up S) {k : ℕ} {R : List E} (dR : R.Nodup) (Q : List E)
    (h : ∀ e, e ∈ Q → Matters S k e) : ∃ C, (R ++ C).Nodup ∧ ∀ e, e ∈ Q → ∃ j c,
      ¬ (chance S).lt k j ∧ (j + 1) * 2 ^ (R ++ C).length < c * 2 ^ k ∧
        Hits (R ++ C) (add e S) c := by
  induction Q with
  | nil => exact ⟨[], by rwa [List.append_nil], fun _ h => absurd h List.not_mem_nil⟩
  | cons a Q ih =>
    obtain ⟨C, d, good⟩ := ih fun e he => h e (List.mem_cons_of_mem a he)
    obtain ⟨j, ⟨L, c, dL, lt, hit⟩, no⟩ := h a List.mem_cons_self
    obtain ⟨C', d', sub⟩ := exists_extend em R (R ++ C ++ L) dR
    refine ⟨C', d', fun e he => ?_⟩
    rcases List.mem_cons.mp he with e1 | he
    · obtain ⟨c', lt', hit'⟩ := chance_lt_of_extend (up.add a) dL d'
        (fun x hx => sub x (List.mem_append.mpr (.inr hx))) lt hit
      rw [e1]
      exact ⟨j, c', no, lt', hit'⟩
    · obtain ⟨j, c, no, lt, hit⟩ := good e he
      obtain ⟨c', lt', hit'⟩ := chance_lt_of_extend (up.add e) d d'
        (fun x hx => sub x (List.mem_append.mpr (.inl hx))) lt hit
      exact ⟨j, c', no, lt', hit'⟩

omit em in
theorem exists_split (R : List E) {i : ℕ} (h : i < R.length) :
    ∃ A e C, R = A ++ e :: C ∧ A.length = i := by
  induction R generalizing i with
  | nil => exact absurd h (Nat.not_lt_zero i)
  | cons a R ih =>
    cases i with
    | zero => exact ⟨[], a, R, rfl, rfl⟩
    | succ i =>
      obtain ⟨A, e, C, h1, h2⟩ := ih (Nat.lt_of_succ_lt_succ h)
      exact ⟨a :: A, e, C, congrArg (a :: ·) h1, congrArg Nat.succ h2⟩

/-- **At most `4 ^ k` coins matter at level `k`.** -/
theorem matters_le (up : Up S) {k : ℕ} {R : List E} (dR : R.Nodup)
    (h : ∀ e, e ∈ R → Matters S k e) : (R.length : ℤ) ≤ 2 ^ k * 2 ^ k := by
  obtain ⟨C, d, good⟩ := exists_common em up dR R h
  let L := R ++ C
  let N := L.length
  obtain ⟨s, hs⟩ := exists_indicator em N fun v => S (headSet L v)
  have cor (i : ℕ) (hi : i < R.length) : 2 ^ N ≤ 2 ^ k * total N fun v => s v * bit i v := by
    obtain ⟨A, e, C', hR, hA⟩ := exists_split R hi
    obtain ⟨j, c, no, lt, hit⟩ := good e
      (by rw [hR]; exact List.mem_append.mpr (.inr List.mem_cons_self))
    have eL : L = A ++ e :: (C' ++ C) := by
      change R ++ C = _
      rw [hR, List.append_assoc, List.cons_append]
    have low : total N s * 2 ^ k ≤ j * 2 ^ N := Int.not_lt.mp fun l => no
      ⟨L, total N s, d, l, many_total fun v hv => (hs v hv).imp (fun h => Int.le_of_eq h.1)
        fun h => ⟨Int.le_of_eq h.1, h.2⟩⟩
    have high : c ≤ total N fun v => s (raise i v) := by
      have len (i : ℕ) (v : List Bool) : (raise i v).length = v.length := by
        induction v generalizing i with
        | nil => cases i <;> rfl
        | cons b v ih =>
          cases i with
          | zero => rfl
          | succ i => exact congrArg Nat.succ (ih i)
      refine Many.le_total hit (fun v hv => ?_) fun v hv hv' => ?_
      · rcases hs _ ((len i v).trans hv) with h | h <;> rw [h.1]; decide
      · rcases hs _ ((len i v).trans hv) with h | h
        · refine (h.2 (up _ _ (fun x hx => ?_) hv')).elim
          have k := headSet_raise A e (C' ++ C) v (by rw [← eL]; exact hv) x
          rw [← eL, hA] at k
          exact k.mpr hx
        · exact Int.le_of_eq h.1.symm
    rw [total_raise (Nat.lt_of_lt_of_le hi (by
      change _ ≤ (R ++ C).length
      rw [List.length_append]; exact Nat.le_add_right _ _))] at high
    have high := mul_two_pow_le high k
    change (j + 1) * 2 ^ N < _ at lt
    rw [Int.add_mul] at high lt
    rw [Int.mul_comm (2 ^ k)]
    omega
  have sum (K : ℕ) (hK : K ≤ R.length) :
      (K : ℤ) * 2 ^ N ≤ 2 ^ k * total N fun v => s v * bits K v := by
    induction K with
    | zero =>
      have e : (total N fun v => s v * bits 0 v) = 0 :=
        (total_congr fun v _ => Int.mul_zero _).trans ((total_const N 0).trans (Int.zero_mul _))
      rw [e, Int.mul_zero, Int.natCast_zero, Int.zero_mul]
    | succ K ih =>
      have a := ih (Nat.le_of_succ_le hK)
      have b := cor K hK
      have e : (total N fun v => s v * bits (K + 1) v) =
          total N (fun v => s v * bits K v) + total N fun v => s v * bit K v := by
        rw [← total_add]
        exact total_congr fun v _ => Int.mul_add _ _ _
      rw [e, Int.mul_add, Int.natCast_succ, Int.add_mul, Int.one_mul]
      omega
  have var : total N (fun v => bits R.length v * bits R.length v) ≤ R.length * 2 ^ N := by
    have k := total_bits_sq R.length C.length
    rwa [← List.length_append] at k
  -- The square of `bits - 2 ^ k * s` has a nonnegative sum.
  let T : ℤ := 2 ^ k
  have sq : 0 ≤ total N fun v => (bits R.length v + -T * s v) * (bits R.length v + -T * s v) :=
    total_nonneg fun v _ => by
      rw [← Int.natAbs_mul_self]; exact Int.natCast_nonneg _
  have e : (total N fun v => (bits R.length v + -T * s v) * (bits R.length v + -T * s v)) =
      total N (fun v => bits R.length v * bits R.length v) +
        (-(2 * T) * total N (fun v => s v * bits R.length v) + T * T * total N s) := by
    rw [← total_mul, ← total_mul, ← total_add, ← total_add]
    refine total_congr fun v hv => ?_
    have ss : s v * s v = s v := by rcases hs v hv with h | h <;> rw [h.1] <;> rfl
    calc (bits R.length v + -T * s v) * (bits R.length v + -T * s v)
        = bits R.length v * bits R.length v +
            (-(2 * T) * (s v * bits R.length v) + T * T * (s v * s v)) := by ring
      _ = _ := by rw [ss]
  have one : total N s ≤ 2 ^ N := by
    have k := total_mono (n := N) (f := s) (g := fun _ => 1) fun v hv => by
      rcases hs v hv with h | h <;> rw [h.1]; decide
    rwa [total_const, Int.one_mul] at k
  rw [e] at sq
  have a := sum R.length (Nat.le_refl _)
  have b := Int.mul_le_mul_of_nonneg_left one
    (Int.mul_nonneg (Int.le_of_lt (two_pow_pos k)) (Int.le_of_lt (two_pow_pos k)))
  refine Int.le_of_mul_le_mul_right (a := 2 ^ N) ?_ (two_pow_pos N)
  change (R.length : ℤ) * 2 ^ N ≤ T * T * 2 ^ N
  change (R.length : ℤ) * 2 ^ N ≤ T * _ at a
  change T * T * _ ≤ T * T * _ at b
  rw [show -(2 * T) * total N (fun v => s v * bits R.length v) =
    -(2 * (T * total N fun v => s v * bits R.length v)) by ring] at sq
  omega

/-! ### Finding a coin that matters -/

/-- A coin that matters at no level does not change the measure. -/
theorem chance_add_le_of_not {e : E} (h : ∀ k, ¬ Matters S k e) :
    chance (add e S) ≤ chance S := by
  intro n k hk
  obtain ⟨m, hm⟩ := (chance (add e S)).round hk
  rcases em ((chance S).lt n k) with y | y
  · exact y
  · exact (h (n + m) ⟨_, hm, fun l => y (((chance S).lift n m k).mpr l)⟩).elim

omit em in
theorem chance_bounded : (chance S).Bounded := ⟨1, fun ⟨L, c, _, h, k⟩ => by
  have := k.le_two_pow
  rw [Int.pow_zero, Int.mul_one, Int.one_mul] at h
  omega⟩

/-- If two sets have the same measure, then turning a coin to heads keeps this. -/
theorem chance_add_le_add {A B : (E → Prop) → Prop} (hA : Up A) (hB : Up B)
    (le : ∀ F, A F → B F) (same : chance B ≤ chance A) (e : E) :
    chance (add e B) ≤ chance (add e A) := by
  intro n k hk
  refine (em _).resolve_right fun no => ?_
  obtain ⟨m, hm⟩ := (chance (add e B)).round hk
  obtain ⟨j, near, far⟩ := LowerReal.Located.near (fun n k => (em _).imp_right fun h l =>
    h ((chance A).down l (by omega))) chance_bounded (n + m + 3)
  -- Compare the four counts on one list that begins with `e`.
  obtain ⟨C, c, d, dC, hc, ⟨i, i', le1, hi, hi'⟩, hd, p, q, le2, hp, hq⟩ :=
    chance_lt_both em (hB.add e) hA (k := (k * 2 ^ m + 1) * 2 ^ 3) (n := n + m + 3)
      (((chance (add e B)).lift _ 3 _).mp hm) near [e] (List.nodup_cons.mpr
        ⟨List.not_mem_nil, List.nodup_nil⟩)
  have idem {T : (E → Prop) → Prop} {i : ℤ} (h : Hits C (add e T) i) :
      Hits C (add e (add e T)) i := h.mono fun F k => by
    change T _ at k ⊢
    rwa [show (fun x => x = e ∨ x = e ∨ F x) = fun x => x = e ∨ F x from
      funext fun _ => propext ⟨fun h => h.elim .inl id, .inr⟩]
  have hi' : Hits C (add e (add e B)) i' := hi'
  have hp : Hits C A p := hp
  have hi' : Hits C (add e B) i' := hi'.mono fun F k => by
    change B _ at k ⊢
    rwa [show (fun x => x = e ∨ F x) = fun x => x = e ∨ x = e ∨ F x from
      funext fun _ => propext ⟨.inr, fun h => h.elim .inl id⟩]
  let N := ([e] ++ C).length
  have b1 : (q + q) * 2 ^ n ≤ k * 2 ^ N := Int.not_lt.mp fun l => no
    ⟨[e] ++ C, q + q, dC, l, q, q, Int.le_refl _, hq, idem hq⟩
  have b2 (i : ℤ) (h : Hits C (add e B) i) : (p + i) * 2 ^ (n + m + 3) ≤ (j + 2) * 2 ^ N :=
    Int.not_lt.mp fun l => far (same _ _ ⟨[e] ++ C, p + i, dC, l, p, i, Int.le_refl _,
      hp.mono le, h⟩)
  have b3 := b2 i' hi'
  have b2 := b2 i hi
  have hN : ([e] ++ C).length = N := rfl
  rw [hN] at hc hd
  have l1 := mul_two_pow_le le1 (n + m + 3)
  have l2 := mul_two_pow_le le2 (n + m + 3)
  have b1 := mul_two_pow_le b1 (m + 3)
  have := two_pow_pos N
  rw [show (k * 2 ^ m + 1) * 2 ^ 3 * 2 ^ N = k * 2 ^ N * 2 ^ (m + 3) + 8 * 2 ^ N by ring] at hc
  rw [show (q + q) * 2 ^ n * 2 ^ (m + 3) = 2 * (q * 2 ^ (n + m + 3)) by ring] at b1
  rw [Int.add_mul] at l1 l2 b2 b3
  rw [Int.add_mul j] at b2 b3
  omega

/-- **A finite set in `S` contains a coin that matters**, if the measure of `S` is less than one. -/
theorem exists_matters (up : Up S) (less : ¬ (chance S).lt 1 1) (l : List E)
    (hl : S fun x => x ∈ l) : ∃ e, e ∈ l ∧ ∃ k, Matters S k e := by
  refine (em _).resolve_right fun no => less ?_
  have none (e : E) (he : e ∈ l) : chance (add e S) ≤ chance S :=
    chance_add_le_of_not em fun k h => no ⟨e, he, k, h⟩
  clear no less
  have key : chance (fun _ : E → Prop => True) ≤ chance S := by
    induction l generalizing S with
    | nil => exact chance_mono fun F _ => up _ _ (fun x h => absurd h List.not_mem_nil) hl
    | cons a l ih =>
      have ha := none a List.mem_cons_self
      refine le_trans (ih (up.add a) (up _ _ (fun x => List.mem_cons.mp) hl) fun e he => ?_) ha
      exact le_trans (chance_add_le_add em up (up.add a) (up.le_add a) ha e)
        (le_trans (none e (List.mem_cons_of_mem a he)) (chance_mono (up.le_add a)))
  exact key _ _ ⟨[], 1, List.nodup_nil, (by decide : (1 : ℤ) * 2 ^ 0 < 1 * 2 ^ 1),
    .inr ⟨Int.le_refl _, trivial⟩⟩

/-! ### Finite sets -/

omit S in
/-- A set whose lists of distinct elements have bounded length has a list of all its elements. -/
theorem exists_enumeration {Q : E → Prop} (n : ℕ)
    (h : ∀ l : List E, l.Nodup → (∀ e, e ∈ l → Q e) → l.length ≤ n) :
    ∃ l : List E, ∀ e, e ∈ l ↔ Q e := by
  have key (r : ℕ) : ∀ l : List E, l.Nodup → (∀ e, e ∈ l → Q e) → n ≤ l.length + r →
      ∃ l : List E, ∀ e, e ∈ l ↔ Q e := by
    induction r with
    | zero =>
      intro l d hl le
      refine ⟨l, fun e => ⟨hl e, fun he => (em _).resolve_right fun no => ?_⟩⟩
      have k := h (e :: l) (List.nodup_cons.mpr ⟨no, d⟩) fun x hx =>
        (List.mem_cons.mp hx).elim (fun h => h ▸ he) (hl x)
      rw [List.length_cons] at k
      omega
    | succ r ih =>
      intro l d hl le
      rcases em (∃ e, Q e ∧ e ∉ l) with ⟨e, he, no⟩ | all
      · refine ih (e :: l) (List.nodup_cons.mpr ⟨no, d⟩) (fun x hx =>
          (List.mem_cons.mp hx).elim (fun h => h ▸ he) (hl x)) ?_
        rw [List.length_cons]
        omega
      · exact ⟨l, fun e => ⟨hl e, fun he => (em _).resolve_right fun no => all ⟨e, he, no⟩⟩⟩
  exact key n [] List.nodup_nil (fun _ h => absurd h List.not_mem_nil) (by omega)

/-- The coins that matter at one level form a finite set. -/
theorem matters_finite (up : Up S) (k : ℕ) (P : E → Prop) :
    ∃ l : List E, ∀ e, e ∈ l ↔ P e ∧ Matters S k e :=
  exists_enumeration em (2 ^ k * 2 ^ k) fun l d hl => by
    have h := matters_le em up d fun e he => (hl e he).2
    exact Int.ofNat_le.mp (by push_cast; exact h)

end Constructive
