/-
Copyright (c) 2026 LocaleLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LocaleLean contributors
-/
import LocaleLean.Constructive.InfiniteExit
import LocaleLean.Constructive.Wander

/-! # Copies of a probability space: moving around and moving away

Take a sequence of copies of a space `X` with a law of total measure one. The opens are sequences of
opens of `X`, and the measure is the sum (`LowerValuation.copies`), which is infinite. Let maps act
that move each copy to another one, together with some maps of `X` for which the zero-one law holds.

* If each copy is sent to each other copy by some of the maps, then the zero-one law holds for
  arbitrary regions (`copies_zero_one`).
* If some copy is never sent to some other, it fails (`copies_not_zero_one`).

An example is given by sequences of coins with a starting place in `ℤ`. With flips and all
translations of `ℤ` the law holds (`placed_zero_one`). With flips and the translations by
nonnegative numbers only it fails (`placed_forward_fails`): everything is carried off to infinity,
and the region to the right of zero is never left. The law still holds then for the regions that are
*equal* to their preimages (`placed_forward_invariant`). So these maps are ergodic but not
recurrent. Classically, recurrence is what makes a region that the maps send into itself invariant.
-/

open SigmaCompleteLattice SigmaSublocale

namespace Constructive

/-! ### Sums of lower reals -/

namespace LowerReal

/-- The number zero. -/
def zero : LowerReal where
  lt _ k := k < 0
  down h le := Int.lt_of_le_of_lt le h
  scale := ⟨fun h => by omega, fun h => by omega⟩
  round {n k} h := ⟨1, by omega⟩
  neg _ := by decide

/-- The number is at most `b / 2 ^ p`. -/
def AtMost (x : LowerReal) (p : ℕ) (b : ℤ) : Prop := ∀ n k, x.lt n k → k * 2 ^ p < b * 2 ^ n

/-- The number is at least `b`. -/
def AtLeast (x : LowerReal) (b : ℤ) : Prop := ∀ n, x.lt n (b * 2 ^ n - 1)

theorem atMost_of_not_lt {x : LowerReal} {p : ℕ} {b : ℤ} (h : ¬ x.lt p b) : AtMost x p b :=
  fun n k hk => Int.not_le.mp fun le => h ((x.lift p n b).mpr
    (recast (x.down ((x.lift n p k).mp hk) le) (Nat.add_comm n p) rfl))

theorem AtMost.add {x y : LowerReal} {p : ℕ} {b c : ℤ} (hx : AtMost x p b) (hy : AtMost y p c) :
    AtMost (x + y) p (b + c) := by
  rintro n k ⟨m, i, j, hi, hj, e⟩
  have h1 := hx _ _ hi
  have h2 := hy _ _ hj
  have e := mul_two_pow_le e p
  refine Int.lt_of_mul_lt_mul_right (a := 2 ^ m) ?_ (Int.le_of_lt (two_pow_pos m))
  rw [show (b + c) * 2 ^ n * 2 ^ m = b * 2 ^ (n + m) + c * 2 ^ (n + m) by ring,
    show k * 2 ^ p * 2 ^ m = k * 2 ^ m * 2 ^ p by ring]
  rw [Int.add_mul] at e
  omega

theorem AtMost.neg {x : LowerReal} {p : ℕ} (hx : AtMost x p 0) {n : ℕ} {k : ℤ} (h : x.lt n k) :
    k < 0 := by
  have h := hx _ _ h
  rw [Int.zero_mul] at h
  exact Int.lt_of_mul_lt_mul_right (by rwa [Int.zero_mul]) (Int.le_of_lt (two_pow_pos p))

theorem AtLeast.add {x y : LowerReal} {b c : ℤ} (hx : AtLeast x b) (hy : AtLeast y c) :
    AtLeast (x + y) (b + c) := fun n => by
  refine ⟨1, _, _, hx (n + 1), hy (n + 1), Int.le_of_eq ?_⟩
  ring

theorem add_le_of_atMost_zero {x y : LowerReal} {p : ℕ} (hy : AtMost y p 0) : x + y ≤ x := by
  rintro n k ⟨m, i, j, hi, hj, e⟩
  have h := hy.neg hj
  exact (x.lift n m k).mpr (x.down hi (by omega))

theorem add_shuffle (x y z w : LowerReal) : x + y + (z + w) = x + z + (y + w) := by
  have key (x y z w : LowerReal) : x + y + (z + w) ≤ x + z + (y + w) := by
    rintro n k ⟨m, i, j, ⟨p, a, b, ha, hb, e⟩, ⟨r, c, d, hc, hd, f⟩, g⟩
    have ha := (x.lift _ r _).mp ha
    have hb := (y.lift _ r _).mp hb
    have hc := (z.lift _ p _).mp hc
    have hd := (w.lift _ p _).mp hd
    refine ⟨m + p + r, a * 2 ^ r + c * 2 ^ p, b * 2 ^ r + d * 2 ^ p,
      ⟨0, _, _, recast ha (by omega) rfl, recast hc (by omega) rfl, by
        rw [Int.pow_zero, Int.mul_one]⟩,
      ⟨0, _, _, recast hb (by omega) rfl, recast hd (by omega) rfl, by
        rw [Int.pow_zero, Int.mul_one]⟩, ?_⟩
    have e := mul_two_pow_le e r
    have f := mul_two_pow_le f p
    have g := mul_two_pow_le g (p + r)
    rw [Int.add_mul] at e f g
    rw [show i * 2 ^ (p + r) = i * 2 ^ p * 2 ^ r by ring,
      show j * 2 ^ (p + r) = j * 2 ^ r * 2 ^ p by ring] at g
    rw [show k * 2 ^ (m + p + r) = k * 2 ^ m * 2 ^ (p + r) by ring]
    omega
  exact le_antisymm (key x y z w) (key x z y w)

end LowerReal

/-! ### Sequences of opens -/

section Sequences
variable {X : Type*} [SigmaFrame X]

instance : SigmaFrame (ℕ → X) where
  σSup f n := σSup fun i => f i n
  le_σSup f i n := le_σSup (fun i => f i n) i
  σSup_le _ _ h n := σSup_le _ _ fun i => h i n
  inf_σSup_le x f n := (SigmaFrame.inf_σSup_eq (x n) fun i => f i n).le

/-- Copy number `n`, as a map from `X` to the union of the copies. -/
def copy (n : ℕ) : (ℕ → X) →σ X where
  toFun U := U n
  map_inf' _ _ := rfl
  map_top' := rfl
  map_bot' := rfl
  map_σSup' _ := rfl

/-- The open that is `V` in copy `n` and everything in the other copies. -/
def onCopy (n : ℕ) (V : X) (m : ℕ) : X := if m = n then V else ⊤

theorem onCopy_self (n : ℕ) (V : X) : onCopy n V n = V := ite_eq_left rfl

theorem le_onCopy {n : ℕ} {V : X} {U : ℕ → X} (h : U n ≤ V) : U ≤ onCopy n V := fun m => by
  unfold onCopy
  split
  · next e => rw [e]; exact h
  · exact le_top

theorem copy_isProper (n : ℕ) : IsProper (copy (X := X) n) (onCopy n) where
  mono h := le_onCopy (by rwa [onCopy_self])
  unit U := le_onCopy le_rfl
  counit V := (onCopy_self n V).le
  inf V W := le_onCopy (by
    change onCopy n V n ⊓ onCopy n W n ≤ _; rw [onCopy_self, onCopy_self])
  closed V U m := by
    change onCopy n (V ⊔ U n) m ≤ onCopy n V m ⊔ U m
    unfold onCopy
    split
    · next e => rw [e]
    · exact le_top.trans le_sup_left
  cont f _ m := by
    change onCopy n (σSup f) m ≤ σSup fun i => onCopy n (f i) m
    unfold onCopy
    split
    · exact le_rfl
    · exact le_σSup (fun _ : ℕ => (⊤ : X)) 0

end Sequences

/-! ### The sum of the measures -/

namespace LowerValuation
variable {X : Type*} [SigmaFrame X] (μ : LowerValuation X)

/-- The measure of the first `N` copies. -/
def sumTo : ℕ → (ℕ → X) → LowerReal
  | 0, _ => .zero
  | N + 1, U => sumTo N U + μ (U N)

variable {μ}

theorem sumTo_mono (N : ℕ) {U V : ℕ → X} (h : ∀ n, n < N → U n ≤ V n) :
    μ.sumTo N U ≤ μ.sumTo N V := by
  induction N with
  | zero => exact le_rfl
  | succ N ih =>
    exact LowerReal.add_mono (ih fun n hn => h n (Nat.lt_succ_of_lt hn))
      (μ.mono (h N (Nat.lt_succ_self N)))

theorem sumTo_le {N M : ℕ} (h : N ≤ M) (U : ℕ → X) : μ.sumTo N U ≤ μ.sumTo M U := by
  induction h with
  | refl => exact le_rfl
  | step _ ih => exact ih.trans (LowerReal.le_add _ _)

theorem bot_atMost (p : ℕ) : (μ ⊥).AtMost p 0 := fun n k h => by
  have k0 := LowerReal.atMost_of_not_lt μ.map_bot' _ _ h
  rw [Int.pow_zero, Int.mul_one, Int.zero_mul] at k0
  rw [Int.zero_mul]
  exact Int.mul_neg_of_neg_of_pos k0 (two_pow_pos p)

/-- After copy `N` nothing is added. -/
theorem sumTo_le_of_bot {N : ℕ} {U : ℕ → X} (h : ∀ n, N ≤ n → U n = ⊥) (M : ℕ) :
    μ.sumTo M U ≤ μ.sumTo N U := by
  induction M with
  | zero => exact sumTo_le (Nat.zero_le N) U
  | succ M ih =>
    rcases Nat.lt_or_ge M N with lt | ge
    · exact sumTo_le lt U
    · refine le_trans (LowerReal.add_le_of_atMost_zero (p := 0) ?_) ih
      rw [h M ge]
      exact bot_atMost 0

theorem sumTo_atMost {N p : ℕ} {U : ℕ → X} {c : ℤ} (h : ∀ n, n < N → (μ (U n)).AtMost p c) :
    (μ.sumTo N U).AtMost p (N * c) := by
  induction N with
  | zero =>
    intro n k h
    rw [Int.natCast_zero, Int.zero_mul, Int.zero_mul]
    exact Int.mul_neg_of_neg_of_pos h (two_pow_pos p)
  | succ N ih =>
    rw [Int.natCast_succ, Int.add_mul, Int.one_mul]
    exact (ih fun n hn => h n (Nat.lt_succ_of_lt hn)).add (h N (Nat.lt_succ_self N))

theorem sumTo_atLeast {N : ℕ} {U : ℕ → X} (h : ∀ n, n < N → (μ (U n)).AtLeast 1) :
    (μ.sumTo N U).AtLeast N := by
  induction N with
  | zero =>
    intro n
    change (_ : ℤ) < 0
    rw [Int.natCast_zero, Int.zero_mul]
    decide
  | succ N ih => exact (ih fun n hn => h n (Nat.lt_succ_of_lt hn)).add (h N (Nat.lt_succ_self N))

theorem sumTo_lt {N m : ℕ} {U : ℕ → X} {c : ℤ} (h : ∀ n, n < N → (μ (U n)).lt m c) :
    (μ.sumTo N U).lt m (N * c - 1) := by
  induction N with
  | zero =>
    change (_ : ℤ) < 0
    rw [Int.natCast_zero, Int.zero_mul]
    decide
  | succ N ih =>
    refine ⟨0, _, _, ih fun n hn => h n (Nat.lt_succ_of_lt hn), h N (Nat.lt_succ_self N), ?_⟩
    rw [Int.natCast_succ, Int.pow_zero, Int.mul_one, Int.add_mul]
    omega

variable (μ) in
/-- The sum of the measures of the copies. -/
def copies : LowerValuation (ℕ → X) where
  toFun U :=
    { lt n k := ∃ N, (μ.sumTo N U).lt n k
      down := fun ⟨N, h⟩ le => ⟨N, (μ.sumTo N U).down h le⟩
      scale := exists_congr fun N => (μ.sumTo N U).scale
      round := fun ⟨N, h⟩ => ((μ.sumTo N U).round h).imp fun _ h => ⟨N, h⟩
      neg := fun n => ⟨0, (μ.sumTo 0 U).neg n⟩ }
  map_bot' := fun ⟨N, h⟩ => by
    have k := sumTo_le_of_bot (N := 0) (U := (⊥ : ℕ → X)) (fun _ _ => rfl) N _ _ h
    exact absurd (show (0 : ℤ) < 0 from k) (by decide)
  mono' h _ _ := fun ⟨N, k⟩ => ⟨N, sumTo_mono N (fun n _ => h n) _ _ k⟩
  modular' U V := by
    have e (N : ℕ) : μ.sumTo N U + μ.sumTo N V = μ.sumTo N (U ⊔ V) + μ.sumTo N (U ⊓ V) := by
      induction N with
      | zero => rfl
      | succ N ih =>
        rw [sumTo, sumTo, LowerReal.add_shuffle, ih, μ.modular, LowerReal.add_shuffle]; rfl
    have key (A B C D : ℕ → X)
        (e : ∀ N, μ.sumTo N A + μ.sumTo N B = μ.sumTo N C + μ.sumTo N D) (n : ℕ) (k : ℤ)
        (h : ∃ m a b, (∃ N, (μ.sumTo N A).lt (n + m) a) ∧ (∃ N, (μ.sumTo N B).lt (n + m) b) ∧
          k * 2 ^ m ≤ a + b) :
        ∃ m a b, (∃ N, (μ.sumTo N C).lt (n + m) a) ∧ (∃ N, (μ.sumTo N D).lt (n + m) b) ∧
          k * 2 ^ m ≤ a + b := by
      obtain ⟨m, a, b, ⟨N, ha⟩, ⟨M, hb⟩, le⟩ := h
      have l : (μ.sumTo (N + M) A + μ.sumTo (N + M) B).lt n k :=
        ⟨m, a, b, sumTo_le (Nat.le_add_right N M) A _ _ ha,
          sumTo_le (Nat.le_add_left M N) B _ _ hb, le⟩
      rw [e] at l
      obtain ⟨m, a, b, ha, hb, le⟩ := l
      exact ⟨m, a, b, ⟨_, ha⟩, ⟨_, hb⟩, le⟩
    exact le_antisymm (key U V _ _ e) (key _ _ U V fun N => (e N).symm)
  cont' f up n k := fun ⟨N, h⟩ => by
    have mono {i j : ℕ} (le : i ≤ j) : f i ≤ f j := by
      induction le with
      | refl => exact le_rfl
      | step _ ih => exact ih.trans (up _)
    have key (N : ℕ) : ∀ n k, (μ.sumTo N (σSup f)).lt n k → ∃ i, (μ.sumTo N (f i)).lt n k := by
      induction N with
      | zero => exact fun n k h => ⟨0, h⟩
      | succ N ih =>
        rintro n k ⟨m, a, b, ha, hb, le⟩
        obtain ⟨i, hi⟩ := ih _ _ ha
        obtain ⟨j, hj⟩ := μ.cont' (fun i => f i N) (fun i => up i N) _ _ hb
        exact ⟨i + j, m, a, b, sumTo_mono N (fun n _ => mono (Nat.le_add_right i j) n) _ _ hi,
          μ.mono (mono (Nat.le_add_left j i) N) _ _ hj, le⟩
    exact (key N n k h).imp fun _ h => ⟨N, h⟩

theorem copies_lt {U : ℕ → X} {n : ℕ} {k : ℤ} :
    (μ.copies U).lt n k ↔ ∃ N, (μ.sumTo N U).lt n k := Iff.rfl

theorem le_copies (U : ℕ → X) (n : ℕ) : μ (U n) ≤ μ.copies U := fun _ _ h =>
  ⟨n + 1, LowerReal.add_comm_le _ _ _ _ (LowerReal.le_add _ _ _ _ h)⟩

/-- The opens `U 0, …, U (N - 1)` in the first `N` copies, and nothing in the others. -/
def cutAt (N : ℕ) (U : ℕ → X) (n : ℕ) : X := if n < N then U n else ⊥

theorem cutAt_of_lt {N n : ℕ} (h : n < N) (U : ℕ → X) : cutAt N U n = U n := ite_eq_left h

theorem cutAt_of_ge {N n : ℕ} (h : N ≤ n) (U : ℕ → X) : cutAt N U n = ⊥ :=
  ite_eq_right (Nat.not_lt.mpr h)

theorem copies_cutAt_le (N : ℕ) (U : ℕ → X) :
    μ.copies (cutAt N U) ≤ μ.sumTo N U := fun _ _ ⟨M, h⟩ =>
  sumTo_mono N (fun _ hn => (cutAt_of_lt hn U).le) _ _
    (sumTo_le_of_bot (fun _ hn => cutAt_of_ge hn U) M _ _ h)

theorem le_copies_cutAt (N : ℕ) (U : ℕ → X) : μ.sumTo N U ≤ μ.copies (cutAt N U) := fun _ _ h =>
  ⟨N, sumTo_mono N (fun _ hn => (cutAt_of_lt hn U).ge) _ _ h⟩

theorem cutAt_inf (N : ℕ) (U V : ℕ → X) : cutAt N U ⊓ V ≤ cutAt N (U ⊓ V) := fun n => by
  change cutAt N U n ⊓ V n ≤ _
  unfold cutAt
  split
  · exact le_rfl
  · exact inf_le_left

/-- A law of total measure one. -/
structure IsUnit (μ : LowerValuation X) : Prop where
  atMost : (μ ⊤).AtMost 0 1
  atLeast : (μ ⊤).AtLeast 1

/-- The union of the copies is exhausted by finitely many of them at a time. -/
def IsUnit.exhaustion (one : μ.IsUnit) : Exhaustion μ.copies where
  part N := cutAt N ⊤
  up N n := by
    unfold cutAt
    split
    · next h => rw [ite_eq_left (Nat.lt_succ_of_lt h)]
    · exact bot_le
  cover := top_le_iff.mp fun n =>
    (cutAt_of_lt (Nat.lt_succ_self n) (⊤ : ℕ → X)).ge.trans
      (le_σSup (fun N => cutAt N (⊤ : ℕ → X)) (n + 1) n)
  bounded N := by
    refine ⟨N, fun h => ?_⟩
    have k := sumTo_atMost (fun _ _ => one.atMost) _ _ (copies_cutAt_le N _ _ _ h)
    omega

end LowerValuation

/-! ### Maps that move the copies -/

section Moves
open LowerValuation
variable {X ι : Type*} [SigmaFrame X] {b : ι → X →σ X} {P : (ℕ → ℕ) → Prop}

variable (b P) in
/-- Copy `n` is sent to copy `e n` by the map `b i`. -/
def moves (g : ι × {e // P e}) : (ℕ → X) →σ (ℕ → X) where
  toFun U n := b g.1 (U (g.2.1 n))
  map_inf' _ _ := funext fun _ => (b g.1).map_inf _ _
  map_top' := funext fun _ => (b g.1).map_top
  map_bot' := funext fun _ => (b g.1).map_bot
  map_σSup' _ := funext fun _ => (b g.1).map_σSup _

theorem moves_acting (act : IsActing b) (one : P fun n => n)
    (comp : ∀ e f, P e → P f → P fun n => f (e n)) : IsActing (moves b P) := by
  refine ⟨?_, fun ⟨i, e, he⟩ ⟨j, f, hf⟩ => ?_⟩
  · obtain ⟨i, hi⟩ := act.one
    exact ⟨(i, ⟨_, one⟩), fun U => funext fun n => hi _⟩
  · obtain ⟨k, hk⟩ := act.comp i j
    exact ⟨(k, ⟨_, comp e f he hf⟩), fun U => funext fun n => hk _⟩

/-- The meet of the first opens. -/
def meetTo (U : ℕ → X) : ℕ → X
  | 0 => ⊤
  | n + 1 => meetTo U n ⊓ U n

theorem meetTo_le {U : ℕ → X} {n N : ℕ} (h : n < N) : meetTo U N ≤ U n := by
  induction N with
  | zero => exact absurd h (Nat.not_lt_zero n)
  | succ N ih =>
    rcases Nat.lt_or_ge n N with lt | ge
    · exact inf_le_left.trans (ih lt)
    · obtain rfl := Nat.le_antisymm (Nat.le_of_lt_succ h) ge
      exact inf_le_right

theorem le_meetTo {Z : SigmaSublocale X} {U : ℕ → X} (h : ∀ n, Z ≤ openSub (U n)) (N : ℕ) :
    Z ≤ openSub (meetTo U N) := by
  induction N with
  | zero => rw [meetTo, openSub_top]; exact le_top
  | succ N ih => rw [meetTo, openSub_inf]; exact le_inf ih (h N)

variable {μ : LowerValuation X} {Z : SigmaSublocale (ℕ → X)}

/-- If copy `m` can be sent to copy `n`, then the part of a stable region in copy `m` is inside its
part in copy `n`. -/
theorem slice_le (act : IsActing b) (st : Stable (moves b P) Z) {m n : ℕ} {e : ℕ → ℕ} (he : P e)
    (h : e m = n) : pullback (copy m) Z ≤ pullback (copy n) Z := by
  obtain ⟨i, hi⟩ := act.one
  have k := pullback_mono (copy m) (st (i, ⟨e, he⟩))
  rw [← pullback_comp] at k
  have eq : (copy m).comp (moves b P (i, ⟨e, he⟩)) = copy n :=
    SigmaFrameHom.ext fun U => (hi _).trans (congrArg U h)
  rwa [eq] at k

theorem slice_stable (one : P fun n => n) (st : Stable (moves b P) Z) (n : ℕ) :
    Stable b (pullback (copy n) Z) := fun i => by
  have k := pullback_mono (copy n) (st (i, ⟨_, one⟩))
  rw [← pullback_comp] at k ⊢
  exact k

/-- If a region is inside the opens `U n` whose average is less than one, then the meet of these
opens is less than full. -/
theorem lessThanFull_meetTo (one : μ.IsUnit) {U : ℕ → X} {N n : ℕ} {k : ℤ}
    (no : ¬ (μ.sumTo N U).lt n k) (lt : (μ.sumTo N ⊤).lt n k) :
    LessThanFull μ (meetTo U N) := by
  refine ⟨n + N, 1 * 2 ^ (n + N) - 1, fun h => no ?_, one.atLeast _⟩
  have l := sumTo_lt (U := U) (N := N) fun m hm => μ.mono (meetTo_le hm) _ _ h
  refine ((μ.sumTo N U).lift n N k).mpr ((μ.sumTo N U).down l ?_)
  have a := sumTo_atMost (fun _ _ => one.atMost) _ _ lt
  rw [Int.pow_zero, Int.mul_one, Int.mul_one] at a
  have a := mul_two_pow_le (Int.add_one_le_of_lt a) N
  have p : (N : ℤ) + 1 ≤ 2 ^ N := by
    have := Int.ofNat_le.mpr (Nat.succ_le_of_lt (Nat.lt_two_pow_self (n := N)))
    rwa [Int.natCast_pow] at this
  rw [Int.add_mul, Int.one_mul, Int.mul_assoc, ← Int.pow_add] at a
  rw [Int.mul_sub, Int.one_mul, Int.mul_one]
  omega

/-- **The zero-one law for copies that are moved into each other.** Let the zero-one law hold for
the maps `b` of `X`, and let some map send copy `m` to copy `n`, for all `m` and `n`. Then a stable
region of the union of the copies that misses a definite amount of measure somewhere is null on
every bounded part. The measure is infinite. -/
theorem copies_zero_one (one : μ.IsUnit) (act : IsActing b)
    (law : ∀ Z, Stable b Z → Deficient μ Z → Null μ Z) (id : P fun n => n)
    (reach : ∀ m n, ∃ e, P e ∧ e m = n) (st : Stable (moves b P) Z)
    (less : one.exhaustion.LocallyDeficient Z) : one.exhaustion.LocallyNull Z := by
  have all (m n : ℕ) : pullback (copy m) Z ≤ pullback (copy n) Z :=
    (reach m n).elim fun _ h => slice_le act st h.1 h.2
  obtain ⟨U, le, N, n, k, no, lt⟩ := less
  have inU (m : ℕ) : pullback (copy 0) Z ≤ openSub (U m) := by
    have h := (all 0 m).trans (pullback_mono _ le)
    rwa [pullback_openSub] at h
  have cut : cutAt N U ≤ cutAt N ⊤ ⊓ U := fun m => by
    change cutAt N U m ≤ cutAt N ⊤ m ⊓ U m
    unfold cutAt
    split
    · exact le_inf le_top le_rfl
    · exact bot_le
  have null := law _ (slice_stable id st 0) ⟨_, le_meetTo inU N, lessThanFull_meetTo one
    (fun h => no ((copies μ).mono cut _ _ (le_copies_cutAt N U _ _ h)))
    (copies_cutAt_le N _ _ _ lt)⟩
  intro M s
  obtain ⟨V, hV, small⟩ := null (s + M)
  refine ⟨cutAt M fun _ => V, ?_, fun h => ?_⟩
  · have each (m : ℕ) : Z ≤ openSub (onCopy m V) :=
      (copy_isProper m).rel_top ((all m 0).trans hV)
    refine (inf_le_inf_right _ (le_meetTo each M)).trans ?_
    change openSub (meetTo (fun m => onCopy m V) M) ⊓ openSub (cutAt M ⊤) ≤ _
    rw [← openSub_inf]
    refine openSub_mono fun m => ?_
    change meetTo (fun m => onCopy m V) M m ⊓ cutAt M ⊤ m ≤ cutAt M (fun _ => V) m
    rcases Nat.lt_or_ge m M with lt | ge
    · rw [cutAt_of_lt lt fun _ => V]
      exact inf_le_left.trans
        ((meetTo_le (U := fun m => onCopy m V) lt m).trans (onCopy_self m V).le)
    · rw [cutAt_of_ge ge ⊤]
      exact inf_le_right.trans bot_le
  · have k := sumTo_atMost (fun _ _ => LowerReal.atMost_of_not_lt small) _ _
      (copies_cutAt_le M _ _ _ h)
    rw [Int.one_mul, Int.mul_one, Int.pow_add, Int.mul_comm] at k
    have k := Int.lt_of_mul_lt_mul_right k (Int.le_of_lt (two_pow_pos s))
    have p := Int.ofNat_le.mpr (Nat.le_of_lt (Nat.lt_two_pow_self (n := M)))
    rw [Int.natCast_pow] at p
    exact absurd k (Int.not_lt.mpr p)

/-- **The law fails if some copy is never reached.** Let `S` be a decidable set of copies that the
maps send into itself, with a copy in it and a copy outside. Then the copies in `S` are a stable
region that misses measure and is not null. -/
theorem copies_not_zero_one (one : μ.IsUnit) (S : ℕ → Bool)
    (closed : ∀ e, P e → ∀ n, S n = true → S (e n) = true) {m n : ℕ} (hm : S m = true)
    (hn : S n = false) : ¬ ∀ Z, Stable (moves b P) Z → one.exhaustion.LocallyDeficient Z →
      one.exhaustion.LocallyNull Z := by
  intro law
  let R : ℕ → X := fun n => cond (S n) ⊤ ⊥
  have st : Stable (moves b P) (openSub R) := fun ⟨i, e, he⟩ => by
    rw [pullback_openSub]
    refine openSub_mono fun n => ?_
    change cond (S n) ⊤ ⊥ ≤ b i (cond (S (e n)) ⊤ ⊥)
    cases h : S n with
    | false => exact bot_le
    | true => rw [closed e he n h]; exact (b i).map_top.ge
  have no : ¬ (μ.copies (cutAt (n + 1) ⊤ ⊓ R)).lt 0 n := by
    intro h
    have h := copies_cutAt_le (n + 1) _ _ _ ((copies μ).mono (cutAt_inf (n + 1) ⊤ R) _ _ h)
    have first : (μ.sumTo n (⊤ ⊓ R)).AtMost 0 n := by
      have k := sumTo_atMost (N := n) (U := ⊤ ⊓ R) (fun j _ i k h =>
        one.atMost i k (μ.mono le_top _ _ h))
      rwa [Int.mul_one] at k
    have last : (μ ((⊤ ⊓ R) n)).AtMost 0 0 := by
      have e : (⊤ ⊓ R) n = ⊥ := by
        change ⊤ ⊓ cond (S n) ⊤ ⊥ = ⊥
        rw [hn]; exact top_inf_eq _
      rw [e]
      exact bot_atMost 0
    have k := first.add last _ _ h
    omega
  have lt : (μ.copies (cutAt (n + 1) ⊤)).lt 0 n := by
    have k := le_copies_cutAt (n + 1) _ _ _ (sumTo_atLeast (N := n + 1) (U := (⊤ : ℕ → X))
      (fun _ _ => one.atLeast) 0)
    exact LowerReal.recast k rfl (by rw [Int.natCast_succ]; omega)
  obtain ⟨T, hT, small⟩ := law (openSub R) st ⟨R, le_rfl, n + 1, 0, n, no, lt⟩ (m + 1) 1
  change openSub R ⊓ openSub (cutAt (m + 1) ⊤) ≤ _ at hT
  rw [← openSub_inf, openSub_le_openSub_iff] at hT
  have full : (⊤ : X) ≤ T m := by
    refine le_trans ?_ (hT m)
    change ⊤ ≤ cond (S m) ⊤ ⊥ ⊓ cutAt (m + 1) ⊤ m
    rw [hm, cutAt_of_lt (Nat.lt_succ_self m)]
    exact le_inf le_rfl le_rfl
  exact small (le_copies T m _ _ (μ.mono full _ _ (one.atLeast 1)))

/-- **For copies the zero-one law is transitivity**, if it is decidable which copies are reached. -/
theorem copies_zero_one_iff (one : μ.IsUnit) (act : IsActing b)
    (law : ∀ Z, Stable b Z → Deficient μ Z → Null μ Z) (id : P fun n => n)
    (comp : ∀ e f, P e → P f → P fun n => f (e n))
    (dec : ∀ m n, Decidable (∃ e, P e ∧ e m = n)) :
    (∀ Z, Stable (moves b P) Z → one.exhaustion.LocallyDeficient Z →
      one.exhaustion.LocallyNull Z) ↔ ∀ m n, ∃ e, P e ∧ e m = n := by
  refine ⟨fun h m n => ?_, fun reach Z st less => copies_zero_one one act law id reach st less⟩
  refine Decidable.byContradiction fun no => ?_
  refine copies_not_zero_one one (fun n => decide (∃ e, P e ∧ e m = n)) (fun e he n hn => ?_)
    (m := m) (n := n) (decide_eq_true ⟨_, id, rfl⟩) (decide_eq_false no) h
  obtain ⟨f, hf, hfn⟩ := of_decide_eq_true hn
  exact decide_eq_true ⟨_, comp f e hf he, congrArg e hfn⟩

end Moves

/-! ### Coins with a starting place -/

section Placed
open LowerValuation CoinOpen

theorem fair_isUnit : fair.IsUnit where
  atMost n k h := by
    rw [Int.pow_zero, Int.mul_one, Int.one_mul]
    exact Int.not_le.mp fun le => fair_top_le n ((fair ⊤).down h le)
  atLeast n := fair_top_lt (by rw [Int.one_mul]; omega)

/-- The translations of `ℤ`, on the places of integers. -/
def Translation (e : ℕ → ℕ) : Prop := ∃ z : ℤ, e = slide z

/-- The translations by nonnegative numbers. -/
def ForwardTranslation (e : ℕ → ℕ) : Prop := ∃ z : ℤ, 0 ≤ z ∧ e = slide z

theorem slide_zero : slide 0 = fun n => n := funext fun n => by
  rw [slide, Int.add_zero, place_spot]

theorem slide_slide (z w : ℤ) : (fun n => slide w (slide z n)) = slide (z + w) :=
  funext fun n => by rw [slide, spot_slide, slide, Int.add_assoc]

/-- The infinite law of coins together with a place in `ℤ`. -/
def placed : Exhaustion fair.copies := fair_isUnit.exhaustion

/-- **A zero-one law for an infinite measure, without choice.** Take sequences of coins with a
place in `ℤ`. A region that is stable under flips of finitely many coins and under translations of
`ℤ`, and that misses a definite amount of measure somewhere, is null on every bounded part. -/
theorem placed_zero_one {Z : SigmaSublocale (ℕ → CoinOpen)}
    (st : Stable (moves flips Translation) Z) (less : placed.LocallyDeficient Z) :
    placed.LocallyNull Z :=
  copies_zero_one fair_isUnit flips_acting (fun _ => tail_zero_one) ⟨0, slide_zero.symm⟩
    (fun m n => ⟨_, ⟨spot n - spot m, rfl⟩, by
      rw [slide, show spot m + (spot n - spot m) = spot n by omega, place_spot]⟩) st less

/-- So each open that misses measure somewhere can be left from everywhere, by a strategy. -/
theorem placed_exits {U : ℕ → CoinOpen} (less : ∃ i, LessOn fair.copies (placed.part i) U) :
    placed.Exits (moves flips Translation) U :=
  (Exhaustion.zero_one_iff (moves_acting flips_acting ⟨0, slide_zero.symm⟩
    fun _ _ ⟨z, hz⟩ ⟨w, hw⟩ => ⟨z + w, by rw [hz, hw, slide_slide]⟩)).mpr
    (fun _ => placed_zero_one) U less

/-- **If one can only go forward, the law fails**: the region to the right of zero is stable, misses
measure, and is not null. -/
theorem placed_forward_fails : ¬ ∀ Z, Stable (moves flips ForwardTranslation) Z →
    placed.LocallyDeficient Z → placed.LocallyNull Z :=
  copies_not_zero_one fair_isUnit (fun n => decide (0 ≤ spot n))
    (fun e ⟨z, hz, he⟩ n hn => by
      have hn := of_decide_eq_true hn
      rw [he]
      exact decide_eq_true (by rw [spot_slide]; omega))
    (m := place 0) (n := place (-1)) (by rw [spot_place]; rfl) (by rw [spot_place]; rfl)

/-- **Going forward is ergodic**: a region that is equal to its preimages under flips and forward
translations, and misses a definite amount of measure somewhere, is null on every bounded part. -/
theorem placed_forward_invariant {Z : SigmaSublocale (ℕ → CoinOpen)}
    (inv : ∀ g, pullback (moves flips ForwardTranslation g) Z = Z)
    (less : placed.LocallyDeficient Z) : placed.LocallyNull Z := by
  refine placed_zero_one (fun ⟨i, e, z, he⟩ => ?_) less
  obtain ⟨o, ho⟩ := flips_acting.one
  have key (w : ℤ) (hw : 0 ≤ w) (hz : 0 ≤ z + w) :
      Z ≤ pullback (moves flips Translation (i, ⟨e, z, he⟩)) Z := by
    have k := congrArg (pullback (moves flips Translation (i, ⟨e, z, he⟩)))
      (inv (o, ⟨slide w, w, hw, rfl⟩))
    rw [← pullback_comp] at k
    have eq : (moves flips Translation (i, ⟨e, z, he⟩)).comp
        (moves flips ForwardTranslation (o, ⟨slide w, w, hw, rfl⟩)) =
        moves flips ForwardTranslation (i, ⟨slide (z + w), z + w, hz, rfl⟩) :=
      SigmaFrameHom.ext fun U => funext fun n => by
        change flips i (flips o (U (slide w (e n)))) = flips i (U (slide (z + w) n))
        rw [ho, he, ← slide_slide]
    rw [eq, inv] at k
    exact k.le
  exact key z.natAbs (by omega) (by omega)

end Placed
end Constructive
