/-
Copyright (c) 2026 LocaleLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LocaleLean contributors
-/
import LocaleLean.Constructive.Copies
import LocaleLean.Constructive.QuotientJoins

/-! # From null on each part to null

A region of an infinite space may be null on each part of bounded measure. Is it null? The usual
proof takes a small open around each part of the region and joins them. The measure of the join is
no problem (`small_σSup`), but picking the opens is a choice.

* The step follows from *finite* multiple choice: for a sequence of inhabited sets there is a
  sequence of finite inhabited subsets (`nullGlues_of_finite`). Finitely many small opens around the
  same part can be met.
* The step gives countable multiple choice, the price of joins in quotients
  (`multipleChoice_of_nullGlues`). In fact it gives finite multiple choice, but this needs more
  work (`LocaleLean.Constructive.GluePrice`).
* Suppose each part of the region is inside an open of measure *zero*. The question whether the
  whole region is inside such an open costs countable multiple choice exactly
  (`zeroGlues_iff`). Opens of measure zero can be joined, so any hereditarily countable set of
  candidates is as good as one.

As for quotients, excluded middle and unique choice are assumed for these comparisons, and are
hypotheses of the theorems.
-/

open SigmaCompleteLattice SigmaSublocale

namespace Constructive

/-! ### Joins of small opens -/

namespace LowerValuation
variable {X : Type*} [SigmaFrame X] {μ : LowerValuation X}

theorem sup_le_add (U V : X) : μ (U ⊔ V) ≤ μ U + μ V := by
  rw [μ.modular]
  exact LowerReal.le_add _ _

theorem partialSup_atMost {s : ℕ} {W : ℕ → X} (h : ∀ i, Small μ (s + i + 1) (W i)) (N : ℕ) :
    (μ (partialSup W N)).AtMost (s + N) (2 ^ N - 1) := by
  induction N with
  | zero => exact bot_atMost _
  | succ N ih =>
    intro n k hk
    have one : (μ (partialSup W N)).AtMost (s + (N + 1)) (2 * (2 ^ N - 1)) := fun n k h => by
      have := ih n k h
      rw [show s + (N + 1) = s + N + 1 by rfl, Int.pow_succ]
      rw [show k * (2 ^ (s + N) * 2) = 2 * (k * 2 ^ (s + N)) by ring,
        show 2 * (2 ^ N - 1) * 2 ^ n = 2 * ((2 ^ N - 1) * 2 ^ n : ℤ) by ring]
      omega
    have k0 := (one.add (LowerReal.atMost_of_not_lt (h N))) n k (sup_le_add _ _ _ _ hk)
    rwa [show 2 * (2 ^ N - 1) + 1 = (2 ^ (N + 1) - 1 : ℤ) by ring] at k0

/-- **Small opens with shrinking bounds have a small join.** -/
theorem small_σSup {s : ℕ} {W : ℕ → X} (h : ∀ i, Small μ (s + i + 1) (W i)) :
    Small μ s (σSup W) := by
  intro lt
  rw [← σSup_partialSup] at lt
  obtain ⟨N, hN⟩ := μ.cont' (partialSup W) (fun _ => le_sup_left) _ _ lt
  have k := partialSup_atMost h N _ _ hN
  rw [Int.one_mul, Int.pow_add, Int.mul_comm, Int.sub_mul, Int.one_mul] at k
  have := two_pow_pos s
  omega

/-- Neighbourhoods of the parts of a region join to a neighbourhood of the region. -/
theorem Exhaustion.le_openSub_σSup (E : Exhaustion μ) {Z : SigmaSublocale X} {W : ℕ → X}
    (h : ∀ i, Z ⊓ openSub (E.part i) ≤ openSub (W i)) : Z ≤ openSub (σSup W) := by
  have k := Z.σSup_congr fun i => (openSub_inf_rel' _ _ _ _).mp (le_openSub_iff.mp (h i))
  have k : Z.rel ⊤ (σSup fun i => W i ⊓ E.part i) := by
    rwa [show (fun i => ⊤ ⊓ E.part i) = E.part from funext fun _ => top_inf_eq _, E.cover] at k
  exact (le_openSub_iff.mpr k).trans (openSub_mono (σSup_le_σSup fun _ => inf_le_left))

variable (μ) in
/-- The region has an open neighbourhood of measure zero. -/
def Zero (Z : SigmaSublocale X) : Prop := ∃ U, Z ≤ openSub U ∧ ∀ n, Small μ n U

theorem Zero.null {Z : SigmaSublocale X} (h : Zero μ Z) : Null μ Z :=
  fun n => h.imp fun _ k => ⟨k.1, k.2 n⟩

end LowerValuation

open LowerValuation

/-- A region that is null on each part of bounded measure is null. -/
def NullGlues : Prop :=
  ∀ (X : Type) [SigmaFrame X] (μ : LowerValuation X) (E : Exhaustion μ) (Z : SigmaSublocale X),
    E.LocallyNull Z → Null μ Z

/-- A region that has a neighbourhood of measure zero on each part of bounded measure has a
neighbourhood of measure zero. -/
def ZeroGlues : Prop :=
  ∀ (X : Type) [SigmaFrame X] (μ : LowerValuation X) (E : Exhaustion μ) (Z : SigmaSublocale X),
    (∀ i, Zero μ (Z ⊓ openSub (E.part i))) → Zero μ Z

/-! ### Principles that are enough -/

/-- **Finite multiple choice.** For each sequence of inhabited sets there is a sequence of finite
inhabited subsets. -/
def FiniteMultipleChoice : Prop :=
  ∀ A : ℕ → Type, (∀ n, Nonempty (A n)) →
    ∃ T : ∀ n, A n → Prop, ∀ n, ∃ (a : A n) (l : List (A n)), ∀ b, T n b ↔ b ∈ a :: l

theorem finiteChoice_of_choice (cc : CountableChoice) : FiniteMultipleChoice := fun A hA =>
  (cc A hA).elim fun f => ⟨fun n b => b = f n, fun n => ⟨f n, [], fun b => by
    rw [List.mem_singleton]⟩⟩

/-- The meet of a finite set of opens. -/
theorem exists_meet {X : Type} [SigmaFrame X] {P : X → Prop} (inf : ∀ x y, P x → P y → P (x ⊓ y))
    (a : {x // P x}) (l : List {x // P x}) : ∃ x, P x ∧ (∀ b, b ∈ a :: l → x ≤ b.1) ∧
      ∀ z, (∀ b, b ∈ a :: l → z ≤ b.1) → z ≤ x := by
  induction l generalizing a with
  | nil =>
    refine ⟨a.1, a.2, fun b hb => ?_, fun z h => h a List.mem_cons_self⟩
    rw [List.mem_singleton.mp hb]
  | cons c l ih =>
    obtain ⟨x, hx, le, ge⟩ := ih c
    refine ⟨a.1 ⊓ x, inf _ _ a.2 hx, fun b hb => ?_, fun z h =>
      le_inf (h a List.mem_cons_self) (ge z fun b hb => h b (List.mem_cons_of_mem a hb))⟩
    rcases List.mem_cons.mp hb with e | hb
    · rw [e]; exact inf_le_left
    · exact inf_le_right.trans (le b hb)

/-- **Finite multiple choice glues null regions.** The finitely many candidates for each part are
met. -/
theorem nullGlues_of_finite (uc : UniqueChoice) (mc : FiniteMultipleChoice) : NullGlues := by
  intro X _ μ E Z h s
  let P (i : ℕ) (U : X) : Prop := Z ⊓ openSub (E.part i) ≤ openSub U ∧ Small μ (s + i + 1) U
  have inf (i : ℕ) (x y : X) (hx : P i x) (hy : P i y) : P i (x ⊓ y) :=
    ⟨by rw [openSub_inf]; exact le_inf hx.1 hy.1, fun k => hx.2 (μ.mono inf_le_left _ _ k)⟩
  obtain ⟨T, hT⟩ := mc (fun i => {U : X // P i U}) fun i =>
    (h i (s + i + 1)).elim fun U hU => ⟨⟨U, hU⟩⟩
  obtain ⟨W, hW⟩ := uc ℕ X (fun i x => P i x ∧ (∀ b, T i b → x ≤ b.1) ∧
      ∀ z, (∀ b, T i b → z ≤ b.1) → z ≤ x) fun i => by
    obtain ⟨a, l, hl⟩ := hT i
    obtain ⟨x, hx, le, ge⟩ := exists_meet (inf i) a l
    exact ⟨x, ⟨hx, fun b hb => le b ((hl b).mp hb), fun z k =>
        ge z fun b hb => k b ((hl b).mpr hb)⟩,
      fun y hy => le_antisymm (ge y fun b hb => hy.2.1 b ((hl b).mpr hb))
        (hy.2.2 x fun b hb => le b ((hl b).mp hb))⟩
  exact ⟨σSup W, E.le_openSub_σSup fun i => (hW i).1.1, small_σSup fun i => (hW i).1.2⟩

/-- **Multiple choice glues regions of measure zero.** All candidates for all parts are joined. -/
theorem zeroGlues_of_multipleChoice (uc : UniqueChoice) (mc : CountableMultipleChoice) :
    ZeroGlues := by
  intro X _ μ E Z h
  let A (i : ℕ) : Type := {U : X // Z ⊓ openSub (E.part i) ≤ openSub U ∧ ∀ n, Small μ n U}
  obtain ⟨T, hT, meets⟩ := mc A fun i => (h i).elim fun U hU => ⟨⟨U, hU⟩⟩
  let Join (T : (Σ n, A n) → Prop) (x : X) : Prop :=
    (∀ e, T e → e.2.1 ≤ x) ∧ ∀ z, (∀ e, T e → e.2.1 ≤ z) → x ≤ z
  have unique {T x z} (hx : Join T x) (hz : Join T z) : z = x :=
    le_antisymm (hz.2 _ hx.1) (hx.2 _ hz.1)
  have key : ∃ x, Join T x ∧ ∀ n, Small μ n x := by
    clear meets
    induction hT with
    | empty => exact ⟨⊥, ⟨fun _ => False.elim, fun _ _ => bot_le⟩, fun n h =>
        absurd ((bot_atMost 0).neg h) (by decide)⟩
    | single a => exact ⟨a.2.1, ⟨fun e he => by rw [he], fun z k => k a rfl⟩, a.2.2.2⟩
    | union T _ ih =>
      obtain ⟨f, hf⟩ := uc ℕ X (fun n x => Join (T n) x ∧ ∀ n, Small μ n x) fun n =>
        (ih n).imp fun x hx => ⟨hx, fun c hc => unique hx.1 hc.1⟩
      exact ⟨σSup f, ⟨fun e ⟨n, he⟩ => ((hf n).1.1 e he).trans (le_σSup f n), fun z k =>
        σSup_le _ _ fun n => (hf n).1.2 z fun e he => k e ⟨n, he⟩⟩,
        fun n => small_σSup fun i => (hf i).2 _⟩
  obtain ⟨x, hx, small⟩ := key
  refine ⟨x, ?_, small⟩
  have k := E.le_openSub_σSup (Z := Z) (W := fun _ => x) fun i =>
    (meets i).elim fun a ha => a.2.1.trans (openSub_mono (hx.1 _ ha))
  rwa [σSup_const] at k

/-! ### The principle that is needed -/

/-- A truth value as a number: one if `p` holds, and zero otherwise. -/
def LowerReal.ofProp (p : Prop) : LowerReal where
  lt n k := k < 0 ∨ p ∧ k < 2 ^ n
  down h le := h.imp (Int.lt_of_le_of_lt le) fun h => ⟨h.1, Int.lt_of_le_of_lt le h.2⟩
  scale {n k} := by
    rw [Int.pow_succ]
    exact or_congr ⟨fun h => by omega, fun h => by omega⟩
      (and_congr_right' ⟨fun h => by omega, fun h => by omega⟩)
  round {n k} h := by
    refine ⟨1, h.imp (fun h => by omega) fun h => ⟨h.1, ?_⟩⟩
    have := h.2
    rw [Int.pow_succ]; omega
  neg _ := .inl (by decide)

/-- The valuation given by a point. -/
def LowerValuation.atPoint {X : Type*} [SigmaFrame X] (q : X →σ Pred Unit) : LowerValuation X where
  toFun U := .ofProp (q U ())
  map_bot' h := by
    rw [SigmaFrameHom.map_bot] at h
    exact h.elim (by decide) fun h => h.1
  mono' h n k := Or.imp_right (And.imp_left (q.monotone h ()))
  modular' U V := by
    rw [SigmaFrameHom.map_sup, SigmaFrameHom.map_inf]
    apply le_antisymm
    · rintro n k ⟨m, i, j, hi, hj, e⟩
      rcases hi with hi | ⟨hu, hi⟩
      · rcases hj with hj | ⟨hv, hj⟩
        · exact ⟨m, i, j, .inl hi, .inl hj, e⟩
        · exact ⟨m, j, i, .inr ⟨.inr hv, hj⟩, .inl hi, by rwa [Int.add_comm]⟩
      · rcases hj with hj | ⟨hv, hj⟩
        · exact ⟨m, i, j, .inr ⟨.inl hu, hi⟩, .inl hj, e⟩
        · exact ⟨m, i, j, .inr ⟨.inl hu, hi⟩, .inr ⟨⟨hu, hv⟩, hj⟩, e⟩
    · rintro n k ⟨m, i, j, hi, hj, e⟩
      rcases hj with hj | ⟨⟨hu, hv⟩, hj⟩
      · rcases hi with hi | ⟨hu | hv, hi⟩
        · exact ⟨m, i, j, .inl hi, .inl hj, e⟩
        · exact ⟨m, i, j, .inr ⟨hu, hi⟩, .inl hj, e⟩
        · exact ⟨m, j, i, .inl hj, .inr ⟨hv, hi⟩, by rwa [Int.add_comm]⟩
      · exact ⟨m, i, j, hi.imp_right fun h => ⟨hu, h.2⟩, .inr ⟨hv, hj⟩, e⟩
  cont' f _ n k h := by
    rw [SigmaFrameHom.map_σSup] at h
    rcases h with h | ⟨⟨i, hi⟩, h⟩
    · exact ⟨0, .inl h⟩
    · exact ⟨i, .inr ⟨hi, h⟩⟩

theorem LowerValuation.atPoint_isUnit {X : Type*} [SigmaFrame X] (q : X →σ Pred Unit) :
    (atPoint q).IsUnit where
  atMost n k h := by
    rw [Int.pow_zero, Int.mul_one, Int.one_mul]
    exact h.elim (fun h => Int.lt_trans h (two_pow_pos n)) And.right
  atLeast n := .inr ⟨by rw [SigmaFrameHom.map_top]; trivial, by rw [Int.one_mul]; omega⟩

section Necessary
variable {E : Type}

/-- A subset of `E` as a point. -/
def Subsets.at (F : E → Prop) : Subsets E →σ Pred Unit where
  toFun S _ := S.1 F
  map_inf' _ _ := rfl
  map_top' := rfl
  map_bot' := rfl
  map_σSup' _ := rfl

/-- "Contains `e`". -/
def Subsets.has (e : E) : Subsets E := ⟨fun F => F e, .base ⟨e, rfl⟩⟩

/-- In copy `n` of the space of subsets of `Σ n, B n`, the sets that contain all of `B n`. -/
def region (B : ℕ → Type) : SigmaSublocale (ℕ → Subsets (Σ n, B n)) :=
  SigmaSublocale.sInf (Set.range fun e : Σ n, B n => openSub (onCopy e.1 (Subsets.has e)))

theorem region_le {B : ℕ → Type} (e : Σ n, B n) :
    region B ≤ openSub (onCopy e.1 (Subsets.has e)) := SigmaSublocale.sInf_le ⟨e, rfl⟩

/-- The set `B n` itself is a point of the region in copy `n`. -/
theorem mem_of_region_le {B : ℕ → Type} {W : ℕ → Subsets (Σ n, B n)}
    (h : region B ≤ openSub W) (n : ℕ) : (W n).1 fun e => e.1 = n := by
  let Y := kernel ((Subsets.at fun e : Σ n, B n => e.1 = n).comp (copy n))
  have le : Y ≤ region B := by
    apply SigmaSublocale.le_sInf
    rintro _ ⟨e, rfl⟩
    refine le_openSub_iff.mpr (funext fun _ => propext ⟨fun _ => ?_, fun _ => trivial⟩)
    change (onCopy e.1 (Subsets.has e) n).1 _
    unfold onCopy
    split
    · next h => exact h.symm
    · trivial
  exact (congrFun (le_openSub_iff.mp (le.trans h)) ()).mp trivial

variable (em : ∀ p : Prop, p ∨ ¬ p)
include em

/-- If a region with neighbourhoods of measure zero on the parts has one small neighbourhood, then
countable multiple choice holds. -/
theorem multipleChoice_of_small
    (h : ∀ (X : Type) [SigmaFrame X] (μ : LowerValuation X) (E : Exhaustion μ)
      (Z : SigmaSublocale X), (∀ i, Zero μ (Z ⊓ openSub (E.part i))) →
        ∃ U, Z ≤ openSub U ∧ Small μ 1 U) : CountableMultipleChoice := by
  intro A hA
  -- One copy for each `n`, with the empty set of measure one. In copy `n` the region consists of
  -- the sets that contain all of `A n`.
  let μ : LowerValuation (Subsets (Σ n, A n)) :=
    .atPoint (Subsets.at fun _ => False)
  have one : μ.IsUnit := atPoint_isUnit _
  let Z := region A
  have loc (N : ℕ) : Zero μ.copies (Z ⊓ openSub (one.exhaustion.part N)) := by
    have some : ∃ V : ℕ → Subsets (Σ n, A n), Z ≤ openSub V ∧
        ∀ n, n < N → ¬ (V n).1 fun _ => False := by
      induction N with
      | zero =>
        exact ⟨⊤, by rw [openSub_top]; exact le_top, fun n h => absurd h (Nat.not_lt_zero n)⟩
      | succ N ih =>
        obtain ⟨V, hV, no⟩ := ih
        obtain ⟨a⟩ := hA N
        refine ⟨V ⊓ onCopy N (Subsets.has ⟨N, a⟩), ?_, fun n hn k => ?_⟩
        · rw [openSub_inf]; exact le_inf hV (region_le ⟨N, a⟩)
        · rcases Nat.lt_or_ge n N with lt | ge
          · exact no n lt k.1
          · obtain rfl := Nat.le_antisymm (Nat.le_of_lt_succ hn) ge
            have k := k.2
            rw [onCopy_self] at k
            exact k
    obtain ⟨V, hV, no⟩ := some
    refine ⟨V ⊓ cutAt N ⊤, by rw [openSub_inf]; exact inf_le_inf_right _ hV, fun s ⟨M, lt⟩ => ?_⟩
    have k := sumTo_atMost (p := 0) (c := 0) (fun n _ => ?_) _ _ lt
    · rw [Int.mul_zero, Int.zero_mul] at k
      exact absurd k (by decide)
    · intro s k hk
      rw [Int.pow_zero, Int.mul_one, Int.zero_mul]
      refine hk.resolve_right fun hk => ?_
      rcases Nat.lt_or_ge n N with lt | ge
      · exact no n lt hk.1.1
      · have k := hk.1.2
        rw [cutAt_of_ge ge] at k
        exact k
  obtain ⟨W, hW, small⟩ := h _ _ one.exhaustion Z loc
  have none (n : ℕ) : ¬ (W n).1 fun _ => False := fun k =>
    small (le_copies W n _ _ (.inr ⟨k, by decide⟩))
  refine ⟨_, .union _ fun n => Contains.pivotal em (W n).2, fun n => ?_⟩
  obtain ⟨l, hl, hl'⟩ := (Contains.finite (W n).2).2 _ (mem_of_region_le hW n)
  obtain ⟨⟨m, a⟩, he, p⟩ := exists_pivotal em (W n).2 (none n) l hl'
  obtain rfl : m = n := hl _ he
  exact ⟨a, m, p⟩

/-- **Gluing null regions needs multiple choice.** -/
theorem multipleChoice_of_nullGlues (h : NullGlues) : CountableMultipleChoice :=
  multipleChoice_of_small em fun X _ μ E Z k => h X μ E Z (fun i => (k i).null) 1

/-- **The price of gluing regions of measure zero.** With excluded middle and unique choice, but no
other form of choice, it is countable multiple choice. -/
theorem zeroGlues_iff (uc : UniqueChoice) : ZeroGlues ↔ CountableMultipleChoice :=
  ⟨fun h => multipleChoice_of_small em fun X _ μ E Z k => (h X μ E Z k).null 1,
    zeroGlues_of_multipleChoice uc⟩

end Necessary
end Constructive
