/-
Copyright (c) 2026 LocaleLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LocaleLean contributors
-/
import LocaleLean.Constructive.ListedOpen
import LocaleLean.Constructive.QuotientJoins
import LocaleLean.Constructive.Regular

/-! # Fittedness of a point is Kripke's schema

Is a space with a single point fitted? Its opens are the propositions, and a proposition `V` is
well inside `p` when `¬ V` or `p` holds. So `p` is regular when it can be reached by countable
joins from such propositions. With countable choice this means that `p` is *semidecidable*: some
search succeeds exactly when `p` is true. Thus the point is fitted exactly when every proposition
is semidecidable, which is *Kripke's schema* (`isFitted_truth_iff_kripke`).

The same holds for the space of coin sequences (`isFitted_coin_iff_kripke`), and each fitted space
that has a point and an open for each proposition gives the schema
(`isFitted_truth_of_point`).

Kripke's schema is not a weak form of excluded middle in the way LPO is. The two complement each
other: together they are excluded middle (`em_iff_lpo_and_kripke`).
-/

open SigmaCompleteLattice SigmaSublocale

namespace Constructive
open CoinOpen

/-! ### Kripke's schema -/

/-- Some search succeeds exactly when `p` is true. -/
def Semidecidable (p : Prop) : Prop := ∃ α : ℕ → Bool, p ↔ ∃ n, α n = true

/-- **Kripke's schema**: every proposition is semidecidable. -/
def KripkeSchema : Prop := ∀ p : Prop, Semidecidable p

theorem semidecidable_of_dec {p : Prop} (h : p ∨ ¬ p) : Semidecidable p := by
  rcases h with h | h
  · exact ⟨fun _ => true, fun _ => ⟨0, rfl⟩, fun _ => h⟩
  · exact ⟨fun _ => false, fun k => (h k).elim, fun ⟨_, k⟩ => absurd k Bool.false_ne_true⟩

/-- **Excluded middle is LPO together with Kripke's schema.** -/
theorem em_iff_lpo_and_kripke : (∀ p : Prop, p ∨ ¬ p) ↔ LPO ∧ KripkeSchema := by
  constructor
  · exact fun em => ⟨lpo_of_partialBounded (partialBounded_of_em em),
      fun p => semidecidable_of_dec (em p)⟩
  · rintro ⟨lpo, ks⟩ p
    obtain ⟨α, hα⟩ := ks p
    rcases lpo α with h | h
    · exact .inl (hα.mpr h)
    · exact .inr fun hp => (hα.mp hp).elim fun n hn =>
        Bool.false_ne_true ((h n).symm.trans hn)

/-- With countable choice, a sequence of semidecidable propositions can be searched at once. -/
theorem semidecidable_exists (cc : CountableChoice) {p : ℕ → Prop}
    (h : ∀ n, Semidecidable (p n)) : Semidecidable (∃ n, p n) := by
  obtain ⟨f⟩ := cc (fun n => {α : ℕ → Bool // p n ↔ ∃ m, α m = true}) fun n =>
    (h n).elim fun α hα => ⟨⟨α, hα⟩⟩
  refine ⟨fun k => found (fun i => found (fun j => (f i).1 j) k) k, ?_⟩
  constructor
  · rintro ⟨n, hn⟩
    obtain ⟨m, hm⟩ := (f n).2.mp hn
    exact ⟨n + m + 1, found_iff.mpr ⟨n, by omega, found_iff.mpr ⟨m, by omega, hm⟩⟩⟩
  · rintro ⟨k, hk⟩
    obtain ⟨n, _, hn⟩ := found_iff.mp hk
    obtain ⟨m, _, hm⟩ := found_iff.mp hn
    exact ⟨n, (f n).2.mpr ⟨m, hm⟩⟩

/-! ### The point -/

theorem Truth.regular_of_dec {p : Truth} (h : (p : Prop) ∨ ¬ p) : Regular p :=
  .of_compl (W := (¬ p : Prop)) (Truth.eq_bot fun k => k.2 k.1) (Truth.eq_top h.symm)

theorem Semidecidable.regular {p : Prop} (h : Semidecidable p) : Regular (X := Truth) p := by
  obtain ⟨α, hα⟩ := h
  let f : ℕ → Truth := fun n => (α n = true : Prop)
  rw [show p = σSup f from propext hα]
  refine Regular.σSup fun n => Truth.regular_of_dec ?_
  change (α n = true) ∨ ¬ (α n = true)
  cases α n with
  | true => exact .inl rfl
  | false => exact .inr Bool.false_ne_true

/-- **With countable choice, regular propositions are semidecidable.** -/
theorem semidecidable_iff_regular (cc : CountableChoice) {p : Prop} :
    Semidecidable p ↔ Regular (X := Truth) p := by
  refine ⟨Semidecidable.regular, fun h => ?_⟩
  -- Between a proposition reached from below `p` and `p` there is a semidecidable one.
  have key (x : Truth) (k : Joins (fun V : Truth => WellInside V p) x) :
      ∃ s, Semidecidable s ∧ (((x : Prop)) → s) ∧ (s → p) := by
    induction k with
    | base k =>
      obtain ⟨W, d, c⟩ := k
      rcases Truth.of_eq_top c with hW | hp
      · exact ⟨False, semidecidable_of_dec (.inr id),
          fun hx => Truth.not_of_eq_bot d ⟨hx, hW⟩, False.elim⟩
      · exact ⟨True, semidecidable_of_dec (.inl trivial), fun _ => trivial, fun _ => hp⟩
    | join f _ le ih =>
      obtain ⟨g⟩ := cc (fun n => {α : ℕ → Bool //
          (((f n : Prop)) → ∃ m, α m = true) ∧ ((∃ m, α m = true) → p)}) fun n => by
        obtain ⟨s, ⟨α, hα⟩, h1, h2⟩ := ih n
        exact ⟨⟨α, fun h => hα.mp (h1 h), fun h => h2 (hα.mpr h)⟩⟩
      refine ⟨∃ n m, (g n).1 m = true, semidecidable_exists cc fun n => ⟨(g n).1, Iff.rfl⟩,
        fun hx => ?_, fun ⟨n, h⟩ => (g n).2.2 h⟩
      obtain ⟨n, hn⟩ := le hx
      exact ⟨n, (g n).2.1 hn⟩
  obtain ⟨s, hs, h1, h2⟩ := key p h
  rwa [show p = s from propext ⟨h1, h2⟩]

theorem normal_truth : Normal Truth := fun W U h => by
  rcases Truth.of_eq_top h with hW | hU
  · exact ⟨⊥, .bot U, Truth.eq_top (.inl hW)⟩
  · exact ⟨⊤, ⟨⊥, top_inf_eq _, Truth.eq_top (.inr hU)⟩, sup_top_eq _⟩

/-- **The one-point space is fitted exactly when Kripke's schema holds.** -/
theorem isFitted_truth_iff_kripke (cc : CountableChoice) : IsFitted Truth ↔ KripkeSchema :=
  (isFitted_iff_regular normal_truth).trans
    (forall_congr' fun _ => (semidecidable_iff_regular cc).symm)

/-- A fitted space with a point, and with an open for each proposition, makes the one-point
space fitted. -/
theorem isFitted_truth_of_point {X : Type*} [SigmaFrame X] (fit : IsFitted X) (q : PointOf X)
    (const : Prop → X) (h : ∀ p, q (const p) = p) : IsFitted Truth :=
  isFitted_of_surjective fit q fun p => ⟨const p, h p⟩

/-! ### Coin sequences -/

/-- The whole space if `p` holds. -/
def constOpen : Truth →σ CoinOpen where
  toFun p := ⟨fun _ => p, fun _ h => h, fun h => h true⟩
  map_inf' _ _ := rfl
  map_top' := rfl
  map_bot' := rfl
  map_σSup' f := le_antisymm (fun _ h => .base h) fun _ h =>
    Cover.le (U := ⟨fun _ => ∃ n, f n, fun _ h => h, fun h => h true⟩) (fun _ h => h) h

/-- The point where all coins are tails. -/
def tails : PointOf CoinOpen where
  toFun U := ∃ n, U.mem (List.replicate n false)
  map_inf' U V := by
    refine propext ⟨fun ⟨n, h⟩ => ⟨⟨n, h.1⟩, ⟨n, h.2⟩⟩, fun ⟨⟨m, h⟩, ⟨n, k⟩⟩ => ⟨m + n, ?_, ?_⟩⟩
    · rw [← List.replicate_append_replicate]; exact U.append _ h
    · rw [Nat.add_comm, ← List.replicate_append_replicate]; exact V.append _ k
  map_top' := Truth.eq_top ⟨0, trivial⟩
  map_bot' := Truth.eq_bot fun ⟨_, h⟩ => h
  map_σSup' f := by
    refine propext ⟨fun ⟨n, h⟩ => ?_, fun ⟨i, n, h⟩ => ⟨n, .base ⟨i, h⟩⟩⟩
    have key (w : List Bool) (k : Cover (fun w => ∃ i, (f i).mem w) w) :
        ∀ n, w = List.replicate n false → ∃ i n, (f i).mem (List.replicate n false) := by
      induction k with
      | base k => exact fun n e => k.imp fun i k => ⟨n, e ▸ k⟩
      | glue _ ih => exact fun n e => ih false (n + 1) (by rw [e, List.replicate_succ'])
    exact key _ h n rfl

theorem tails_constOpen (p : Truth) : tails (constOpen p) = p :=
  propext ⟨fun ⟨_, h⟩ => h, fun h => ⟨0, h⟩⟩

theorem cylinder_compl (w : List Bool) :
    ∃ W, Gen (fun U => ∃ w, cylinder w = U) W ∧ cylinder w ⊓ W = ⊥ ∧ W ⊔ cylinder w = ⊤ := by
  -- Add the coins of the word one at a time.
  have key (u : List Bool) : ∀ w,
      (∃ W, Gen (fun U => ∃ w, cylinder w = U) W ∧ cylinder w ⊓ W = ⊥ ∧ W ⊔ cylinder w = ⊤) →
      ∃ W, Gen (fun U => ∃ w, cylinder w = U) W ∧ cylinder (w ++ u) ⊓ W = ⊥ ∧
        W ⊔ cylinder (w ++ u) = ⊤ := by
    induction u with
    | nil => exact fun w h => by rwa [List.append_nil]
    | cons b u ih =>
      rintro w ⟨W, gen, d, c⟩
      rw [show w ++ b :: u = w ++ [b] ++ u by rw [List.append_assoc]; rfl]
      refine ih _ ⟨W ⊔ cylinder (w ++ [!b]), gen.sup (.base ⟨_, rfl⟩), le_bot_iff.mp ?_,
        top_unique ?_⟩
      · rw [SigmaFrame.inf_sup_left]
        refine sup_le ((inf_le_inf_right W (cylinder_append_le w [b])).trans d.le) ?_
        cases b with
        | false => exact cylinder_disjoint w
        | true => rw [inf_comm]; exact cylinder_disjoint w
      · rw [sup_assoc, ← c]
        refine sup_le_sup_left ((cylinder_le w).trans ?_) W
        cases b with
        | false => exact (sup_comm _ _).le
        | true => exact le_rfl
  exact key w [] ⟨⊥, .bot, inf_bot_eq _, by rw [cylinder_nil, sup_top_eq]⟩

theorem regular_cylinder (w : List Bool) : Regular (cylinder w) :=
  (cylinder_compl w).elim fun _ h => .of_compl h.2.1 h.2.2

/-- The open is regular if membership of each word is. -/
theorem CoinOpen.regular {U : CoinOpen} (h : ∀ w, Regular (X := Truth) (U.mem w)) : Regular U := by
  rw [eq_σSup_piece U]
  refine .σSup fun n => ?_
  have e : piece (U.mem (word n)) (word n) ⊤ = constOpen (U.mem (word n)) ⊓ cylinder (word n) :=
    le_antisymm (fun _ h => ⟨h.1, trivial, h.2⟩) fun _ h => ⟨h.1, h.2.2⟩
  rw [e]
  exact ((h _).map constOpen).inf (regular_cylinder _)

/-- **Listed opens are regular.** So the space of coins is fitted at each of them. -/
theorem Listed.regular {U : CoinOpen} (h : Listed U) : Regular U := by
  obtain ⟨α, hα⟩ := h
  exact CoinOpen.regular fun w => Semidecidable.regular ⟨fun n => α n w, hα w⟩

/-- The space of coins is fitted exactly when the one-point space is. -/
theorem isFitted_coin_iff : IsFitted CoinOpen ↔ IsFitted Truth := by
  constructor
  · exact fun h => isFitted_truth_of_point h tails (fun p => constOpen p) tails_constOpen
  · intro h
    have r := (isFitted_iff_regular normal_truth).mp h
    exact isFitted_iff.mpr fun U => (CoinOpen.regular fun w => r _).fittedAt

/-- **The space of coins is fitted exactly when Kripke's schema holds.** -/
theorem isFitted_coin_iff_kripke (cc : CountableChoice) : IsFitted CoinOpen ↔ KripkeSchema :=
  isFitted_coin_iff.trans (isFitted_truth_iff_kripke cc)

/-- If the space of coins is fitted, then LPO already gives excluded middle. -/
theorem em_of_isFitted_coin (cc : CountableChoice) (fit : IsFitted CoinOpen) (lpo : LPO) :
    ∀ p : Prop, p ∨ ¬ p :=
  em_iff_lpo_and_kripke.mpr ⟨lpo, (isFitted_coin_iff_kripke cc).mp fit⟩

/-- Kripke's schema makes the space of coins fitted, without countable choice. -/
theorem KripkeSchema.isFitted_coin (ks : KripkeSchema) : IsFitted CoinOpen :=
  isFitted_iff.mpr fun _ => (CoinOpen.regular fun _ => (ks _).regular).fittedAt

end Constructive
