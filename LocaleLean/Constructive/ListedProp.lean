/-
Copyright (c) 2026 LocaleLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LocaleLean contributors
-/
import LocaleLean.Constructive.ListedSpace

/-! # Listed propositions, and Kripke's schema without countable choice

A proposition is *listed* if it can be generated from truth and falsity by countable joins and
finite meets (`ListedProp`). With countable choice these are the semidecidable propositions
(`listedProp_iff_semidecidable`). Without it they are the better notion, since they are always
closed under countable joins.

The one-point space is fitted if every proposition is listed. For the converse countable multiple
choice is enough (`isFitted_truth_iff_allListed`), the principle that also governs joins in
quotients.
The file `LineModel.lean` shows why some choice is needed.
-/

open SigmaCompleteLattice SigmaSublocale

namespace Constructive
open CoinOpen

/-- The proposition is generated from truth and falsity by countable joins and finite meets. -/
def ListedProp (p : Prop) : Prop := Gen (Y := Truth) (fun _ => False) p

namespace ListedProp
variable {p q : Prop}

theorem congr (h : ListedProp p) (e : q ↔ p) : ListedProp q := by rwa [propext e]

theorem of_true (h : p) : ListedProp p :=
  congr (p := True) Gen.top ⟨fun _ => trivial, fun _ => h⟩

theorem of_false (h : ¬ p) : ListedProp p := congr (p := False) Gen.bot ⟨h, False.elim⟩

theorem of_dec (h : p ∨ ¬ p) : ListedProp p := h.elim of_true of_false

theorem and (h : ListedProp p) (k : ListedProp q) : ListedProp (p ∧ q) := Gen.inf h k

theorem or (h : ListedProp p) (k : ListedProp q) : ListedProp (p ∨ q) := Gen.sup h k

theorem exists_nat {p : ℕ → Prop} (h : ∀ n, ListedProp (p n)) : ListedProp (∃ n, p n) :=
  Gen.σSup (Y := Truth) p h

theorem exists_int {p : ℤ → Prop} (h : ∀ n, ListedProp (p n)) : ListedProp (∃ n, p n) :=
  (exists_nat fun a => exists_nat fun b => h ((a : ℤ) - b)).congr
    ⟨fun ⟨n, hn⟩ => by
      cases n with
      | ofNat a => exact ⟨a, 0, by rwa [Int.natCast_zero, Int.sub_zero]⟩
      | negSucc a =>
        have e : ((0 : ℕ) : ℤ) - ((a + 1 : ℕ) : ℤ) = Int.negSucc a := by omega
        exact ⟨0, a + 1, by rwa [e]⟩,
      fun ⟨_, _, h⟩ => ⟨_, h⟩⟩

theorem forall_mem {E : Type} {p : E → Prop} (h : ∀ e, ListedProp (p e)) (l : List E) :
    ListedProp (∀ e ∈ l, p e) := by
  induction l with
  | nil => exact of_true fun _ h => absurd h List.not_mem_nil
  | cons a l ih =>
    refine ((h a).and ih).congr ⟨fun k => ⟨k a List.mem_cons_self, fun e he =>
      k e (List.mem_cons_of_mem a he)⟩, fun k e he => ?_⟩
    rcases List.mem_cons.mp he with rfl | he
    exacts [k.1, k.2 e he]

/-- Joins over a hereditarily countable set are listed too. -/
theorem exists_mem {E : Type} {T : E → Prop} (hT : HereditarilyCountable T) {p : E → Prop}
    (h : ∀ e, ListedProp (p e)) : ListedProp (∃ e, T e ∧ p e) := by
  induction hT with
  | empty => exact of_false fun ⟨_, h, _⟩ => h
  | single a => exact (h a).congr ⟨fun ⟨_, e, k⟩ => e ▸ k, fun k => ⟨a, rfl, k⟩⟩
  | union T _ ih =>
    exact (exists_nat ih).congr ⟨fun ⟨e, ⟨n, k⟩, l⟩ => ⟨n, e, k, l⟩,
      fun ⟨n, e, k, l⟩ => ⟨e, ⟨n, k⟩, l⟩⟩

theorem regular (h : ListedProp p) : Regular (X := Truth) p := by
  change Gen (Y := Truth) _ _ at h
  induction h with
  | base h => exact h.elim
  | top => exact .top
  | bot => exact .bot
  | inf _ _ ih ih' => exact ih.inf ih'
  | σSup _ _ ih => exact .σSup ih

/-- A listed proposition is decided by LPO and unique choice. -/
theorem dec (uc : UniqueChoice) (lpo : LPO) (h : ListedProp p) : p ∨ ¬ p := by
  change Gen (Y := Truth) _ _ at h
  induction h with
  | base h => exact h.elim
  | top => exact .inl trivial
  | bot => exact .inr id
  | inf _ _ ih ih' =>
    rcases ih with h | h
    · rcases ih' with k | k
      exacts [.inl ⟨h, k⟩, .inr fun l => k l.2]
    · exact .inr fun l => h l.1
  | σSup f _ ih =>
    let R (n : ℕ) (b : Bool) : Prop := b = true ∧ f n ∨ b = false ∧ ¬ f n
    obtain ⟨α, hα⟩ := uc ℕ Bool R fun n => by
      rcases ih n with h | h
      · refine ⟨true, .inl ⟨rfl, h⟩, fun c hc => ?_⟩
        rcases hc with hc | hc
        exacts [hc.1, (hc.2 h).elim]
      · refine ⟨false, .inr ⟨rfl, h⟩, fun c hc => ?_⟩
        rcases hc with hc | hc
        exacts [(h hc.2).elim, hc.1]
    rcases lpo α with ⟨n, hn⟩ | none
    · refine .inl ⟨n, ?_⟩
      rcases hα n with h | h
      exacts [h.2, absurd (h.1.symm.trans hn) Bool.false_ne_true]
    · refine .inr fun ⟨n, hn⟩ => ?_
      rcases hα n with h | h
      exacts [Bool.false_ne_true ((none n).symm.trans h.1), h.2 hn]

end ListedProp

theorem Semidecidable.listed {p : Prop} (h : Semidecidable p) : ListedProp p := by
  obtain ⟨α, hα⟩ := h
  refine (ListedProp.exists_nat (p := fun n => α n = true) fun n => .of_dec ?_).congr hα
  cases α n with
  | true => exact .inl rfl
  | false => exact .inr Bool.false_ne_true

theorem semidecidable_and {p q : Prop} (h : Semidecidable p) (k : Semidecidable q) :
    Semidecidable (p ∧ q) := by
  obtain ⟨α, hα⟩ := h
  obtain ⟨β, hβ⟩ := k
  refine ⟨fun n => found α n && found β n, fun ⟨hp, hq⟩ => ?_, fun ⟨n, hn⟩ => ?_⟩
  · obtain ⟨m, hm⟩ := hα.mp hp
    obtain ⟨n, hn⟩ := hβ.mp hq
    exact ⟨m + n + 1, by
      change (found α (m + n + 1) && found β (m + n + 1)) = true
      rw [found_iff.mpr ⟨m, by omega, hm⟩, found_iff.mpr ⟨n, by omega, hn⟩]; rfl⟩
  · change (found α n && found β n) = true at hn
    cases ha : found α n with
    | false => rw [ha] at hn; exact absurd hn Bool.false_ne_true
    | true =>
      rw [ha] at hn
      exact ⟨hα.mpr ((found_iff.mp ha).imp fun _ => And.right),
        hβ.mpr ((found_iff.mp hn).imp fun _ => And.right)⟩

/-- With countable choice, listed means semidecidable. -/
theorem listedProp_iff_semidecidable (cc : CountableChoice) {p : Prop} :
    ListedProp p ↔ Semidecidable p := by
  refine ⟨fun h => ?_, Semidecidable.listed⟩
  change Gen (Y := Truth) _ _ at h
  induction h with
  | base h => exact h.elim
  | top => exact semidecidable_of_dec (.inl trivial)
  | bot => exact semidecidable_of_dec (.inr id)
  | inf _ _ ih ih' => exact semidecidable_and ih ih'
  | σSup f _ ih => exact semidecidable_exists cc ih

/-! ### Kripke's schema for listed propositions -/

/-- Every proposition is listed. -/
def AllListed : Prop := ∀ p : Prop, ListedProp p

theorem allListed_iff_kripke (cc : CountableChoice) : AllListed ↔ KripkeSchema :=
  forall_congr' fun _ => listedProp_iff_semidecidable cc

/-- With unique choice, excluded middle is LPO together with "every proposition is listed". -/
theorem em_iff_lpo_and_allListed (uc : UniqueChoice) :
    (∀ p : Prop, p ∨ ¬ p) ↔ LPO ∧ AllListed :=
  ⟨fun em => ⟨lpo_of_partialBounded (partialBounded_of_em em), fun p => .of_dec (em p)⟩,
    fun ⟨lpo, all⟩ p => (all p).dec uc lpo⟩

/-- **With countable multiple choice, regular propositions are listed.** -/
theorem listedProp_iff_regular (mc : CountableMultipleChoice) {p : Prop} :
    ListedProp p ↔ Regular (X := Truth) p := by
  refine ⟨ListedProp.regular, fun h => ?_⟩
  have key (x : Truth) (k : Joins (fun V : Truth => WellInside V p) x) :
      ∃ s, ListedProp s ∧ (((x : Prop)) → s) ∧ (s → p) := by
    induction k with
    | base k =>
      obtain ⟨W, d, c⟩ := k
      rcases Truth.of_eq_top c with hW | hp
      · exact ⟨False, .of_false id, fun hx => Truth.not_of_eq_bot d ⟨hx, hW⟩, False.elim⟩
      · exact ⟨True, .of_true trivial, fun _ => trivial, fun _ => hp⟩
    | join f _ le ih =>
      obtain ⟨T, hT, meets⟩ := mc
        (fun n => {s : Prop // ListedProp s ∧ (((f n : Prop)) → s) ∧ (s → p)}) fun n =>
          (ih n).elim fun s hs => ⟨⟨s, hs⟩⟩
      refine ⟨∃ e, T e ∧ e.2.1, .exists_mem hT fun e => e.2.2.1, fun hx => ?_,
        fun ⟨e, _, h⟩ => e.2.2.2.2 h⟩
      obtain ⟨n, hn⟩ := le hx
      obtain ⟨s, hs⟩ := meets n
      exact ⟨_, hs, s.2.2.1 hn⟩
  obtain ⟨s, hs, h1, h2⟩ := key p h
  exact hs.congr ⟨h1, h2⟩

/-- If every proposition is listed then the one-point space is fitted. This uses no choice. -/
theorem AllListed.isFitted_truth (h : AllListed) : IsFitted Truth :=
  isFitted_iff.mpr fun p => (h p).regular.fittedAt

/-- **The one-point space is fitted exactly when every proposition is listed**, given countable
multiple choice. -/
theorem isFitted_truth_iff_allListed (mc : CountableMultipleChoice) :
    IsFitted Truth ↔ AllListed :=
  (isFitted_iff_regular normal_truth).trans
    (forall_congr' fun _ => (listedProp_iff_regular mc).symm)

/-! ### Membership in listed opens -/

theorem length_of_mem_words {n : ℕ} : ∀ {w : List Bool}, w ∈ words n → w.length = n := by
  induction n with
  | zero => exact fun h => by rw [List.mem_singleton.mp h]; rfl
  | succ n ih =>
    intro w h
    rcases List.mem_append.mp h with h | h <;> obtain ⟨v, hv, rfl⟩ := List.mem_map.mp h <;>
      exact congrArg Nat.succ (ih hv)

theorem cover_of_depth {A : List Bool → Prop} {n : ℕ} : ∀ {w : List Bool},
    (∀ u : List Bool, u.length = n → A (w ++ u)) → Cover A w := by
  induction n with
  | zero => exact fun {w} h => .base (by have k := h [] rfl; rwa [List.append_nil] at k)
  | succ n ih =>
    exact fun {w} h => .glue fun b => ih fun u hu => by
      rw [List.append_assoc]; exact h (b :: u) (congrArg Nat.succ hu)

/-- **Whether a word belongs to a listed open is a listed proposition.** -/
theorem listed_mem {U : CoinOpen} (h : Gen (fun U => ∃ w, cylinder w = U) U) :
    ∀ w, ListedProp (U.mem w) := by
  induction h with
  | base h =>
    obtain ⟨v, rfl⟩ := h
    exact fun w => (ListedProp.of_dec (Decidable.em (v <+: w))).congr
      ⟨fun h => h.2.1, fun h => ⟨trivial, h, trivial⟩⟩
  | top => exact fun _ => .of_true trivial
  | bot => exact fun _ => .of_false id
  | inf _ _ ih ih' => exact fun w => (ih w).and (ih' w)
  | σSup f _ ih =>
    intro w
    refine (ListedProp.exists_nat fun n => ListedProp.forall_mem
      (fun u => ListedProp.exists_nat fun i => ih i (w ++ u)) (words n)).congr ⟨fun h => ?_, ?_⟩
    · obtain ⟨n, hn⟩ := Cover.depth (fun v u h => h.imp fun i => (f i).append u) h
      exact ⟨n, fun u hu => hn u (length_of_mem_words hu)⟩
    · exact fun ⟨n, hn⟩ => cover_of_depth fun u hu => hn u (mem_words hu)

theorem listed_many {A : List Bool → Prop} (h : ∀ v, ListedProp (A v)) :
    ∀ n k, ListedProp (Many A n k) := by
  intro n
  induction n generalizing A with
  | zero =>
    exact fun k => (ListedProp.of_dec (Decidable.em (k ≤ 0))).or
      ((ListedProp.of_dec (Decidable.em (k ≤ 1))).and (h []))
  | succ n ih =>
    exact fun k => .exists_int fun i => .exists_int fun j =>
      (ListedProp.of_dec (Decidable.em (k ≤ i + j))).and
        ((ih (fun v => h (false :: v)) i).and (ih (fun v => h (true :: v)) j))

/-- Whether a fraction is below the measure of a listed open is a listed proposition. -/
theorem listed_fair_lt {U : CoinOpen} (h : Gen (fun U => ∃ w, cylinder w = U) U) (n : ℕ)
    (k : ℤ) : ListedProp ((fair U).lt n k) :=
  .exists_nat fun m => .exists_int fun c =>
    (ListedProp.of_dec (Decidable.em (k * 2 ^ m < c))).and (listed_many (listed_mem h) _ c)

end Constructive
