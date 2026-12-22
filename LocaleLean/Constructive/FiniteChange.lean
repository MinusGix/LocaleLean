/-
Copyright (c) 2026 LocaleLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LocaleLean contributors
-/
import LocaleLean.Constructive.AnyBias

/-! # Changing finitely many coins

If finitely many coins are changed, in any way that depends on finitely many coins, then near each
sequence this is the same as flipping finitely many coins. So a region that is stable under flips is
sent into itself by all such changes (`le_pullback_of_change`). In particular it is stable under
exchanges of neighbours (`stable_swaps_of_flips`).

Flips do not keep the law of biased coins, but exchanges do. So Kolmogorov's law for biased coins
follows from the law of Hewitt and Savage (`biased_tail_zero_one`, `block_tail_zero_one`).
-/

open SigmaCompleteLattice SigmaSublocale

namespace Constructive
open CoinOpen LowerValuation

/-- Two opens are identified if their parts in all cylinders of words of length `N` are. This holds
for each family `c` of opens that splits like the cylinders. -/
theorem rel_of_cylinders {X : Type*} [SigmaFrame X] {Z : SigmaSublocale X} {c : List Bool → X}
    (nil : ⊤ ≤ c []) (split : ∀ w, c w = c (w ++ [false]) ⊔ c (w ++ [true])) {A B : X} {N : ℕ}
    (h : ∀ w : List Bool, w.length = N → Z.rel (A ⊓ c w) (B ⊓ c w)) : Z.rel A B := by
  have all (j : ℕ) : ∀ n, n + j = N → ∀ w : List Bool, w.length = n →
      Z.rel (A ⊓ c w) (B ⊓ c w) := by
    induction j with
    | zero => exact fun n e w hw => h w (hw.trans e)
    | succ j ih =>
      intro n e w hw
      have k (b : Bool) := ih (n + 1) (by omega) (w ++ [b]) (by rw [List.length_append, hw]; rfl)
      rw [split, inf_sup_left, inf_sup_left]
      exact Z.sup_congr (k false) (k true)
  have k := all N 0 (Nat.zero_add N) [] rfl
  rwa [top_le_iff.mp nil, inf_top_eq, inf_top_eq] at k

theorem cylinder_split (w : List Bool) :
    cylinder w = cylinder (w ++ [false]) ⊔ cylinder (w ++ [true]) := by
  refine le_antisymm (cylinder_le w) (sup_le ?_ ?_)
  all_goals
    rintro v ⟨_, ⟨u, rfl⟩, _⟩
    exact ⟨trivial, ⟨_, (List.append_assoc _ _ _).symm⟩, trivial⟩

/-- **Stability is local.** If a map agrees with some flip on each cylinder of words of length `N`,
then it sends a region that is stable under flips into itself. -/
theorem le_pullback_of_local {Z : SigmaSublocale CoinOpen} (st : Stable flips Z)
    (φ : CoinOpen →σ CoinOpen) (N : ℕ) (loc : ∀ w : List Bool, w.length = N →
      ∃ s, ∀ U, φ U ⊓ cylinder w = flips s U ⊓ cylinder w) : Z ≤ pullback φ Z := by
  refine le_pullback_of_forall _ _ _ fun U V h => rel_of_cylinders (c := cylinder) (N := N)
    (fun v _ => ⟨trivial, ⟨v, rfl⟩, trivial⟩) cylinder_split fun w hw => ?_
  obtain ⟨s, hs⟩ := loc w hw
  rw [hs, hs]
  exact Z.inf_congr (st s _ _ (pullback_of_rel (flips s) h)) (Z.refl _)

theorem exists_flip_eq : ∀ x y : List Bool, x.length = y.length →
    ∃ s : List Bool, s.length = x.length ∧ flip s x = y
  | [], [], _ => ⟨[], rfl, rfl⟩
  | b :: x, c :: y, h => by
    obtain ⟨s, l, e⟩ := exists_flip_eq x y (Nat.succ.inj h)
    refine ⟨xor c b :: s, congrArg Nat.succ l, ?_⟩
    rw [flip, e]
    cases b <;> cases c <;> rfl

namespace Code
variable {c : Code} {n : ℕ}

/-- A map that keeps all coins from place `n` on is a flip on each cylinder of long words. -/
theorem local_flip (keep : ∀ i v, n ≤ i → i < v.length → c.letter i v = v.getD i false)
    {w : List Bool} (hw : w.length = n + c.need n) :
    ∃ s, ∀ U, c.hom U ⊓ cylinder w = flips s U ⊓ cylinder w := by
  have fitw : c.Enough n w.length := (enough_need n).mono (Nat.le_refl _) (by omega)
  have lw : (w.take n).length = n := List.length_take_of_le (by omega)
  obtain ⟨s, ls, hs⟩ := exists_flip_eq (w.take n) (c.out n w) (lw.trans (length_out _ _).symm)
  rw [lw] at ls
  -- how the flip acts on a longer word
  have act (u : List Bool) : flip s (w ++ u) = c.out n w ++ (w ++ u).drop n := by
    conv_lhs => rw [← List.take_append_drop n (w ++ u)]
    rw [List.take_append_of_le_length (by omega), flip_append, hs, lw,
      List.drop_of_length_le (Nat.le_of_eq ls)]
    rfl
  have same {m : ℕ} (u : List Bool) (hm : m ≤ (w ++ u).length) :
      c.out m (w ++ u) = (flip s (w ++ u)).take m := by
    have lf : (flip s (w ++ u)).length = (w ++ u).length := by
      rw [act, List.length_append, length_out, List.length_drop, List.length_append]
      omega
    have k := eq_of_letters (w := c.out m (w ++ u)) (w' := flip s (w ++ u))
      (by rwa [length_out, lf]) fun i hi => by
        rw [length_out] at hi
        rw [getD_out _ _ hi, act]
        rcases Nat.lt_or_ge i n with lt | ge
        · rw [getD_append_left (by rwa [length_out]), getD_out _ _ lt]
          exact c.settled i w u (fitw i lt)
        · obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le ge
          rw [keep _ _ ge (Nat.lt_of_lt_of_le hi hm)]
          have a := getD_append_right (c.out n w) ((w ++ u).drop n) j
          have b := getD_append_right ((w ++ u).take n) ((w ++ u).drop n) j
          have l : ((w ++ u).take n).length = n :=
            List.length_take_of_le (by rw [List.length_append]; omega)
          rw [length_out] at a
          rw [l, List.take_append_drop] at b
          rw [a, b]
    rwa [length_out] at k
  refine ⟨s, fun U => le_antisymm (le_inf ?_ inf_le_right) (le_inf ?_ inf_le_right)⟩
  · rintro v ⟨⟨m, h⟩, _, ⟨u, rfl⟩, _⟩
    refine mem_of_later (c.need m + m) fun x hx => ?_
    have k := h x (enough_later _ (by omega))
    rw [List.append_assoc, same _ (by rw [List.length_append, List.length_append]; omega)] at k
    have k := U.append ((flip s (w ++ (u ++ x))).drop m) k
    rw [List.take_append_drop, ← List.append_assoc] at k
    exact k
  · rintro v ⟨h, _, ⟨u, rfl⟩, _⟩
    refine mem_of_later (c.need (w ++ u).length) fun x hx => ?_
    refine mem_inverse (m := (w ++ u).length) (enough_later _ (Nat.le_of_eq hx.symm)) ?_
    have le : (w ++ u).length ≤ (w ++ (u ++ x)).length := by
      rw [← List.append_assoc, List.length_append (as := w ++ u)]
      exact Nat.le_add_right _ _
    rw [List.append_assoc, same _ le, ← List.append_assoc, flip_append]
    have l : (flip s (w ++ u)).length = (w ++ u).length := by
      rw [act, List.length_append, length_out, List.length_drop, List.length_append]
      omega
    rw [List.take_left' l]
    exact h

/-- **Regions that are stable under flips are sent into themselves by all finite changes.** -/
theorem le_pullback_of_change (keep : ∀ i v, n ≤ i → i < v.length → c.letter i v = v.getD i false)
    {Z : SigmaSublocale CoinOpen} (st : Stable flips Z) : Z ≤ pullback c.hom Z :=
  le_pullback_of_local st _ _ fun _ hw => local_flip keep hw

end Code

theorem exch_keeps (k i : ℕ) (v : List Bool) (hi : k + 2 ≤ i) (_ : i < v.length) :
    (Code.rule (exch k)).letter i v = v.getD i false := by
  have e : exch k i = i := by
    unfold exch
    split <;> (try split) <;> omega
  change v.getD (exch k i) false = _
  rw [e]

/-- A region that is stable under flips is stable under exchanges of neighbours. -/
theorem stable_swaps_of_flips {Z : SigmaSublocale CoinOpen} (st : Stable flips Z) :
    Stable swaps Z := fun k => by
  rw [swaps_eq_reindex]
  exact Code.le_pullback_of_change (exch_keeps k) st

section Laws
variable {Z : SigmaSublocale CoinOpen}

/-- **Kolmogorov's zero-one law for coins with any bias**, for arbitrary regions that are stable
under flips of finitely many coins. The flips need not keep the law. -/
theorem biased_tail_zero_one {q : ℕ → Bool} (st : Stable flips Z)
    (less : Deficient (biasLaw q) Z) : Null (biasLaw q) Z :=
  biased_exchangeable_zero_one (stable_swaps_of_flips st) less

/-- Kolmogorov's law for coins computed from blocks. -/
theorem block_tail_zero_one {k : ℕ} (hk : 0 < k) (t : List Bool → Bool) (st : Stable flips Z)
    (less : Deficient (blockLaw t k) Z) : Null (blockLaw t k) Z :=
  block_exchangeable_zero_one hk t (stable_swaps_of_flips st) less

end Laws
end Constructive
