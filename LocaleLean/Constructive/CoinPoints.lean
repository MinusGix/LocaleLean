/-
Copyright (c) 2026 LocaleLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LocaleLean contributors
-/
import LocaleLean.Constructive.CoinFrame

/-! # Enumerating words, and the absence of points

The words are enumerated by `word`, so every open is a countable join of its
members. The random part of the fair law has no points (`random_pointless`):
the opens that miss a given point have full measure together. The proof does
not extract the sequence of coins from the point, which would need choice.
-/

open SigmaCompleteLattice SigmaSublocale

namespace Constructive

/-- An enumeration of the words. -/
def word : ℕ → List Bool
  | 0 => []
  | n + 1 => decide (n % 2 = 1) :: word (n / 2)
decreasing_by omega

theorem word_surjective : ∀ w, ∃ n, word n = w
  | [] => ⟨0, by rw [word]⟩
  | b :: w => by
    obtain ⟨n, hn⟩ := word_surjective w
    cases b with
    | false =>
      refine ⟨2 * n + 1, ?_⟩
      rw [word, show 2 * n / 2 = n by omega, hn, show 2 * n % 2 = 0 by omega]
      rfl
    | true =>
      refine ⟨2 * n + 1 + 1, ?_⟩
      rw [word, show (2 * n + 1) / 2 = n by omega, hn, show (2 * n + 1) % 2 = 1 by omega]
      rfl

theorem prefix_of_concat {w v : List Bool} (h : ∀ b, w <+: v ++ [b]) : w <+: v := by
  obtain ⟨t, ht⟩ := h false
  obtain ⟨s, hs⟩ := h true
  rcases Nat.lt_or_ge v.length w.length with l | l
  · have e1 := congrArg List.length ht
    have e2 := congrArg List.length hs
    rw [List.length_append, List.length_append] at e1 e2
    change _ = v.length + 1 at e1
    change _ = v.length + 1 at e2
    have t0 : t = [] := List.eq_nil_of_length_eq_zero (by omega)
    have s0 : s = [] := List.eq_nil_of_length_eq_zero (by omega)
    rw [t0, List.append_nil] at ht
    rw [s0, List.append_nil, ht] at hs
    have k := List.append_cancel_left hs
    exact absurd (List.cons.inj k).1 Bool.false_ne_true
  · exact List.prefix_of_prefix_length_le (h false) (List.prefix_append v [false]) l

namespace CoinOpen

/-- The part of `A` inside the word `w`, if `p` holds. -/
def piece (p : Prop) (w : List Bool) (A : CoinOpen) : CoinOpen where
  mem v := p ∧ w <+: v ∧ A.mem v
  append u h := ⟨h.1, h.2.1.trans (List.prefix_append _ u), A.append u h.2.2⟩
  glue h := ⟨(h true).1, prefix_of_concat fun b => (h b).2.1, A.glue fun b => (h b).2.2⟩

theorem eq_σSup_piece (U : CoinOpen) :
    U = σSup fun n => piece (U.mem (word n)) (word n) ⊤ := by
  apply le_antisymm
  · intro w h
    obtain ⟨n, rfl⟩ := word_surjective w
    exact .base ⟨n, h, List.prefix_refl _, trivial⟩
  · refine σSup_le _ _ fun n v h => ?_
    obtain ⟨u, rfl⟩ := h.2.1
    exact U.append u h.1

end CoinOpen

open CoinOpen

/-- The sequences that begin with `w`. -/
def cylinder (w : List Bool) : CoinOpen := piece True w ⊤

theorem cylinder_le (w : List Bool) :
    cylinder w ≤ cylinder (w ++ [false]) ⊔ cylinder (w ++ [true]) := by
  rintro v ⟨_, ⟨u, rfl⟩, _⟩
  have key (u : List Bool) (b : Bool) :
      (cylinder (w ++ [false]) ⊔ cylinder (w ++ [true])).mem (w ++ b :: u) := by
    have p : w ++ [b] <+: w ++ b :: u := ⟨u, by rw [List.append_assoc]; rfl⟩
    cases b with
    | false => exact .base (.inl ⟨trivial, p, trivial⟩)
    | true => exact .base (.inr ⟨trivial, p, trivial⟩)
  cases u with
  | nil => rw [List.append_nil]; exact .glue fun b => key [] b
  | cons b u => exact key u b

theorem cylinder_disjoint (w : List Bool) :
    cylinder (w ++ [false]) ⊓ cylinder (w ++ [true]) ≤ ⊥ := by
  rintro v ⟨⟨_, ⟨s, hs⟩, _⟩, ⟨_, ⟨t, ht⟩, _⟩⟩
  rw [← hs, List.append_assoc, List.append_assoc] at ht
  exact absurd (List.cons.inj (List.append_cancel_left ht)).1.symm Bool.false_ne_true

/-- A choice of coins, known only through the words that begin it. Each point gives one. -/
structure Path where
  /-- The path begins with the word. -/
  mem : List Bool → Prop
  nil : mem []
  down {w : List Bool} (u : List Bool) : mem (w ++ u) → mem w
  step {w : List Bool} : mem w → mem (w ++ [false]) ∨ mem (w ++ [true])
  not_both {w : List Bool} : mem (w ++ [false]) → mem (w ++ [true]) → False

theorem cylinder_nil : cylinder [] = ⊤ :=
  top_unique fun _ _ => ⟨trivial, List.nil_prefix, trivial⟩

theorem cylinder_append_le (w u : List Bool) : cylinder (w ++ u) ≤ cylinder w :=
  fun _ l => ⟨trivial, (List.prefix_append w u).trans l.2.1, trivial⟩

/-- The words that begin a point. -/
def pathOf (p : PointOf CoinOpen) : Path where
  mem w := p (cylinder w)
  nil := by rw [cylinder_nil, p.map_top]; trivial
  down {w} u := p.monotone (cylinder_append_le w u)
  step {w} h := by
    have side := p.monotone (cylinder_le w) h
    rwa [p.map_sup] at side
  not_both {w} h0 h1 := by
    have k : p (cylinder (w ++ [false]) ⊓ cylinder (w ++ [true])) := by
      rw [p.map_inf]; exact ⟨h0, h1⟩
    have l := p.monotone (cylinder_disjoint w) k
    rw [p.map_bot] at l
    exact l

namespace Path

/-- If a path begins with `w`, all but at most one of the words of length `n` after
`w` miss it. If it does not begin with `w`, they all do. -/
theorem many_missed (p : Path) (n : ℕ) : ∀ w,
    (¬ p.mem w → Many (fun v => ¬ p.mem (w ++ v)) n (2 ^ n)) ∧
      (p.mem w → Many (fun v => ¬ p.mem (w ++ v)) n (2 ^ n - 1)) := by
  have shift (w : List Bool) (b : Bool) {n : ℕ} {k : ℤ}
      (h : Many (fun v => ¬ p.mem (w ++ [b] ++ v)) n k) :
      Many (fun v => ¬ p.mem (w ++ b :: v)) n k :=
    h.mono fun v l => by rwa [List.append_assoc] at l
  induction n with
  | zero => exact fun w => ⟨fun h => .all fun v _ k => h (p.down v k), fun _ => .inl (by decide)⟩
  | succ n ih =>
    refine fun w => ⟨fun h => .all fun v _ k => h (p.down v k), fun h => ?_⟩
    rw [Int.pow_succ]
    rcases p.step h with h0 | h1
    · exact ⟨2 ^ n - 1, 2 ^ n, by omega, shift w false ((ih _).2 h0),
        shift w true ((ih _).1 (p.not_both h0))⟩
    · exact ⟨2 ^ n, 2 ^ n - 1, by omega, shift w false ((ih _).1 fun h0 => p.not_both h0 h1),
        shift w true ((ih _).2 h1)⟩

/-- The union of the words that miss a path. -/
def missed (p : Path) : CoinOpen :=
  σSup fun n => piece (¬ p.mem (word n)) (word n) ⊤

/-- **The words that miss a path have full measure together.** -/
theorem missed_full (p : Path) : fair.Full p.missed := by
  intro n k h
  have hk : k < 2 ^ n := Int.not_le.mp fun le => fair_top_le n ((fair ⊤).down h le)
  refine ⟨1, 2 ^ (n + 1) - 1, by rw [Int.pow_succ]; omega,
    ((p.many_missed _ []).2 p.nil).mono ?_⟩
  intro v hv
  obtain ⟨i, rfl⟩ := word_surjective v
  exact .base ⟨i, hv, List.prefix_refl _, trivial⟩

/-- The random part of the fair law is inside the union of the words that miss a path. -/
theorem missed_rel (p : Path) : (LowerValuation.ran fair fair_finite).rel ⊤ p.missed :=
  le_openSub_iff.mp ((LowerValuation.ran_le_openSub_iff _).mpr p.missed_full)

end Path

theorem not_mem_missed (p : PointOf CoinOpen) : ¬ p (pathOf p).missed := by
  intro h
  rw [Path.missed, p.map_σSup] at h
  obtain ⟨n, hn⟩ := h
  have inside : p (cylinder (word n)) :=
    p.monotone (show piece _ (word n) ⊤ ≤ cylinder (word n) from
      fun v l => ⟨trivial, l.2⟩) hn
  have none : piece (¬ (pathOf p).mem (word n)) (word n) ⊤ ≤ ⊥ := fun v l => l.1 inside
  have k := p.monotone none hn
  rw [p.map_bot] at k
  exact k

/-- **Random coins have no points.** No point respects the identifications made
by the random part of the fair law. -/
theorem random_pointless (p : PointOf CoinOpen)
    (lives : ∀ U V, (LowerValuation.ran fair fair_finite).rel U V → p U → p V) : False := by
  refine not_mem_missed p (lives ⊤ _ (pathOf p).missed_rel ?_)
  rw [p.map_top]
  trivial

end Constructive
