/-
Copyright (c) 2026 LocaleLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LocaleLean contributors
-/
import LocaleLean.Constructive.ExitStrategy

/-! # When a finite set of maps is enough

A lower real is *located* if it can be compared with any two neighbouring dyadic
fractions, so that it is also known from above. When all opens have located
measure, a strategy for leaving `U` can be replaced by one finite list of maps for
each precision (`Exits.finiteExits`). A countable split is cut off after finitely
many parts, once the remaining measure is small. Finding the place to cut is what
needs the measure from above.

Excluded middle makes every lower real located, and gives the classical condition
back (`exits_iff_finiteExits_of_em`).
-/

open SigmaCompleteLattice SigmaSublocale

namespace Constructive
namespace LowerReal

/-- The number can be compared with neighbouring fractions. -/
def Located (x : LowerReal) : Prop := ∀ n k, x.lt n k ∨ ¬ x.lt n (k + 1)

/-- The number `2 ^ (-n)`. -/
def tiny (n : ℕ) : LowerReal where
  lt m k := k * 2 ^ n < 2 ^ m
  down h le := Int.lt_of_le_of_lt (mul_two_pow_le le n) h
  scale {m k} := by
    rw [Int.pow_succ, Int.mul_assoc]
    exact ⟨fun h => by omega, fun h => by omega⟩
  round {m k} h := by
    refine ⟨n + 1, ?_⟩
    have e := mul_two_pow_le (Int.add_one_le_of_lt h) (n + 1)
    have p : (2 : ℤ) ^ n < 2 ^ (n + 1) := by
      have := two_pow_pos n
      rw [Int.pow_succ]; omega
    rw [Int.add_mul, Int.one_mul] at e
    calc (k * 2 ^ (n + 1) + 1) * 2 ^ n = k * 2 ^ n * 2 ^ (n + 1) + 2 ^ n := by ring
      _ < k * 2 ^ n * 2 ^ (n + 1) + 2 ^ (n + 1) := by omega
      _ ≤ 2 ^ m * 2 ^ (n + 1) := e
      _ = 2 ^ (m + (n + 1)) := by ring
  neg m := by
    have := two_pow_pos m
    have := two_pow_pos n
    omega

theorem tiny_add (n : ℕ) : tiny (n + 1) + tiny (n + 1) ≤ tiny n := by
  rintro m k ⟨r, a, b, ha, hb, e⟩
  change a * 2 ^ (n + 1) < 2 ^ (m + r) at ha
  change b * 2 ^ (n + 1) < 2 ^ (m + r) at hb
  change k * 2 ^ n < 2 ^ m
  have e := mul_two_pow_le e n
  rw [Int.pow_succ, ← Int.mul_assoc] at ha hb
  rw [Int.add_mul] at e
  refine Int.not_le.mp fun le => ?_
  have f := mul_two_pow_le le r
  rw [← Int.pow_add, show k * 2 ^ n * 2 ^ r = k * 2 ^ r * 2 ^ n by ring] at f
  omega

theorem add_assoc_le (x y z : LowerReal) : x + y + z ≤ x + (y + z) := by
  rintro n k ⟨m, a, b, ⟨r, c, d, hc, hd, e⟩, hb, f⟩
  have hb := (z.lift _ r _).mp hb
  refine ⟨m + r, c, d + b * 2 ^ r, recast hc (by omega) rfl,
    ⟨0, d, b * 2 ^ r, recast hd (by omega) rfl, recast hb (by omega) rfl, ?_⟩, ?_⟩
  · rw [Int.pow_zero, Int.mul_one]
  · have := mul_two_pow_le f r
    rw [Int.add_mul, ← mul_two_pow_add] at this
    omega

theorem le_add (x y : LowerReal) : x ≤ x + y := by
  intro n k h
  obtain ⟨m, hm⟩ := x.round h
  exact ⟨m, _, -1, hm, y.neg _, by omega⟩

/-- Two errors of `2 ^ (-n-1)` add up to one of `2 ^ (-n)`. -/
theorem add_errors {x y z w : LowerReal} {n : ℕ} (hx : x ≤ z + tiny (n + 1))
    (hy : y ≤ w + tiny (n + 1)) : x + y ≤ z + (w + tiny n) :=
  calc x + y ≤ z + tiny (n + 1) + (w + tiny (n + 1)) := LowerReal.add_mono hx hy
    _ ≤ z + (tiny (n + 1) + (w + tiny (n + 1))) := add_assoc_le _ _ _
    _ ≤ z + (w + tiny (n + 1) + tiny (n + 1)) := LowerReal.add_mono le_rfl (add_comm_le _ _)
    _ ≤ z + (w + (tiny (n + 1) + tiny (n + 1))) :=
        LowerReal.add_mono le_rfl (add_assoc_le _ _ _)
    _ ≤ z + (w + tiny n) := LowerReal.add_mono le_rfl (LowerReal.add_mono le_rfl (tiny_add n))

/-- A bounded located number has a fraction below it that is nearly as large. -/
theorem Located.near {x : LowerReal} (loc : x.Located) (fin : x.Bounded) (n : ℕ) :
    ∃ j, x.lt n j ∧ ¬ x.lt n (j + 2) := by
  obtain ⟨B, hB⟩ := fin
  have key (r : ℕ) : (∃ j, x.lt n j ∧ ¬ x.lt n (j + 2)) ∨ x.lt n (r - 1) := by
    induction r with
    | zero => exact .inr (recast (x.neg n) rfl (by omega))
    | succ r ih =>
      refine ih.elim .inl fun h => ?_
      rcases loc n r with k | k
      · exact .inr (recast k rfl (by omega))
      · exact .inl ⟨r - 1, h, fun l => k (recast l rfl (by omega))⟩
  refine (key ((B * 2 ^ n).toNat + 1)).resolve_right fun h => hB ?_
  refine (x.lift 0 n B).mpr (recast (x.down h ?_) (by omega) rfl)
  have := Int.self_le_toNat (B * 2 ^ n)
  omega

/-- If `y` is above a fraction that is nearly as large as `x`, then `x` exceeds `y`
by little. -/
theorem le_add_tiny {x y : LowerReal} {n : ℕ} {j : ℤ} (hx : ¬ x.lt (n + 1) (j + 2))
    (hy : y.lt (n + 1) j) : x ≤ y + tiny n := by
  intro p k hk
  have h1 : k * 2 ^ (n + 1) < (j + 2) * 2 ^ p := Int.not_le.mp fun le =>
    not_lt_lift hx le (recast ((x.lift _ (n + 1) _).mp hk) (Nat.add_comm _ _) rfl)
  refine ⟨n + 1, j * 2 ^ p, 2 ^ (p + 1) - 1,
    recast ((y.lift _ p _).mp hy) (Nat.add_comm _ _) rfl, ?_, ?_⟩
  · change (2 ^ (p + 1) - 1) * 2 ^ n < (2 : ℤ) ^ (p + (n + 1))
    have := two_pow_pos n
    rw [Int.sub_mul, Int.one_mul, ← Int.pow_add, show p + 1 + n = p + (n + 1) by omega]
    omega
  · rw [Int.add_mul] at h1
    rw [Int.pow_succ 2 p]
    omega

end LowerReal

namespace LowerValuation
open LowerReal
variable {X ι : Type*} [SigmaFrame X] {μ : LowerValuation X} {a : ι → X →σ X} {U W : X}

theorem stays_append (l k : List ι) : stays a U (l ++ k) = stays a U l ⊓ stays a U k := by
  induction l with
  | nil => rw [List.nil_append, stays, top_inf_eq]
  | cons i l ih => rw [List.cons_append, stays, stays, ih, inf_assoc]

variable (μ a U W) in
/-- Some finite list of maps leaves `U` from `x`, up to `W` and measure
`2 ^ (-n)`. -/
def LeavesFinitely (x : X) : Prop :=
  ∀ n, ∃ l : List ι, μ (x ⊓ stays a U l ⊔ W) ≤ μ W + tiny n

/-- Lists of maps that work on two parts work together on the union. -/
theorem stays_sup_le (fin : μ.Finite) {x y : X} {l k : List ι} {n : ℕ}
    (hl : μ (x ⊓ stays a U l ⊔ W) ≤ μ W + tiny (n + 1))
    (hk : μ (y ⊓ stays a U k ⊔ W) ≤ μ W + tiny (n + 1)) :
    μ ((x ⊔ y) ⊓ stays a U (l ++ k) ⊔ W) ≤ μ W + tiny n := by
  let A := x ⊓ stays a U l ⊔ W
  let B := y ⊓ stays a U k ⊔ W
  have le : (x ⊔ y) ⊓ stays a U (l ++ k) ⊔ W ≤ A ⊔ B := by
    rw [stays_append, inf_comm, SigmaFrame.inf_sup_left]
    refine sup_le (sup_le ?_ ?_) (le_sup_right.trans le_sup_left)
    · exact (le_inf inf_le_right (inf_le_left.trans inf_le_left)).trans
        (le_sup_left.trans le_sup_left)
    · exact (le_inf inf_le_right (inf_le_left.trans inf_le_right)).trans
        (le_sup_left.trans le_sup_right)
  refine (μ.mono le).trans (le_of_add_le_add_left (fin.bounded W) ?_)
  calc μ W + μ (A ⊔ B) ≤ μ (A ⊔ B) + μ W := add_comm_le _ _
    _ ≤ μ (A ⊔ B) + μ (A ⊓ B) :=
        LowerReal.add_mono le_rfl (μ.mono (le_inf le_sup_right le_sup_right))
    _ = μ A + μ B := (μ.modular A B).symm
    _ ≤ μ W + (μ W + tiny n) := add_errors hl hk

/-- A list that works on a large part `y` of `z` works on all of `z`. -/
theorem stays_cut_le (fin : μ.Finite) {x y z : X} {l : List ι} {n : ℕ} (hx : x ≤ z) (hy : y ≤ z)
    (cut : μ (z ⊔ W) ≤ μ (y ⊔ W) + tiny (n + 1))
    (hl : μ (y ⊓ stays a U l ⊔ W) ≤ μ W + tiny (n + 1)) :
    μ (x ⊓ stays a U l ⊔ W) ≤ μ W + tiny n := by
  let A := x ⊓ stays a U l ⊔ W
  let B := y ⊔ W
  have join : A ⊔ B ≤ z ⊔ W :=
    sup_le (sup_le_sup_right (inf_le_left.trans hx) W) (sup_le_sup_right hy W)
  have meet : A ⊓ B ≤ y ⊓ stays a U l ⊔ W := by
    rw [← sup_inf_right]
    exact sup_le_sup_right (le_inf inf_le_right (inf_le_left.trans inf_le_right)) W
  refine le_of_add_le_add_left (fin.bounded B) ?_
  calc μ B + μ A ≤ μ A + μ B := add_comm_le _ _
    _ = μ (A ⊔ B) + μ (A ⊓ B) := μ.modular A B
    _ ≤ μ B + (μ W + tiny n) := add_errors ((μ.mono join).trans cut) ((μ.mono meet).trans hl)

/-- An error of `2 ^ (-n-1)` on top of an open of that size. -/
theorem small_of_le {V W : X} {n : ℕ} (small : Small μ (n + 1) W)
    (h : μ V ≤ μ W + tiny (n + 1)) : Small μ n V := by
  intro k
  have le : μ V ≤ tiny n := by
    refine h.trans ((LowerReal.add_mono ?_ le_rfl).trans (tiny_add n))
    intro m j hj
    refine Int.not_le.mp fun le => ?_
    exact not_lt_lift small (by rwa [Int.one_mul])
      (recast (((μ W).lift m (n + 1) j).mp hj) (Nat.add_comm _ _) rfl)
  have : (1 : ℤ) * 2 ^ n < 2 ^ n := le _ _ k
  omega

theorem LeavesFinitely.sup (fin : μ.Finite) {x y : X} (hx : LeavesFinitely μ a U W x)
    (hy : LeavesFinitely μ a U W y) : LeavesFinitely μ a U W (x ⊔ y) := by
  intro n
  obtain ⟨l, hl⟩ := hx (n + 1)
  obtain ⟨k, hk⟩ := hy (n + 1)
  exact ⟨l ++ k, stays_sup_le fin hl hk⟩

/-- With located measures, a strategy can be replaced by finite lists. -/
theorem leavesFinitely (fin : μ.Finite) (loc : ∀ V, (μ V).Located) {x : X}
    (h : Leaves a U W x) : LeavesFinitely μ a U W x := by
  induction h with
  | stop hx =>
    exact fun n => ⟨[], (μ.mono (sup_le (inf_le_left.trans hx) le_rfl)).trans (le_add _ _)⟩
  | step i _ ih =>
    intro n
    obtain ⟨l, hl⟩ := ih n
    exact ⟨i :: l, by rwa [stays, ← inf_assoc]⟩
  | @split s x hx _ ih =>
    intro n
    have part (m : ℕ) : LeavesFinitely μ a U W (partialSup s m) := by
      induction m with
      | zero =>
        exact fun n => ⟨[], (μ.mono (sup_le (inf_le_left.trans bot_le) le_rfl)).trans
          (le_add _ _)⟩
      | succ m k => exact k.sup fin (ih m)
    -- Cut the split where the rest has measure at most `2 ^ (-n-1)`.
    obtain ⟨j, hj, hj'⟩ := (loc (σSup s ⊔ W)).near (fin.bounded _) (n + 1 + 1)
    have e : σSup s ⊔ W = σSup fun m => partialSup s m ⊔ W := by
      rw [← σSup_sup_eq, σSup_partialSup]
    rw [e] at hj
    obtain ⟨m, hm⟩ := μ.cont' _ (fun m => sup_le_sup_right le_sup_left W) _ _ hj
    have cut : μ (σSup s ⊔ W) ≤ μ (partialSup s m ⊔ W) + tiny (n + 1) := le_add_tiny hj' hm
    obtain ⟨l, hl⟩ := part m (n + 1)
    exact ⟨l, stays_cut_le fin (hx.trans (σSup_partialSup s).ge) (le_σSup _ m)
      (by rwa [σSup_partialSup]) hl⟩

/-- **With located measures, finite sets of maps suffice.** -/
theorem Exits.finiteExits (fin : μ.Finite) (loc : ∀ V, (μ V).Located)
    (h : Exits μ a U) : FiniteExits μ a U := by
  intro n
  obtain ⟨W, small, leave⟩ := h (n + 1)
  obtain ⟨l, hl⟩ := leavesFinitely fin loc leave (n + 1)
  exact ⟨l, small_of_le small ((μ.mono ((le_inf le_top le_rfl).trans le_sup_left)).trans hl)⟩

/-- Excluded middle gives the classical exit condition back. -/
theorem exits_iff_finiteExits_of_em (em : ∀ p : Prop, p ∨ ¬ p) (fin : μ.Finite) :
    Exits μ a U ↔ FiniteExits μ a U := by
  refine ⟨Exits.finiteExits fin fun V n k => (em ((μ V).lt n k)).imp_right fun h l => ?_,
    FiniteExits.exits⟩
  exact h ((μ V).down l (by omega))

end LowerValuation
end Constructive
