/-
Copyright (c) 2026 LocaleLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LocaleLean contributors
-/
import LocaleLean.Constructive.Copies
import LocaleLean.Constructive.Shift

/-! # Recurrence without choice

Poincaré's theorem says that for a map that preserves a finite measure, almost every point of a set
returns to this set infinitely often. For opens it has a short proof without choice, and a stronger
form without exceptional points: the whole random part of an open `U` returns to `U` infinitely
often, for all opens `U` at the same time (`Recurrent.returns_forever`).

A map is *recurrent* on a region `R` if each open `V` with `T V ≤ V` is equal to `T V` on `R`
(`Recurrent`). This is the same as saying that on `R` each open is covered by its later preimages
(`recurrent_iff`), and then it is covered by the preimages after any given time
(`Recurrent.returns`). For a finite measure each measure-preserving map is recurrent on the random
part (`recurrent_of_preserves`): `V` and `T V` have the same measure. For an infinite measure this
argument fails, because an infinite summand cannot be cancelled. The translation of copies along `ℤ`
is not recurrent (`placed_not_recurrent`).
-/

open SigmaCompleteLattice SigmaSublocale SigmaValuation

namespace Constructive
variable {X : Type*} [SigmaFrame X]

/-- The open that is entered at some time from `N` on. -/
def later (T : X →σ X) (U : X) (N : ℕ) : X := σSup fun n => iterates T (N + n) U

section Later
variable {T : X →σ X} {U : X}

theorem le_later {N n : ℕ} (h : N ≤ n) : iterates T n U ≤ later T U N := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le h
  exact le_σSup (fun n => iterates T (N + n) U) k

theorem later_anti {N M : ℕ} (h : N ≤ M) : later T U M ≤ later T U N :=
  σSup_le _ _ fun n => le_later (Nat.le_trans h (Nat.le_add_right M n))

theorem map_later (N : ℕ) : T (later T U N) = later T U (N + 1) := by
  rw [later, SigmaFrameHom.map_σSup]
  refine congrArg σSup (funext fun n => ?_)
  rw [Nat.add_right_comm]
  rfl

theorem le_later_zero : U ≤ later T U 0 := le_later (n := 0) (Nat.le_refl 0)

end Later

/-- Each open that contains its preimage is equal to its preimage on the region `R`. -/
def Recurrent (R : SigmaSublocale X) (T : X →σ X) : Prop := ∀ V, T V ≤ V → R.rel V (T V)

section Recurrent
variable {R : SigmaSublocale X} {T : X →σ X}

/-- **Each open returns at every later time.** -/
theorem Recurrent.returns (h : Recurrent R T) (U : X) (N : ℕ) :
    R ⊓ openSub U ≤ openSub (later T U N) := by
  have k : R.rel (later T U 0) (later T U N) := by
    induction N with
    | zero => exact R.refl _
    | succ N ih =>
      have l := h (later T U N) (by rw [map_later]; exact later_anti (Nat.le_succ N))
      rw [map_later] at l
      exact R.trans ih l
  rw [le_openSub_iff, openSub_inf_rel', top_inf_eq]
  have k := R.inf_congr k (R.refl U)
  rwa [inf_eq_right.mpr le_later_zero] at k

/-- **Recurrence in terms of returns.** The region `R` is recurrent when each open is covered by its
later preimages. -/
theorem recurrent_iff : Recurrent R T ↔ ∀ U, R ⊓ openSub U ≤ openSub (later T U 1) := by
  refine ⟨fun h U => h.returns U 1, fun h V le => ?_⟩
  have k := le_openSub_iff.mp (h V)
  rw [openSub_inf_rel', top_inf_eq] at k
  have e : later T V 1 = T V := by
    refine le_antisymm (σSup_le _ _ fun n => ?_) (le_later (n := 1) (Nat.le_refl 1))
    induction n with
    | zero => exact le_rfl
    | succ n ih =>
      refine le_trans ?_ (ih.trans le_rfl)
      rw [show 1 + (n + 1) = (1 + n) + 1 by omega, iterates_add]
      exact (iterates T (1 + n)).monotone le
  rwa [e, inf_eq_left.mpr le] at k

/-- **All of the region returns infinitely often**, to every open at once. -/
theorem Recurrent.returns_forever (h : Recurrent R T) (U : X) :
    R ⊓ openSub U ≤ SigmaSublocale.sInf (Set.range fun N => openSub (later T U N)) := by
  apply SigmaSublocale.le_sInf
  rintro _ ⟨N, rfl⟩
  exact h.returns U N

/-- A closed region that the map sends into itself is invariant on `R`. -/
theorem Recurrent.closed (h : Recurrent R T) {V : X}
    (st : closedSub V ≤ pullback T (closedSub V)) :
    R ⊓ pullback T (closedSub V) ≤ closedSub V := by
  rw [pullback_closedSub] at st ⊢
  have le : T V ≤ V := by
    have k := st ⊥ (T V) (by change ⊥ ⊔ T V = T V ⊔ T V; rw [bot_sup_eq, sup_idem])
    change ⊥ ⊔ V = T V ⊔ V at k
    rw [bot_sup_eq] at k
    exact le_sup_left.trans k.ge
  intro a b e
  change a ⊔ V = b ⊔ V at e
  rw [closedSub_inf_rel']
  have k (a : X) : R.rel (a ⊔ T V) (a ⊔ V) := R.sup_congr (R.refl a) (R.symm (h V le))
  exact R.trans (k a) (e ▸ R.symm (k b))

end Recurrent

namespace LowerValuation
variable {μ : LowerValuation X} {T : X →σ X}

/-- **Poincaré's recurrence theorem without choice.** A map that preserves a finite measure is
recurrent on the random part. It is enough that no open loses measure. -/
theorem recurrent_of_preserves (fin : μ.Finite) (pres : ∀ U, μ U ≤ μ (T U)) :
    Recurrent (ran μ fin) T := fun V le => by
  change μ (V ⊔ T V) ≤ μ (V ⊓ T V)
  rw [sup_eq_left.mpr le, inf_eq_right.mpr le]
  exact pres V

/-- The same in terms of measures: the part of `U` that returns after time `N` has the measure of
`U`. -/
theorem measure_returns (fin : μ.Finite) (pres : ∀ U, μ U ≤ μ (T U)) (U : X) (N : ℕ) :
    μ U ≤ μ (U ⊓ later T U N) := by
  have k := le_openSub_iff.mp ((recurrent_of_preserves fin pres).returns U N)
  rw [openSub_inf_rel', top_inf_eq] at k
  change μ (U ⊔ later T U N ⊓ U) ≤ μ (U ⊓ (later T U N ⊓ U)) at k
  exact (μ.mono le_sup_left).trans (k.trans (μ.mono (inf_le_inf_left _ inf_le_left)))

/-- An open that the map sends into itself is invariant on the random part of a finite measure. -/
theorem open_invariant (fin : μ.Finite) (pres : ∀ U, μ (T U) ≤ μ U) {U : X} (st : U ≤ T U) :
    ran μ fin ⊓ pullback T (openSub U) ≤ openSub U := by
  rw [pullback_openSub, le_openSub_iff, openSub_inf_rel', top_inf_eq, inf_eq_left.mpr st]
  change μ (T U ⊔ U) ≤ μ (T U ⊓ U)
  rw [sup_eq_left.mpr st, inf_eq_right.mpr st]
  exact pres U

/-- The union of the preimages of such an open is invariant and has the same measure. -/
theorem measure_later (pres : ∀ U, μ (T U) ≤ μ U) {U : X} (st : U ≤ T U) :
    μ (later T U 0) ≤ μ U := by
  have up (n : ℕ) : iterates T n U ≤ iterates T (n + 1) U := by
    rw [iterates_add]
    exact (iterates T n).monotone st
  have le (n : ℕ) : μ (iterates T n U) ≤ μ U := by
    induction n with
    | zero => exact le_rfl
    | succ n ih => exact (pres _).trans ih
  intro n k h
  obtain ⟨i, hi⟩ := μ.cont' (fun n => iterates T (0 + n) U) (fun i => up (0 + i)) n k h
  exact le _ _ _ hi

/-- **For opens the law for invariant regions is enough.** Let each region that is equal to its
preimage and misses a definite amount of measure be null. Then this holds for each open that the
map sends into itself. The measure may be infinite. -/
theorem open_zero_one (pres : ∀ U, μ (T U) ≤ μ U)
    (law : ∀ Z, pullback T Z = Z → Deficient μ Z → Null μ Z) {U : X} (st : U ≤ T U)
    (less : LessThanFull μ U) : Null μ (openSub U) := by
  have inv : T (later T U 0) = later T U 0 := by
    rw [map_later]
    refine le_antisymm (later_anti (Nat.zero_le _)) (σSup_le _ _ fun n => ?_)
    refine le_trans ?_ (le_later (n := 0 + n + 1) (by omega))
    rw [iterates_add T (0 + n) 1]
    exact (iterates T (0 + n)).monotone st
  refine (law (openSub (later T U 0)) (by rw [pullback_openSub, inv]) ⟨_, le_rfl, ?_⟩).mono
    (openSub_mono le_later_zero)
  obtain ⟨n, k, no, lt⟩ := less
  exact ⟨n, k, fun h => no (measure_later pres st _ _ h), lt⟩

end LowerValuation

/-! ### Coins -/

theorem Many.shift {U : CoinOpen} {n : ℕ} {c : ℤ} (h : Many U.mem n c) :
    Many (Constructive.shift U).mem (n + 1) (2 * c) :=
  ⟨c, c, by omega, h, h⟩

/-- Dropping the first coin preserves the fair law. -/
theorem fair_shift (U : CoinOpen) : fair (shift U) = fair U := by
  apply le_antisymm
  · rintro n k ⟨m, c, h, l⟩
    obtain ⟨i, j, le, hi, hj⟩ := l.succ (shift U).extends_mem
    have hi : Many U.mem (n + m) i := hi
    have hj : Many U.mem (n + m) j := hj
    rcases Int.le_total i j with e | e
    · exact ⟨m, j, by omega, hj⟩
    · exact ⟨m, i, by omega, hi⟩
  · rintro n k ⟨m, c, h, l⟩
    refine ⟨m + 1, 2 * c, ?_, l.shift⟩
    rw [show k * 2 ^ (m + 1) = 2 * (k * 2 ^ m) by ring]
    omega

/-- **Random coins return to every open infinitely often** when the first coins are dropped one by
one. -/
theorem coins_recurrent : Recurrent (LowerValuation.ran fair fair_finite) shift :=
  LowerValuation.recurrent_of_preserves fair_finite fun U => (fair_shift U).ge

/-! ### An infinite measure -/

section Copies
open LowerValuation
variable {ι : Type*} {b : ι → X →σ X} {P : (ℕ → ℕ) → Prop} {μ : LowerValuation X}

/-- Let `S` be a decidable set of copies that contains each copy that is sent into it. If a copy in
`S` leaves `S`, then the map is not recurrent. -/
theorem moves_not_recurrent (one : μ.IsUnit) (g : ι × {e // P e}) (S : ℕ → Bool)
    (closed : ∀ n, S (g.2.1 n) = true → S n = true) {n : ℕ} (hn : S n = true)
    (leaves : S (g.2.1 n) = false) : ¬ Recurrent one.exhaustion.ran (moves b P g) := by
  intro h
  let V : ℕ → X := fun n => cond (S n) ⊤ ⊥
  let O : ℕ → X := fun m => if m = n then ⊤ else ⊥
  have k := h V fun m => by
    change b g.1 (cond (S (g.2.1 m)) ⊤ ⊥) ≤ cond (S m) ⊤ ⊥
    cases e : S (g.2.1 m) with
    | false => exact (b g.1).map_bot.le.trans bot_le
    | true => rw [closed m e]; exact le_top
  have k := one.exhaustion.ran.inf_congr (one.exhaustion.ran.refl O) k (n + 1)
  change μ.copies (cutAt (n + 1) ⊤ ⊓ _) ≤ μ.copies (cutAt (n + 1) ⊤ ⊓ _) at k
  have low : (⊤ : X) ≤ (cutAt (n + 1) ⊤ ⊓ (O ⊓ V ⊔ O ⊓ moves b P g V)) n := by
    refine le_inf (cutAt_of_lt (Nat.lt_succ_self n) (⊤ : ℕ → X)).ge (le_trans ?_ le_sup_left)
    refine le_inf ?_ ?_
    · change ⊤ ≤ if n = n then (⊤ : X) else ⊥
      rw [ite_eq_left rfl]
    · change ⊤ ≤ cond (S n) (⊤ : X) ⊥
      rw [hn]
      exact le_rfl
  have high : cutAt (n + 1) ⊤ ⊓ (O ⊓ V ⊓ (O ⊓ moves b P g V)) ≤ (⊥ : ℕ → X) := fun m => by
    change _ ⊓ (_ ⊓ ((if m = n then ⊤ else ⊥) ⊓ b g.1 (cond (S (g.2.1 m)) ⊤ ⊥))) ≤ _
    refine inf_le_right.trans (inf_le_right.trans ?_)
    split
    · next e =>
      rw [e, leaves]
      exact inf_le_right.trans (b g.1).map_bot.le
    · exact inf_le_left
  exact μ.copies.map_bot' (μ.copies.mono high _ _ (k _ _ (le_copies _ n _ _
    (μ.mono low _ _ (one.atLeast 0)))))

/-- **Going forward along `ℤ` is not recurrent.** Coins with a place in `ℤ` that move one step to
the right never return to the place where they were. By `placed_forward_invariant` all these forward
maps together satisfy the zero-one law for invariant regions. -/
theorem placed_not_recurrent (i : List Bool) :
    ¬ Recurrent placed.ran (moves flips ForwardTranslation (i, ⟨slide 1, 1, by decide, rfl⟩)) :=
  moves_not_recurrent fair_isUnit _ (fun n => decide (spot n ≤ 0))
    (fun n h => by
      have h := of_decide_eq_true h
      have e : spot (slide 1 n) = spot n + 1 := spot_slide 1 n
      change spot (slide 1 n) ≤ 0 at h
      exact decide_eq_true (by omega))
    (n := place 0) (by rw [spot_place]; rfl)
    (by
      change decide (spot (slide 1 (place 0)) ≤ 0) = false
      rw [spot_slide, spot_place]; rfl)

end Copies
end Constructive
