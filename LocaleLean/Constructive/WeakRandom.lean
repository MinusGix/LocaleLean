/-
Copyright (c) 2026 LocaleLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LocaleLean contributors
-/
import LocaleLean.Constructive.ExitStrategy

/-! # The second half of the zero-one law

Classically a stable sublocale is null or contains the random part. Without choice there is a
first half, "deficient implies null". This file gives a second half. A stable sublocale is
*not* null exactly when all its open neighbourhoods contain the *weak random part*
(`not_null_iff`).

The weak random part identifies two opens when they cannot be shown to differ in measure. Its
neighbourhoods are the opens that are not of less than full measure. It is a nonempty sublocale
inside the random part. Classically the two are equal.
-/

open SigmaCompleteLattice SigmaSublocale

namespace Constructive

namespace LowerReal

/-- Every fraction below `x` cannot fail to be below `y`. -/
def WeakLe (x y : LowerReal) : Prop := ∀ n k, x.lt n k → ¬ ¬ y.lt n k

variable {x x' y y' z : LowerReal}

theorem WeakLe.of_le (h : x ≤ y) : WeakLe x y := fun n k hk no => no (h n k hk)

theorem WeakLe.trans (h : WeakLe x y) (k : WeakLe y z) : WeakLe x z :=
  fun n j hx no => h n j hx fun hy => k n j hy no

theorem WeakLe.add (h : WeakLe x x') (k : WeakLe y y') : WeakLe (x + y) (x' + y') := by
  rintro n j ⟨m, a, b, ha, hb, e⟩ no
  exact h _ _ ha fun ha' => k _ _ hb fun hb' => no ⟨m, a, b, ha', hb', e⟩

theorem WeakLe.cancel (fin : Bounded z) (h : WeakLe (x + z) (y + z)) : WeakLe x y := by
  intro n k hk no
  obtain ⟨m, hm⟩ := x.round hk
  obtain ⟨B, hB⟩ := fin
  have grow (j : ℕ) : ¬ ¬ z.lt (n + m) (j - 1) := by
    induction j with
    | zero => exact fun h => h (recast (z.neg _) rfl (by omega))
    | succ j ih =>
      intro nz
      refine ih fun hz => h (n + m) (k * 2 ^ m + 1 + (j - 1))
        ⟨0, _, _, hm, hz, by rw [Int.pow_zero, Int.mul_one]⟩ ?_
      rintro ⟨r, a, b, ha, hb, e⟩
      rcases Int.le_total (k * 2 ^ (m + r)) a with le | le
      · exact no ((y.lift n (m + r) k).mpr (recast (y.down ha le) (by omega) rfl))
      · refine nz ((z.lift _ r _).mpr (z.down hb ?_))
        rw [mul_two_pow_add] at le
        rw [show (k * 2 ^ m + 1 + ((j : ℤ) - 1)) = k * 2 ^ m + j by omega, Int.add_mul] at e
        rw [show (((j + 1 : ℕ) : ℤ) - 1) = j by omega]
        omega
  refine grow ((B * 2 ^ (n + m)).toNat + 1) fun hz => hB ?_
  refine (z.lift 0 (n + m) B).mpr (recast (z.down hz ?_) (by omega) rfl)
  have := Int.self_le_toNat (B * 2 ^ (n + m))
  omega

end LowerReal

namespace LowerValuation
open LowerReal
variable {X ι : Type*} [SigmaFrame X] {μ : LowerValuation X} {a : ι → X →σ X}

theorem weak_inf (fin : μ.Finite) {x y : X} (h : x ≤ y) (l : WeakLe (μ y) (μ x)) (z : X) :
    WeakLe (μ (y ⊓ z)) (μ (x ⊓ z)) := by
  refine WeakLe.cancel (fin.bounded x) ?_
  rw [LowerReal.add_comm (μ (y ⊓ z)), LowerReal.add_comm (μ (x ⊓ z)), μ.modular]
  refine WeakLe.add ((WeakLe.of_le (μ.mono (sup_le h inf_le_left))).trans l)
    (.of_le (μ.mono ?_))
  exact le_inf inf_le_left (inf_le_right.trans inf_le_right)

theorem weak_sup (fin : μ.Finite) {x y : X} (h : x ≤ y) (l : WeakLe (μ y) (μ x)) (z : X) :
    WeakLe (μ (y ⊔ z)) (μ (x ⊔ z)) := by
  refine WeakLe.cancel (fin.bounded (y ⊓ z)) ?_
  rw [← μ.modular]
  refine (WeakLe.add l (.of_le le_rfl)).trans (.of_le ?_)
  rw [μ.modular]
  exact LowerReal.add_mono le_rfl (μ.mono (inf_le_inf_right z h))

/-- **The weak random part.** Two opens are identified when they cannot be shown to differ in
measure. It lies inside the random part. -/
def weakRan (μ : LowerValuation X) (fin : μ.Finite) : SigmaSublocale X where
  rel U V := WeakLe (μ (U ⊔ V)) (μ (U ⊓ V))
  equiv :=
    { refl := fun U => by rw [sup_idem, inf_idem]; exact .of_le le_rfl
      symm := fun {U V} h => by rwa [sup_comm, inf_comm]
      trans := fun {U V W} h k => by
        have h1 : WeakLe (μ (V ⊔ W)) (μ V) := k.trans (.of_le (μ.mono inf_le_left))
        have h2 := weak_sup fin le_sup_left h1 U
        have h3 : WeakLe (μ V) (μ (V ⊓ W)) := (WeakLe.of_le (μ.mono le_sup_left)).trans k
        have h4 := weak_inf fin inf_le_left h3 U
        have h5 : WeakLe (μ (V ⊔ U)) (μ (V ⊓ U)) := by rwa [sup_comm V, inf_comm V]
        exact (WeakLe.of_le (μ.mono (sup_le le_sup_right (le_sup_right.trans le_sup_left)))).trans
          (h2.trans (h5.trans (h4.trans (.of_le (μ.mono
            (le_inf inf_le_right (inf_le_left.trans inf_le_right))))))) }
  inf_congr {U U' V V'} h k := by
    have h1 := weak_inf fin (inf_le_left.trans le_sup_left) h (V ⊔ V')
    have h2 := weak_inf fin (inf_le_left.trans le_sup_left) k (U ⊓ U')
    rw [inf_comm (U ⊓ U')] at h1
    refine (WeakLe.of_le (μ.mono (sup_le (inf_le_inf le_sup_left le_sup_left)
      (inf_le_inf le_sup_right le_sup_right)))).trans (h1.trans (h2.trans (.of_le ?_)))
    rw [inf_comm, inf_inf_inf_comm]
  σSup_congr {f g} h := by
    let lo := partialSup fun i => f i ⊓ g i
    let hi := partialSup fun i => f i ⊔ g i
    have both (n : ℕ) : lo n ≤ hi n ∧ WeakLe (μ (hi n)) (μ (lo n)) := by
      induction n with
      | zero => exact ⟨le_rfl, .of_le le_rfl⟩
      | succ n ih =>
        have le : f n ⊓ g n ≤ f n ⊔ g n := inf_le_left.trans le_sup_left
        refine ⟨sup_le_sup ih.1 le, (weak_sup fin ih.1 ih.2 _).trans ?_⟩
        rw [sup_comm]
        refine (weak_sup fin le (h n) _).trans ?_
        rw [sup_comm]
        exact .of_le le_rfl
    intro n k hk
    have e : σSup f ⊔ σSup g ≤ σSup hi := by
      rw [σSup_partialSup]
      exact sup_le (σSup_le_σSup fun _ => le_sup_left) (σSup_le_σSup fun _ => le_sup_right)
    obtain ⟨i, hi⟩ := μ.cont' hi (fun _ => le_sup_left) n k (μ.mono e _ _ hk)
    refine fun no => (both i).2 _ _ hi fun l => no (μ.mono ?_ _ _ l)
    refine (le_σSup lo i).trans ?_
    rw [σSup_partialSup]
    exact le_inf (σSup_le_σSup fun _ => inf_le_left) (σSup_le_σSup fun _ => inf_le_right)

theorem weakRan_le (fin : μ.Finite) : weakRan μ fin ≤ ran μ fin := fun _ _ h => .of_le h

/-- **The neighbourhoods of the weak random part are the opens that are not of less than full
measure.** -/
theorem weakRan_le_openSub_iff (fin : μ.Finite) {U : X} :
    weakRan μ fin ≤ openSub U ↔ ¬ LessThanFull μ U := by
  rw [le_openSub_iff]
  change WeakLe (μ (⊤ ⊔ U)) (μ (⊤ ⊓ U)) ↔ _
  rw [top_sup_eq, top_inf_eq]
  exact ⟨fun h ⟨n, k, no, ht⟩ => h n k ht no, fun h n k ht no => h ⟨n, k, no, ht⟩⟩

/-- **The second half of the zero-one law.** If stable sublocales of less than full measure are
null, then a stable sublocale is not null exactly when all its open neighbourhoods contain the
weak random part. -/
theorem not_null_iff (fin : μ.Finite) (pos : ∃ n, (μ ⊤).lt n 1)
    (law : ∀ Z, Stable a Z → Deficient μ Z → Null μ Z) {Z : SigmaSublocale X}
    (st : Stable a Z) : ¬ Null μ Z ↔ ∀ U, Z ≤ openSub U → weakRan μ fin ≤ openSub U := by
  constructor
  · exact fun h U hU => (weakRan_le_openSub_iff fin).mpr fun less => h (law Z st ⟨U, hU, less⟩)
  · rintro h null
    obtain ⟨n, hn⟩ := pos
    obtain ⟨U, hU, small⟩ := null n
    exact (weakRan_le_openSub_iff fin).mp (h U hU) ⟨n, 1, small, hn⟩

/-- The weak random part is not empty. -/
theorem weakRan_ne_bot (fin : μ.Finite) (pos : ∃ n, (μ ⊤).lt n 1) : weakRan μ fin ≠ ⊥ := by
  intro h
  obtain ⟨n, hn⟩ := pos
  refine (weakRan_le_openSub_iff (U := (⊥ : X)) fin).mp (by rw [h]; exact bot_le) ⟨n, 1, ?_, hn⟩
  have down : (1 : ℤ) ≥ 0 * 2 ^ n := by rw [Int.zero_mul]; decide
  exact fun l => μ.map_bot' (((μ ⊥).lift 0 n 0).mpr (recast ((μ ⊥).down l down)
    (Nat.zero_add n).symm rfl))

end LowerValuation

end Constructive
