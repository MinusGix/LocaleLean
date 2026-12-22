/-
Copyright (c) 2026 LocaleLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LocaleLean contributors
-/
import LocaleLean.Constructive.Covers
import LocaleLean.Constructive.LowerReal

/-! # Valuations in the lower reals and their random part

`LowerValuation` is `SigmaValuation` with values in the lower reals. For a
bounded valuation the opens `U`, `V` with `μ (U ⊔ V) ≤ μ (U ⊓ V)` form a
σ-congruence. This is the random part `ran μ`, and its open neighbourhoods are
the opens of full measure (`ran_le_openSub_iff`). No choice is used, and the
space need not be fitted for this.

A sublocale is *null* if it has open neighbourhoods of measure at most
`2 ^ (-n)` for every `n`, and *deficient* if some neighbourhood has measure at
most a fraction that is strictly below the measure of the whole space.
-/

open SigmaCompleteLattice SigmaSublocale

namespace Constructive

/-- A σ-continuous valuation with values in the lower reals. -/
structure LowerValuation (X : Type*) [SigmaFrame X] where
  /-- The underlying function. -/
  toFun : X → LowerReal
  map_bot' : ¬ (toFun ⊥).lt 0 0
  mono' {U V : X} : U ≤ V → toFun U ≤ toFun V
  modular' (U V : X) : toFun U + toFun V = toFun (U ⊔ V) + toFun (U ⊓ V)
  cont' (f : ℕ → X) : (∀ n, f n ≤ f (n + 1)) → ∀ n k, (toFun (σSup f)).lt n k →
    ∃ i, (toFun (f i)).lt n k

/-- The joins of the first terms of a sequence. -/
def partialSup {X : Type*} [SigmaFrame X] (f : ℕ → X) : ℕ → X
  | 0 => ⊥
  | n + 1 => partialSup f n ⊔ f n

theorem σSup_partialSup {X : Type*} [SigmaFrame X] (f : ℕ → X) :
    σSup (partialSup f) = σSup f := by
  apply le_antisymm
  · refine σSup_le _ _ fun n => ?_
    induction n with
    | zero => exact bot_le
    | succ n ih => exact sup_le ih (le_σSup f n)
  · exact σSup_le _ _ fun n => (le_sup_right.trans (le_σSup (partialSup f) (n + 1)))

namespace LowerValuation
variable {X : Type*} [SigmaFrame X] (μ : LowerValuation X)

instance : CoeFun (LowerValuation X) fun _ => X → LowerReal := ⟨toFun⟩

theorem mono {U V : X} (h : U ≤ V) : μ U ≤ μ V := μ.mono' h

theorem modular (U V : X) : μ U + μ V = μ (U ⊔ V) + μ (U ⊓ V) := μ.modular' U V

/-- The measure of the whole space is bounded. -/
def Finite : Prop := (μ ⊤).Bounded

variable {μ}

theorem Finite.bounded (fin : μ.Finite) (U : X) : (μ U).Bounded := fin.mono (μ.mono le_top)

/-- Passing from `x` up to `y` adds no measure, so it adds none inside `z`. -/
theorem inf_le_of_le (fin : μ.Finite) {x y : X} (h : x ≤ y) (l : μ y ≤ μ x) (z : X) :
    μ (y ⊓ z) ≤ μ (x ⊓ z) := by
  refine LowerReal.le_of_add_le_add_left (fin.bounded x) ?_
  rw [μ.modular]
  refine LowerReal.add_mono ((μ.mono (sup_le h inf_le_left)).trans l) (μ.mono ?_)
  exact le_inf inf_le_left (inf_le_right.trans inf_le_right)

theorem sup_le_of_le (fin : μ.Finite) {x y : X} (h : x ≤ y) (l : μ y ≤ μ x) (z : X) :
    μ (y ⊔ z) ≤ μ (x ⊔ z) := by
  refine LowerReal.le_of_add_le_add (fin.bounded (y ⊓ z)) ?_
  rw [← μ.modular]
  refine (LowerReal.add_mono l le_rfl).trans ?_
  rw [μ.modular]
  exact LowerReal.add_mono le_rfl (μ.mono (inf_le_inf_right z h))

/-- **The random part.** Two opens are identified when they differ by a set of
measure zero. -/
def ran (μ : LowerValuation X) (fin : μ.Finite) : SigmaSublocale X where
  rel U V := μ (U ⊔ V) ≤ μ (U ⊓ V)
  equiv :=
    { refl := fun U => by rw [sup_idem, inf_idem]
      symm := fun {U V} h => by rwa [sup_comm, inf_comm]
      trans := fun {U V W} h k => by
        have h1 : μ (V ⊔ W) ≤ μ V := k.trans (μ.mono inf_le_left)
        have h2 := sup_le_of_le fin le_sup_left h1 U
        have h3 : μ V ≤ μ (V ⊓ W) := (μ.mono le_sup_left).trans k
        have h4 := inf_le_of_le fin inf_le_left h3 U
        calc μ (U ⊔ W) ≤ μ (V ⊔ W ⊔ U) := μ.mono
              (sup_le le_sup_right (le_sup_right.trans le_sup_left))
          _ ≤ μ (V ⊔ U) := h2
          _ ≤ μ (V ⊓ U) := by rwa [sup_comm V, inf_comm V]
          _ ≤ μ (V ⊓ W ⊓ U) := h4
          _ ≤ μ (U ⊓ W) := μ.mono (le_inf inf_le_right (inf_le_left.trans inf_le_right)) }
  inf_congr {U U' V V'} h k := by
    have h1 := inf_le_of_le fin (inf_le_left.trans le_sup_left) h (V ⊔ V')
    have h2 := inf_le_of_le fin (inf_le_left.trans le_sup_left) k (U ⊓ U')
    calc μ (U ⊓ V ⊔ U' ⊓ V') ≤ μ ((U ⊔ U') ⊓ (V ⊔ V')) := μ.mono
          (sup_le (inf_le_inf le_sup_left le_sup_left) (inf_le_inf le_sup_right le_sup_right))
      _ ≤ μ (U ⊓ U' ⊓ (V ⊔ V')) := h1
      _ ≤ μ ((V ⊔ V') ⊓ (U ⊓ U')) := by rw [inf_comm]
      _ ≤ μ (V ⊓ V' ⊓ (U ⊓ U')) := h2
      _ ≤ μ (U ⊓ V ⊓ (U' ⊓ V')) := by rw [inf_comm, inf_inf_inf_comm]
  σSup_congr {f g} h := by
    let lo := partialSup fun i => f i ⊓ g i
    let hi := partialSup fun i => f i ⊔ g i
    have both (n : ℕ) : lo n ≤ hi n ∧ μ (hi n) ≤ μ (lo n) := by
      induction n with
      | zero => exact ⟨le_rfl, le_rfl⟩
      | succ n ih =>
        have le : f n ⊓ g n ≤ f n ⊔ g n := inf_le_left.trans le_sup_left
        refine ⟨sup_le_sup ih.1 le, (sup_le_of_le fin ih.1 ih.2 _).trans ?_⟩
        rw [sup_comm]
        refine (sup_le_of_le fin le (h n) _).trans ?_
        rw [sup_comm]
        exact le_rfl
    intro n k hk
    have e : σSup f ⊔ σSup g ≤ σSup hi := by
      rw [σSup_partialSup]
      exact sup_le (σSup_le_σSup fun _ => le_sup_left) (σSup_le_σSup fun _ => le_sup_right)
    obtain ⟨i, hi⟩ := μ.cont' hi (fun _ => le_sup_left) n k (μ.mono e _ _ hk)
    refine μ.mono ?_ _ _ ((both i).2 _ _ hi)
    refine (le_σSup lo i).trans ?_
    rw [σSup_partialSup]
    exact le_inf (σSup_le_σSup fun _ => inf_le_left) (σSup_le_σSup fun _ => inf_le_right)

variable (μ) in
/-- An open of full measure. -/
def Full (U : X) : Prop := μ ⊤ ≤ μ U

/-- **The neighbourhoods of the random part are the opens of full measure.** -/
theorem ran_le_openSub_iff (fin : μ.Finite) {U : X} : ran μ fin ≤ openSub U ↔ Full μ U := by
  rw [le_openSub_iff]
  change μ (⊤ ⊔ U) ≤ μ (⊤ ⊓ U) ↔ _
  rw [top_sup_eq, top_inf_eq, Full]

/-- On a fitted space, a sublocale contains the random part exactly when all
its open neighbourhoods have full measure. -/
theorem ran_le_iff (fin : μ.Finite) (fit : IsFitted X) {Z : SigmaSublocale X} :
    ran μ fin ≤ Z ↔ ∀ U, Z ≤ openSub U → Full μ U :=
  ⟨fun h _ hU => (ran_le_openSub_iff fin).mp (h.trans hU),
    fun h => fit _ _ fun U hU => (ran_le_openSub_iff fin).mpr (h U hU)⟩

variable (μ)

/-- The open has measure at most `2 ^ (-n)`. -/
def Small (n : ℕ) (U : X) : Prop := ¬ (μ U).lt n 1

/-- A sublocale with arbitrarily small open neighbourhoods. -/
def Null (Z : SigmaSublocale X) : Prop := ∀ n, ∃ U, Z ≤ openSub U ∧ Small μ n U

/-- Some fraction bounds the measure of the open and is strictly below the
measure of the whole space. -/
def LessThanFull (U : X) : Prop := ∃ n k, ¬ (μ U).lt n k ∧ (μ ⊤).lt n k

/-- Some open neighbourhood has less than full measure. -/
def Deficient (Z : SigmaSublocale X) : Prop := ∃ U, Z ≤ openSub U ∧ LessThanFull μ U

variable {μ}

theorem Null.mono {Y Z : SigmaSublocale X} (h : Null μ Z) (le : Y ≤ Z) : Null μ Y :=
  fun n => (h n).imp fun _ k => ⟨le.trans k.1, k.2⟩

theorem LessThanFull.not_full {U : X} (h : LessThanFull μ U) : ¬ Full μ U := by
  obtain ⟨n, k, hU, ht⟩ := h
  exact fun full => hU (full _ _ ht)

/-- A deficient sublocale does not contain the random part. -/
theorem Deficient.not_ran_le (fin : μ.Finite) {Z : SigmaSublocale X} (h : Deficient μ Z) :
    ¬ ran μ fin ≤ Z := by
  obtain ⟨U, hU, less⟩ := h
  exact fun le => less.not_full ((ran_le_openSub_iff fin).mp (le.trans hU))

end LowerValuation
end Constructive
