/-
Copyright (c) 2026 LocaleLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LocaleLean contributors
-/
import LocaleLean.Integration.NumericalRepresentation

/-! # Pointfree Dutch books at the posted prices

A settlement policy says which event pays a certified claim. Ordinary
claims settle on their named events. A book is a finite list of real
stakes. A uniform gain is tested by integrating on every event, including
when there are no points. Any pricing discrepancy gives a two-leg book.
-/

open scoped ENNReal
namespace LocaleLean.Integration.Conditioning.Bets
open SigmaValuation
noncomputable section
universe u
variable {B : Type u} [SigmaFrame B] {p : SigmaValuation B}
  [IsProbabilityValuation p] {c : B → ℝ≥0∞}

namespace Book

/-- A unit payout on X integrated over the settlement region T. -/
def pay (p : SigmaValuation B) [IsProbabilityValuation p] (X T : Events p) : ℝ :=
  (Reduction.mass p (X ⊓ T)).toReal

/-- The value of one unit of cash restricted to T. -/
def cash (p : SigmaValuation B) [IsProbabilityValuation p] (T : Events p) : ℝ :=
  (Reduction.mass p T).toReal

@[simp] theorem cash_top (p : SigmaValuation B) [IsProbabilityValuation p] :
    cash p ⊤ = 1 := by rw [cash, IsProbabilityValuation.measure_top, ENNReal.toReal_one]

@[simp] theorem pay_top (X : Events p) : pay p X ⊤ = cash p X := by
  rw [pay, inf_top_eq, cash]

/-- A strict cash margin common to every settlement region. -/
def Sure (p : SigmaValuation B) [IsProbabilityValuation p] (g : Events p → ℝ) : Prop :=
  ∃ ε : ℝ, 0 < ε ∧ ∀ T, ε * cash p T ≤ g T

theorem Sure.positive {g : Events p → ℝ} (h : Sure p g) : 0 < g ⊤ := by
  obtain ⟨ε, pos, le⟩ := h
  exact pos.trans_le (by simpa using le ⊤)

inductive Stake (B : Type u) where
  | ordinary (A : B) (units : ℝ)
  | certified (A : B) (units : ℝ)

variable (I : ObservationInterior (Events p)) (c : B → ℝ≥0∞)

/-- Negative units are sales. A leg includes the price paid at inception. -/
def leg (T : Events p) : Stake B → ℝ
  | .ordinary A n => n * (pay p (ticket p A) T - (p A).toReal * cash p T)
  | .certified A n => n * (pay p (I.box (ticket p A)) T - (c A).toReal * cash p T)

def net (L : List (Stake B)) (T : Events p) : ℝ := (L.map (leg I c T)).sum

def NoBook : Prop := ∀ L, ¬ Sure p (net I c L)

def value (A : B) := Reduction.mass p (I.box (ticket p A))

theorem fair (eq : ∀ A, c A = value I A) : NoBook I c := by
  intro L win
  have zero (s : Stake B) : leg I c ⊤ s = 0 := by
    cases s with
    | ordinary A n =>
      have a : cash p (ticket p A) = (p A).toReal := rfl
      simp [leg, a]
    | certified A n =>
      have e : (c A).toReal = cash p (I.box (ticket p A)) := congrArg ENNReal.toReal (eq A)
      simp [leg, e]
  have z : net I c L ⊤ = 0 := by
    clear win
    induction L with
    | nil => rfl
    | cons a l ih => simpa only [net, List.map_cons, List.sum_cons, zero, zero_add] using ih
  exact win.positive.ne z.symm

/-- Buy the cheap copy and sell the dear one. The random payoffs cancel
exactly, including on each restricted region. -/
theorem mismatch (fin : ∀ A, c A ≠ ⊤) {A : B} (bad : c A ≠ value I A) :
    ∃ U : B, ∃ n : ℝ, (n = 1 ∨ n = -1) ∧
      Sure p (net I c [.ordinary U n, .certified A (-n)]) := by
  obtain ⟨U, e⟩ := onto p (I.box (ticket p A))
  have eq : p U = value I A := congrArg (fun X => Reduction.mass p X) e
  have ne : (p U).toReal ≠ (c A).toReal := fun h =>
    bad (((ENNReal.toReal_eq_toReal_iff' (p.measure_ne_top U) (fin A)).mp h).symm.trans eq)
  obtain ⟨n, hn, pos⟩ : ∃ n : ℝ, (n = 1 ∨ n = -1) ∧
      0 < n * ((c A).toReal - (p U).toReal) := by
    rcases ne.lt_or_gt with lt | gt
    · exact ⟨1, .inl rfl, by linarith⟩
    · exact ⟨-1, .inr rfl, by linarith⟩
  refine ⟨U, n, hn, _, pos, fun T => le_of_eq ?_⟩
  simp only [net, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, leg, e]
  ring

theorem noBook_iff (fin : ∀ A, c A ≠ ⊤) :
    NoBook I c ↔ ∀ A, c A = value I A := by
  refine ⟨fun safe A => ?_, fair I c⟩
  by_contra bad
  obtain ⟨U, n, _, win⟩ := mismatch I c fin bad
  exact safe _ win

end Book

/-- A dealer posts a policy for settling certificates on event classes.
It must respect truth, repeated certification and conjunction. -/
def Defensible (p : SigmaValuation B) [IsProbabilityValuation p] (c : B → ℝ≥0∞) : Prop :=
  (∀ A, c A ≠ ⊤) ∧ ∃ I : ObservationInterior (Events p), Book.NoBook I c

theorem defensible_iff : Defensible p c ↔ Pricing p c := by
  constructor
  · rintro ⟨fin, I, safe⟩
    rw [funext ((Book.noBook_iff I c fin).mp safe)]
    exact (pull_pricing (quotePrice (Reduction.mass p) I)).mp (pricing (Reduction.faithful p) I)
  intro h
  have hd := (pull_pricing h.descend).mpr h
  let hp := Reduction.faithful p
  exact ⟨fun A => ne_top_of_le_ne_top (p.measure_ne_top A) (h.discount A),
    hd.interior hp, Book.fair _ _ fun A => hd.price hp (ticket p A)⟩

/-- With finite quotes, failure of the first three rules can always be
exposed with two stakes, whatever settlement policy the dealer publishes. -/
theorem two_stakes (fin : ∀ A, c A ≠ ⊤) (bad : ¬ Pricing p c)
    (I : ObservationInterior (Events p)) :
    ∃ A U : B, ∃ n : ℝ, (n = 1 ∨ n = -1) ∧
      Book.Sure p (Book.net I c [.ordinary U n, .certified A (-n)]) := by
  have ne : ¬ ∀ A, c A = Book.value I A := fun e =>
    bad (defensible_iff.mp ⟨fin, I, Book.fair I c e⟩)
  obtain ⟨A, h⟩ := not_forall.mp ne
  exact ⟨A, Book.mismatch I c fin h⟩

end
end LocaleLean.Integration.Conditioning.Bets
