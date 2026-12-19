/-
Copyright (c) 2026 LocaleLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LocaleLean contributors
-/
import LocaleLean.Integration.DutchBook

/-! # A two-ticket game with no settlement operator as input

The holder of a certificate for A chooses supporting evidence U. The
writer pays the ordinary ticket U. Trade the opposite ordinary ticket
at the same time. Either side can lock in the price difference.

A dealer has to defend both sides. When buying certificates the dealer
chooses the evidence in advance, before a trader chooses a side or claim.
-/

open scoped ENNReal
namespace LocaleLean.Integration.Conditioning.Bets
open SigmaValuation Book
noncomputable section
universe u
variable {B : Type u} [SigmaFrame B]

/-- Evidence can be assembled by finite AND and OR. It requires no
complements or countable operations. -/
inductive Evidence (p c : B → ℝ≥0∞) : B → Prop
  | sure : Evidence p c ⊤
  | full {U} : c U = p U → Evidence p c U
  | both {U V} : Evidence p c U → Evidence p c V → Evidence p c (U ⊓ V)
  | either {U V} : Evidence p c U → Evidence p c V → Evidence p c (U ⊔ V)

def Supports (p c : B → ℝ≥0∞) (A U : B) := Evidence p c U ∧ p (U ⊓ A) = p U

variable {p : SigmaValuation B} [IsProbabilityValuation p] {c : B → ℝ≥0∞}

/-- Buy a certified claim paying U and short the ordinary claim on U.
The reversed trade has the negative of this gain. -/
def matched (p : SigmaValuation B) [IsProbabilityValuation p] (c : B → ℝ≥0∞)
    (A U : B) (T : Events p) : ℝ :=
  (pay p (ticket p U) T - (c A).toReal * cash p T) -
  (pay p (ticket p U) T - (p U).toReal * cash p T)

def SafeDelivery (p : SigmaValuation B) [IsProbabilityValuation p]
    (c : B → ℝ≥0∞) (d : B → B) : Prop :=
  (∀ A, Supports p c A (d A)) ∧
  (∀ A, ¬ Sure p (fun T => -matched p c A (d A) T)) ∧
  ∀ A U, Supports p c A U → ¬ Sure p (matched p c A U)

def DealerStrategy (p : SigmaValuation B) [IsProbabilityValuation p] (c : B → ℝ≥0∞) : Prop :=
  (∀ A, c A ≠ ⊤) ∧ ∃ d, SafeDelivery p c d

theorem long_iff (fin : ∀ A, c A ≠ ⊤) (A U : B) :
    Sure p (matched p c A U) ↔ c A < p U := by
  rw [← ENNReal.toReal_lt_toReal (fin _) (p.measure_ne_top _)]
  constructor
  · intro h
    have a := h.positive
    rw [matched, cash_top] at a
    linarith
  intro lt
  refine ⟨_, sub_pos.mpr lt, fun T => le_of_eq ?_⟩
  unfold matched
  ring

theorem short_iff (fin : ∀ A, c A ≠ ⊤) (A U : B) :
    Sure p (fun T => -matched p c A U T) ↔ p U < c A := by
  rw [← ENNReal.toReal_lt_toReal (p.measure_ne_top _) (fin _)]
  constructor
  · intro h
    have a := h.positive
    simp only [matched, cash_top] at a
    linarith
  intro lt
  refine ⟨_, sub_pos.mpr lt, fun T => le_of_eq ?_⟩
  unfold matched
  ring

theorem Pricing.evidence (h : Pricing p c) {U : B} (e : Evidence p c U) : c U = p U := by
  induction e with
  | sure => exact h.sure.trans IsProbabilityValuation.measure_top.symm
  | full u => exact u
  | both _ _ ih ik => exact (h.pair ih ik).2
  | either _ _ ih ik => exact (h.pair ih ik).1

theorem implied (A U : B) :
    p (U ⊓ A) = p U ↔ ticket p U ≤ ticket p A := by
  have eq : p (U ⊓ A) = p U ↔ ticket p (U ⊓ A) = ticket p U :=
    ⟨fun h => Reduction.faithful p _ _ ((ticket p).monotone inf_le_left) h,
      congrArg (Reduction.mass p)⟩
  rw [eq, map_inf, inf_eq_left]

theorem dealer_iff : DealerStrategy p c ↔ Pricing p c := by
  constructor
  · rintro ⟨fin, d, legal, short, long⟩
    have upper (A U) (h : Supports p c A U) : p U ≤ c A :=
      le_of_not_gt fun lt => long A U h ((long_iff fin A U).mpr lt)
    have eq (A) : c A = p (d A) :=
      le_antisymm (le_of_not_gt fun lt => short A ((short_iff fin A _).mpr lt))
        (upper _ _ (legal A))
    have fixed (U) (e : Evidence p c U) : c U = p U := by
      have sub := (legal U).2
      exact le_antisymm ((eq U).le.trans (sub.ge.trans (p.mono inf_le_right)))
        (upper _ _ ⟨e, congrArg p (inf_idem _)⟩)
    refine ⟨(fixed ⊤ .sure).trans IsProbabilityValuation.measure_top, ?_, ?_⟩
    · intro A D
      have a := (implied A _).mp (legal A).2
      have b := (implied D _).mp (legal D).2
      rw [eq A, eq D, p.modular]
      apply add_le_add
      · apply upper
        refine ⟨.either (legal A).1 (legal D).1, (implied _ _).mpr ?_⟩
        rw [SigmaFrameHom.map_sup, SigmaFrameHom.map_sup]
        exact sup_le_sup a b
      · apply upper
        refine ⟨.both (legal A).1 (legal D).1, (implied _ _).mpr ?_⟩
        rw [map_inf, map_inf]
        exact inf_le_inf a b
    intro A
    apply IsGreatest.isLUB
    refine ⟨⟨_, fixed _ (legal A).1, (legal A).2, (eq A).symm⟩, ?_⟩
    rintro _ ⟨U, full, sub, rfl⟩
    exact upper _ _ ⟨.full full, sub⟩
  intro h
  have fin (A) := ne_top_of_le_ne_top (p.measure_ne_top A) (h.discount A)
  choose d full sub price using fun A => (h.attained A).1
  refine ⟨fin, d, fun A => ⟨.full (full A), sub A⟩, ?_, ?_⟩
  · exact fun A win => ((short_iff fin A _).mp win).ne (price A)
  intro A U legal win
  exact ((long_iff fin A U).mp win).not_ge
    ((h.best A).1 ⟨_, h.evidence legal.1, legal.2, rfl⟩)

/-- The two-ticket protocol and the market with arbitrary signed stakes
and a published interior have the same defensible price boards. -/
theorem dealer_iff_defensible : DealerStrategy p c ↔ Defensible p c :=
  dealer_iff.trans defensible_iff.symm

end
end LocaleLean.Integration.Conditioning.Bets
