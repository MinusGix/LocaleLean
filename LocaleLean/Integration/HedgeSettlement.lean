/-
Copyright (c) 2026 LocaleLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LocaleLean contributors
-/
import LocaleLean.Integration.DutchBook

/-! # Solvency of hedges, tested without sample outcomes

The first desk must fund a unit bond using a claim and a hedge. The
second must fund a call spread from the part of the bond left after
paying the hedge. Both requirements hold on every settlement region.
-/

namespace LocaleLean.Integration.Conditioning.Bets.Book
open SigmaValuation
noncomputable section
universe u
variable {B : Type u} [SigmaFrame B] {p : SigmaValuation B} [IsProbabilityValuation p]

theorem pay_mono {X Y : Events p} (le : X ≤ Y) (T : Events p) :
    pay p X T ≤ pay p Y T :=
  ENNReal.toReal_mono ((Reduction.mass p).measure_ne_top _) <|
    (Reduction.mass p).mono (inf_le_inf_right _ le)

theorem pay_top_left (T : Events p) : pay p ⊤ T = cash p T := by
  rw [pay, top_inf_eq, cash]

theorem cash_nonneg (T : Events p) : 0 ≤ cash p T := ENNReal.toReal_nonneg

theorem pay_le_cash (X T : Events p) : pay p X T ≤ cash p T :=
  (pay_mono le_top T).trans_eq (pay_top_left T)

theorem le_of_paid {X Y : Events p} (h : cash p X ≤ pay p Y X) : X ≤ Y := by
  have e : Reduction.mass p X ≤ Reduction.mass p (Y ⊓ X) :=
    (ENNReal.toReal_le_toReal ((Reduction.mass p).measure_ne_top _)
      ((Reduction.mass p).measure_ne_top _)).mp h
  exact ((Reduction.faithful p _ _ inf_le_right
    (le_antisymm ((Reduction.mass p).mono inf_le_right) e)).ge.trans inf_le_left)

theorem pay_balance (X Y T : Events p) :
    pay p X T + pay p Y T = pay p (X ⊔ Y) T + pay p (X ⊓ Y) T := by
  let m := Reduction.mass p
  unfold pay
  rw [← ENNReal.toReal_add (m.measure_ne_top _) (m.measure_ne_top _),
    m.modular, ENNReal.toReal_add (m.measure_ne_top _) (m.measure_ne_top _),
    inf_sup_right, inf_inf_inf_comm, inf_idem]

/-- The two long positions finance a unit bond. -/
def Funds (p : SigmaValuation B) [IsProbabilityValuation p] (A C : B) : Prop :=
  ∀ T, cash p T ≤ pay p (ticket p A) T + pay p (ticket p C) T

/-- The short spread sells the combined win and buys back the base D.
The desk holds one bond and owes the hedge C. -/
def Releases (p : SigmaValuation B) [IsProbabilityValuation p] (D C E : B) : Prop :=
  ∀ T, pay p (ticket p (D ⊔ E)) T - pay p (ticket p D) T ≤
    cash p T - pay p (ticket p C) T

theorem funds_of_cover {A C : B} (cover : p (A ⊔ C) = 1) : Funds p A C := by
  have h : ticket p A ⊔ ticket p C = ⊤ :=
    (one_iff (Reduction.faithful p) (ticket p (A ⊔ C))).mp cover
  intro T
  rw [pay_balance, h, pay_top_left]
  exact le_add_of_nonneg_right ENNReal.toReal_nonneg

theorem funds_iff [hc : ComplementedLattice B] (A C : B) :
    Funds p A C ↔ p (A ⊔ C) = 1 := by
  refine ⟨fun h => ?_, funds_of_cover⟩
  let X := ticket p A ⊔ ticket p C
  obtain ⟨T, d⟩ := (boolean p hc).exists_isCompl X
  have zero {Z : Events p} (le : Z ≤ X) : pay p Z T = 0 := by
    rw [pay, (d.disjoint.mono_left le).eq_bot, SigmaValuation.map_bot, ENNReal.toReal_zero]
  have t := h T
  rw [zero le_sup_left, zero le_sup_right, add_zero] at t
  have sub : T ≤ ⊥ := le_of_paid (by
    rw [pay, bot_inf_eq, SigmaValuation.map_bot, ENNReal.toReal_zero]
    exact t)
  apply (one_iff (Reduction.faithful p) (ticket p (A ⊔ C))).mpr
  have eq := d.sup_eq_top
  rwa [bot_unique sub, sup_bot_eq] at eq

theorem releases_iff (D C E : B) :
    Releases p D C E ↔ p (D ⊔ (E ⊓ C)) = p D := by
  have key : p (D ⊔ (E ⊓ C)) = p D ↔ ticket p E ⊓ ticket p C ≤ ticket p D := by
    change Reduction.mass p (ticket p D ⊔ (ticket p E ⊓ ticket p C)) =
      Reduction.mass p (ticket p D) ↔ _
    exact ⟨fun e => le_sup_right.trans (Reduction.faithful p _ _ le_sup_left e.symm).ge,
      fun le => congrArg (Reduction.mass p) (sup_eq_left.mpr le)⟩
  rw [key]
  constructor
  · intro h
    let T := ticket p E ⊓ ticket p C
    have paid {Z : Events p} (le : T ≤ Z) : pay p Z T = cash p T := by
      rw [pay, inf_eq_right.mpr le, cash]
    have t := h T
    rw [paid (show T ≤ ticket p (D ⊔ E) from
      inf_le_left.trans ((ticket p).monotone le_sup_right)),
      paid inf_le_right] at t
    exact le_of_paid (by linarith)
  intro le T
  have sub : ticket p (D ⊔ E) ⊓ ticket p C ≤ ticket p D := by
    rw [SigmaFrameHom.map_sup, inf_sup_right]
    exact sup_le inf_le_left le
  have h := (pay_balance (ticket p (D ⊔ E)) (ticket p C) T).le.trans
    (add_le_add (pay_le_cash _ _) (pay_mono sub T))
  linarith

/-- The two desks together lock in exactly the cash spread less the bid
as a uniform lower bound. This holds independently of the two prices. -/
def resaleNet (p : SigmaValuation B) [IsProbabilityValuation p] (A D E : B)
    (bid : ℝ) (T : Events p) : ℝ :=
  pay p (ticket p A) T - (pay p (ticket p (D ⊔ E)) T - pay p (ticket p D) T) +
    ((p (D ⊔ E)).toReal - (p D).toReal - bid) * cash p T

theorem resale_sure {A D C E : B} {bid : ℝ} (first : Funds p A C)
    (second : Releases p D C E) (pos : bid < (p (D ⊔ E)).toReal - (p D).toReal) :
    Sure p (resaleNet p A D E bid) := by
  refine ⟨_, sub_pos.mpr pos, fun T => ?_⟩
  unfold resaleNet
  linarith [first T, second T]

end
end LocaleLean.Integration.Conditioning.Bets.Book
