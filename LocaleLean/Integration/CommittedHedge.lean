/-
Copyright (c) 2026 LocaleLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LocaleLean contributors
-/
import LocaleLean.Integration.BettingStrategies

/-! # What if the hedge must be chosen first?

In the resale game a hedge chosen before the residual position is
announced works exactly when the opposite bet has full price. The
counterplay uses the best available certificate against the hedge.
-/

open scoped ENNReal
namespace LocaleLean.Integration.Conditioning.Bets
open SigmaValuation Book
noncomputable section
universe u
variable {B : Type u} [SigmaFrame B] [hc : ComplementedLattice B]
  {p : SigmaValuation B} [IsProbabilityValuation p] {c : B → ℝ≥0∞}
local instance : BooleanAlgebra B := DistribLattice.booleanAlgebraOfComplemented _

/-- C is fixed independently of D. Only E and the positive bid can
respond to the choice of D. -/
def Committed (p : SigmaValuation B) [IsProbabilityValuation p] (c : B → ℝ≥0∞)
    (A : B) : Prop :=
  ∃ C, c C = p C ∧ Funds p A C ∧ ∀ D, c D = p D → p D < p (D ⊔ A) →
    ∃ E bid, ResaleTrade p c A D C E bid

omit hc in
private theorem adds (A D : B) : p D < p (D ⊔ A) ↔ ¬ ticket p A ≤ ticket p D :=
  adds_iff (Reduction.faithful p) (ticket p A) (ticket p D)

/-- Solvency puts a precise upper bound on the ticket the desk can sell. -/
theorem releases_limit (D C E : B) :
    Releases p D C E ↔ ticket p E ≤ ticket p (D ⊔ Cᶜ) := by
  have pair := map_compl_pair (ticket p) (isCompl_compl (x := C))
  rw [releases_iff, SigmaFrameHom.map_sup, pair.le_sup_right_iff_inf_left_le, ← map_inf]
  exact ⟨fun e => not_not.mp ((adds (E ⊓ C) D).not.mp (not_lt.mpr e.le)),
    fun le => le_antisymm (le_of_not_gt fun lt => (adds _ _).mp lt le) (p.mono le_sup_left)⟩

/-- The largest sale price available on the second desk is exactly the
certified price of D or the failure of C. Subtract p D for the sale proceeds. -/
theorem Pricing.best_sale (h : Pricing p c) {D : B} (hd : c D = p D) (C : B) :
    IsGreatest {r | ∃ E, c E = p E ∧ Releases p D C E ∧ p (D ⊔ E) = r} (c (D ⊔ Cᶜ)) := by
  have upper (E) (he : c E = p E) (rel : Releases p D C E) : p (D ⊔ E) ≤ c (D ⊔ Cᶜ) := by
    have le := (releases_limit D C E).mp rel
    apply (h.best _).1
    refine ⟨_, (h.pair hd he).1, (implied _ _).mpr ?_, rfl⟩
    rw [SigmaFrameHom.map_sup]
    exact sup_le ((ticket p).monotone le_sup_left) le
  constructor
  · obtain ⟨E, he, sub, eq⟩ := (h.attained (D ⊔ Cᶜ)).1
    have rel := (releases_limit D C E).mpr ((implied _ _).mp sub)
    exact ⟨E, he, rel, le_antisymm (upper E he rel) (eq.ge.trans (p.mono le_sup_right))⟩
  rintro _ ⟨E, he, rel, rfl⟩
  exact upper E he rel

/-- At a specified hedge, a positive bid works exactly below the best net proceeds. -/
theorem Pricing.bid_iff (h : Pricing p c) {A D C : B} (hd : c D = p D)
    (full : c C = p C) (first : Funds p A C) {bid : ℝ} (pos : 0 < bid) :
    (∃ E, ResaleTrade p c A D C E bid) ↔ bid < (c (D ⊔ Cᶜ)).toReal - (p D).toReal := by
  constructor
  · rintro ⟨E, win⟩
    have le := (h.best_sale hd C).2 ⟨E, win.extension, win.second, rfl⟩
    have fin := ne_top_of_le_ne_top (p.measure_ne_top _) (h.discount (D ⊔ Cᶜ))
    exact win.margin.trans_le (sub_le_sub (ENNReal.toReal_mono fin le) le_rfl)
  intro lt
  obtain ⟨E, he, rel, eq⟩ := (h.best_sale hd C).1
  exact ⟨E, full, he, pos, by rw [eq]; exact lt, first, rel⟩

/-- If D is the best full-price claim against C, a spread that can be
financed from the remainder of the bond cannot command any premium. -/
theorem Pricing.blocks (h : Pricing p c) {C D E : B} (hd : c D = p D)
    (sub : p (D ⊓ Cᶜ) = p D) (best : p D = c Cᶜ)
    (he : c E = p E) (rel : Releases p D C E) : p (D ⊔ E) ≤ p D := by
  have e : ticket p (D ⊔ Cᶜ) = ticket p Cᶜ := by
    rw [SigmaFrameHom.map_sup, sup_eq_right.mpr ((implied _ _).mp sub)]
  exact ((h.best_sale hd C).2 ⟨E, he, rel, rfl⟩).trans_eq ((h.agree e).trans best.symm)

/-- A legal hedge with an unobservable opposite always exposes a
countermove. It is enough to name the best certificate against C. -/
theorem Pricing.counter (h : Pricing p c) {A C : B} (bad : c Aᶜ ≠ p Aᶜ)
    (full : c C = p C) (first : Funds p A C) :
    ∃ D, c D = p D ∧ p D < p (D ⊔ A) ∧ ∀ E bid, ¬ ResaleTrade p c A D C E bid := by
  obtain ⟨D, hd, sub, best⟩ := (h.attained Cᶜ).1
  refine ⟨D, hd, (adds A D).mpr ?_, ?_⟩
  · intro le
    have s := le.trans ((implied _ _).mp sub)
    have pair := map_compl_pair (ticket p) (isCompl_compl (x := C))
    have top : ticket p A ⊔ ticket p C = ⊤ :=
      (one_iff (Reduction.faithful p) (ticket p (A ⊔ C))).mp ((funds_iff A C).mp first)
    have ac : IsCompl (ticket p A) (ticket p C) :=
      ⟨pair.symm.disjoint.mono_left s, codisjoint_iff.mpr top⟩
    have e := (map_compl_pair (ticket p) (isCompl_compl (x := A))).right_unique ac
    exact bad ((h.agree e).trans (full.trans (congrArg (Reduction.mass p) e.symm)))
  intro E bid t
  have le := h.blocks hd sub best t.extension t.second
  exact (sub_pos.mp (t.positive.trans t.margin)).not_ge
    (ENNReal.toReal_mono (p.measure_ne_top _) le)

theorem Pricing.committed_iff (h : Pricing p c) {A : B} (ha : c A = p A) :
    Committed p c A ↔ c Aᶜ = p Aᶜ := by
  constructor
  · rintro ⟨C, full, first, reply⟩
    by_contra bad
    obtain ⟨D, hd, lt, stop⟩ := h.counter bad full first
    obtain ⟨E, bid, win⟩ := reply D hd lt
    exact stop E bid win
  intro full
  have first : Funds p A Aᶜ :=
    funds_of_cover (by rw [sup_compl_eq_top, IsProbabilityValuation.measure_top])
  refine ⟨Aᶜ, full, first, ?_⟩
  intro D _ lt
  have gap := sub_pos.mpr ((ENNReal.toReal_lt_toReal (p.measure_ne_top _)
    (p.measure_ne_top _)).mpr lt)
  exact ⟨A, _, full, ha, half_pos gap, half_lt_self gap, first,
    (releases_iff _ _ _).mpr (by rw [inf_compl_eq_bot, sup_bot_eq])⟩

/-- Under coverage, moving the hedge before the challenge for every
full-price A forces every quote to equal the ordinary probability. -/
theorem Pricing.all_committed_iff (h : Pricing p c) (cov : Coverage p c) :
    (∀ A, c A = p A → Committed p c A) ↔ c = p := by
  constructor
  · intro all
    funext A
    obtain ⟨f, hf, rfl⟩ := h.closed_cover cov A
    apply h.full_join
    intro n
    simpa only [compl_compl] using (h.committed_iff (hf n)).mp (all _ (hf n))
  intro eq A ha
  exact (h.committed_iff ha).mpr (congrFun eq _)

end
end LocaleLean.Integration.Conditioning.Bets
