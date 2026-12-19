/-
Copyright (c) 2026 LocaleLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LocaleLean contributors
-/
import LocaleLean.Integration.ObservationBoundary

/-! # Certified bets on a probability algebra

All the price tests use just the prices of bets and their Boolean combinations.
The supremum in the pricing rule is automatically attained. No countable
continuity is imposed on certified prices.
-/

open scoped ENNReal
namespace LocaleLean.Integration.Conditioning.Bets
open SigmaValuation SigmaCompleteLattice
noncomputable section
universe u
variable {B : Type u} [SigmaFrame B]

/-- A full-price ticket covering only wins of A, up to zero ordinary cost. -/
def offers (p c : B → ℝ≥0∞) (A : B) : Set ℝ≥0∞ :=
  {r | ∃ U, c U = p U ∧ p (U ⊓ A) = p U ∧ p U = r}

/-- The three rules characterizing the prices of an interior operator. -/
structure Pricing (p c : B → ℝ≥0∞) : Prop where
  sure : c ⊤ = 1
  portfolio : ∀ A D, c A + c D ≤ c (A ⊔ D) + c (A ⊓ D)
  best : ∀ A, IsLUB (offers p c A) (c A)

/-- Every positive bet can complete a full-price ticket costing less than one. -/
def Coverage (p c : B → ℝ≥0∞) : Prop :=
  ∀ A, 0 < p A → ∃ U, c U = p U ∧ p U < 1 ∧ p (A ⊔ U) = 1

/-- If A adds value to D, a full-price hedge C completes A, while a
full-price ticket E still adds value to D but its overlap with C does not. -/
def Separation (p c : B → ℝ≥0∞) : Prop :=
  ∀ A D, c A = p A → c D = p D → p D < p (D ⊔ A) →
    ∃ C E, c C = p C ∧ c E = p E ∧ p (A ⊔ C) = 1 ∧
      p D < p (D ⊔ E) ∧ p (D ⊔ (E ⊓ C)) = p D

structure Tests (p c : B → ℝ≥0∞) : Prop extends Pricing p c where
  coverage : Coverage p c
  separation : Separation p c

variable {p : SigmaValuation B} {c : B → ℝ≥0∞}

namespace Pricing
variable (h : Pricing p c)

include h in
theorem discount (A : B) : c A ≤ p A := by
  apply (h.best A).2
  rintro _ ⟨U, _, hu, rfl⟩
  exact hu.ge.trans (p.mono inf_le_right)

include h in
theorem mono : Monotone c := by
  intro A D le
  apply (h.best A).2
  rintro _ ⟨U, full, hu, rfl⟩
  exact (h.best D).1 ⟨U, full, le_antisymm (p.mono inf_le_left)
    (hu.ge.trans (p.mono (inf_le_inf_left U le))), rfl⟩

variable [IsProbabilityValuation p]

include h in
theorem pair {A D : B} (a : c A = p A) (d : c D = p D) :
    c (A ⊔ D) = p (A ⊔ D) ∧ c (A ⊓ D) = p (A ⊓ D) := by
  have le := h.portfolio A D
  rw [a, d, p.modular] at le
  refine ⟨le_antisymm (h.discount _) ?_, le_antisymm (h.discount _) ?_⟩
  · exact (ENNReal.add_le_add_iff_right (p.measure_ne_top (A ⊓ D))).mp
      (le.trans (add_le_add le_rfl (h.discount _)))
  · exact (ENNReal.add_le_add_iff_left (p.measure_ne_top (A ⊔ D))).mp
      (le.trans (add_le_add (h.discount _) le_rfl))

include h in
theorem full_join (f : ℕ → B) (hf : ∀ n, c (f n) = p (f n)) :
    c (σSup f) = p (σSup f) := by
  have part (n) : c (partialSup f n) = p (partialSup f n) := by
    induction n with
    | zero =>
      rw [partialSup_zero]
      exact le_antisymm (h.discount _) (by rw [p.map_bot]; exact zero_le)
    | succ n ih =>
      rw [partialSup_succ]
      exact (h.pair (hf n) ih).1
  apply le_antisymm (h.discount _)
  rw [σSup_eq_σSup_partialSup f, p.σcontinuous (partialSup_mono f)]
  exact iSup_le fun n => (part n).ge.trans (h.mono (le_σSup _ _))

include h in
theorem maximum (hp : Random.IsFaithful p) (A : B) :
    ∃ U, (c U = p U ∧ U ≤ A) ∧ ∀ V, c V = p V ∧ V ≤ A → V ≤ U :=
  greatest_of_σSup hp (fun U => c U = p U ∧ U ≤ A)
    ⟨⊥, le_antisymm (h.discount _) (by rw [p.map_bot]; exact zero_le), bot_le⟩
    (fun f hf => ⟨h.full_join f fun n => (hf n).1, σSup_le _ _ fun n => (hf n).2⟩)

variable (hp : Random.IsFaithful p)

def cert (A : B) : B := (h.maximum hp A).choose

theorem spec (A : B) : (c (h.cert hp A) = p (h.cert hp A) ∧ h.cert hp A ≤ A) ∧
    ∀ V, c V = p V ∧ V ≤ A → V ≤ h.cert hp A :=
  (h.maximum hp A).choose_spec

theorem cert_eq (A : B) : h.cert hp A = A ↔ c A = p A := by
  have hs := h.spec hp A
  exact ⟨fun e => by simpa only [e] using hs.1.1,
    fun ha => le_antisymm hs.1.2 (hs.2 A ⟨ha, le_rfl⟩)⟩

theorem price (A : B) : c A = p (h.cert hp A) := by
  have hs := h.spec hp A
  refine le_antisymm ((h.best A).2 ?_) (hs.1.1.ge.trans (h.mono hs.1.2))
  rintro _ ⟨U, full, sub, rfl⟩
  exact p.mono (hs.2 U ⟨full, (hp _ _ inf_le_left sub).ge.trans inf_le_right⟩)

def interior : ObservationInterior B where
  box := h.cert hp
  le A := (h.spec hp A).1.2
  idem A := (h.cert_eq hp _).mpr (h.spec hp A).1.1
  top := (h.cert_eq hp _).mpr (h.sure.trans IsProbabilityValuation.measure_top.symm)
  inf A D := by
    have s := h.spec hp (A ⊓ D)
    have a := h.spec hp A
    have d := h.spec hp D
    exact le_antisymm (le_inf (a.2 _ ⟨s.1.1, s.1.2.trans inf_le_left⟩)
      (d.2 _ ⟨s.1.1, s.1.2.trans inf_le_right⟩))
      (s.2 _ ⟨(h.pair a.1.1 d.1.1).2, inf_le_inf a.1.2 d.1.2⟩)

end Pricing

variable [IsProbabilityValuation p] (hp : Random.IsFaithful p)
  (hc : ComplementedLattice B) (I : ObservationInterior B)

def quotePrice (p : SigmaValuation B) (I : ObservationInterior B) (A : B) := p (I.box A)

omit [IsProbabilityValuation p] in
include hp in
theorem full_iff {A} : quotePrice p I A = p A ↔ I.box A = A :=
  ⟨hp _ _ (I.le A), fun e => congrArg p e⟩

include hp in
theorem pricing : Pricing p (quotePrice p I) where
  sure := by rw [quotePrice, I.top, IsProbabilityValuation.measure_top]
  portfolio A D := by
    unfold quotePrice
    rw [p.modular, I.inf]
    exact add_le_add (p.mono (sup_le (I.mono le_sup_left) (I.mono le_sup_right))) le_rfl
  best A := by
    constructor
    · rintro _ ⟨U, hu, sub, rfl⟩
      exact p.mono (I.greatest ((full_iff hp I).mp hu)
        ((hp _ _ inf_le_left sub).ge.trans inf_le_right))
    exact fun _ h => h ⟨I.box A, (full_iff hp I).mpr (I.idem A),
      congrArg p (inf_eq_left.mpr (I.le A)), rfl⟩

omit [IsProbabilityValuation p] in
include hp in
theorem adds_iff (A D : B) : p D < p (D ⊔ A) ↔ ¬ A ≤ D := by
  constructor
  · intro lt le
    exact lt.ne (congrArg p (sup_eq_left.mpr le).symm)
  intro h
  exact lt_of_le_of_ne (p.mono le_sup_left) fun e =>
    h (le_sup_right.trans (hp _ _ le_sup_left e).ge)

include hp in
theorem one_iff (U : B) : p U = 1 ↔ U = ⊤ :=
  ⟨fun e => hp _ _ le_top (e.trans IsProbabilityValuation.measure_top.symm),
   fun e => e.symm ▸ IsProbabilityValuation.measure_top (μ := p)⟩

include hp hc in
theorem coverage_iff : Coverage p (quotePrice p I) ↔ I.ClosedDense := by
  constructor
  · intro h A ne
    have pos : 0 < p A := pos_of_ne_zero fun e =>
      ne (hp _ _ bot_le (p.map_bot.trans e.symm)).symm
    obtain ⟨U, full, lt, cover⟩ := h A pos
    obtain ⟨F, pair⟩ := hc.exists_isCompl U
    have sub := pair.symm.inf_left_le_of_le_sup_right (a := ⊤) ((one_iff hp _).mp cover).ge
    rw [top_inf_eq] at sub
    refine ⟨U, F, (full_iff hp I).mp full, pair, fun e => lt.ne ((one_iff hp U).mpr ?_), sub⟩
    simpa [e] using pair.sup_eq_top
  intro h A pos
  obtain ⟨U, F, hu, pair, ne, le⟩ := h A (fun e => pos.ne (by rw [e, p.map_bot]))
  refine ⟨U, (full_iff hp I).mpr hu, lt_of_le_of_ne
    ((p.le_map_top _).trans_eq IsProbabilityValuation.measure_top) ?_, (one_iff hp _).mpr ?_⟩
  · intro e
    exact ne (by simpa [(one_iff hp _).mp e] using pair.inf_eq_bot)
  exact top_unique (pair.symm.sup_eq_top.ge.trans (sup_le_sup le le_rfl))

include hp in
theorem separation_iff : Separation p (quotePrice p I) ↔ I.RelativeSeparation := by
  have eq (D Z : B) : p (D ⊔ Z) = p D ↔ Z ≤ D :=
    ⟨fun h => le_sup_right.trans (hp _ _ le_sup_left h.symm).ge,
      fun h => congrArg p (sup_eq_left.mpr h)⟩
  simp only [Separation, ObservationInterior.RelativeSeparation, full_iff hp,
    adds_iff hp, one_iff hp, eq]

include hp hc in
/-- Prices on a faithful probability algebra admit a unique representing
observation logic exactly when they satisfy the numerical tests. -/
theorem tests_iff : Tests p c ↔
    ∃! I : ObservationInterior B, I.Arises p ∧ ∀ A, c A = quotePrice p I A := by
  constructor
  · intro h
    let J := h.toPricing.interior hp
    have e : c = quotePrice p J := funext (h.toPricing.price hp)
    refine ⟨J, ⟨(J.arises_iff hp hc).mpr ⟨(coverage_iff hp hc J).mp (e ▸ h.coverage),
      (separation_iff hp J).mp (e ▸ h.separation)⟩, congrFun e⟩, ?_⟩
    rintro K ⟨_, hk⟩
    have b := (K.box_eq_iff_mass J hp).mpr (fun A => (hk A).symm.trans (congrFun e A))
    revert b
    generalize J = L
    cases K
    cases L
    exact fun e => by cases e; rfl
  rintro ⟨J, ⟨ha, prices⟩, _⟩
  rw [funext prices]
  obtain ⟨d, s⟩ := (J.arises_iff hp hc).mp ha
  exact ⟨pricing hp J, (coverage_iff hp hc J).mpr d, (separation_iff hp J).mpr s⟩
end
end LocaleLean.Integration.Conditioning.Bets
