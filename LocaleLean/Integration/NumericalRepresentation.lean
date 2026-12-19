/-
Copyright (c) 2026 LocaleLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LocaleLean contributors
-/
import LocaleLean.Integration.CertifiedBets

/-! # Numerical representation on bets before identifying null differences

An ordinary probability table and a second table satisfying the five
price tests determine a unique interior on the probability algebra.
No separate invariance requirement on the second table is needed.
-/

open scoped ENNReal
namespace LocaleLean.Integration.Conditioning.Bets
open SigmaValuation SigmaCompleteLattice
noncomputable section
universe u
variable {B : Type u} [SigmaFrame B]

/-- Numerical requirements on the ordinary price of binary bets. -/
structure Ordinary (p : B → ℝ≥0∞) : Prop where
  impossible : p ⊥ = 0
  certain : p ⊤ = 1
  mono : Monotone p
  balance : ∀ A D, p A + p D = p (A ⊔ D) + p (A ⊓ D)
  limit : ∀ f : ℕ → B, Monotone f → p (σSup f) = ⨆ n, p (f n)

def Ordinary.law {p : B → ℝ≥0∞} (o : Ordinary p) : SigmaValuation B :=
  ⟨p, o.impossible, o.mono, o.balance, o.limit⟩

instance {p : B → ℝ≥0∞} (o : Ordinary p) : IsProbabilityValuation o.law :=
  ⟨o.certain⟩

variable (p : SigmaValuation B) [IsProbabilityValuation p]

theorem ordinary : Ordinary p :=
  ⟨p.map_bot, IsProbabilityValuation.measure_top, p.mono, p.modular, fun _ => p.σcontinuous⟩

abbrev Events := (Reduction.rel p).Quotient

def ticket : B →σ Events p := SigmaSublocale.Quotient.mkHom _

theorem ticket_eq (A D : B) :
    ticket p A = ticket p D ↔ p A = p (A ⊓ D) ∧ p D = p (A ⊓ D) :=
  SigmaSublocale.Quotient.mk_eq_mk.trans (Random.fullMeasure_rel_iff p A D)

theorem onto : Function.Surjective (ticket p) := by
  intro x
  induction x using SigmaSublocale.Quotient.inductionOn with
  | _ A => exact ⟨A, rfl⟩

theorem boolean (hc : ComplementedLattice B) : ComplementedLattice (Events p) := by
  constructor
  intro a
  obtain ⟨A, rfl⟩ := onto p a
  obtain ⟨D, hd⟩ := hc.exists_isCompl A
  exact ⟨_, map_compl_pair (ticket p) hd⟩

instance : IsProbabilityValuation (Reduction.mass p) :=
  ⟨IsProbabilityValuation.measure_top (μ := p)⟩

variable {p} {c : B → ℝ≥0∞}

theorem Pricing.agree (h : Pricing p c) {A D : B}
    (e : ticket p A = ticket p D) : c A = c D := by
  have eq : offers p c A = offers p c D := by
    ext r
    have same (U : B) : p (U ⊓ A) = p (U ⊓ D) := by
      change Reduction.mass p (ticket p (U ⊓ A)) = Reduction.mass p (ticket p (U ⊓ D))
      rw [map_inf (ticket p), e, map_inf (ticket p)]
    simp only [offers, Set.mem_ofPred_eq, same]
  exact (h.best A).unique (eq.symm ▸ h.best D)

def Pricing.descend (h : Pricing p c) : Events p → ℝ≥0∞ :=
  Quotient.lift c fun _ _ e => h.agree (SigmaSublocale.Quotient.mk_eq_mk.mpr e)

theorem pull_pricing (d : Events p → ℝ≥0∞) :
    Pricing (Reduction.mass p) d ↔ Pricing p (fun A => d (ticket p A)) := by
  have unpack {X : Type u} [SigmaFrame X] (a b : X → ℝ≥0∞) :
      Pricing a b ↔ b ⊤ = 1 ∧ (∀ A D, b A + b D ≤ b (A ⊔ D) + b (A ⊓ D)) ∧
        (∀ A, IsLUB (offers a b A) (b A)) :=
    ⟨fun h => ⟨h.sure, h.portfolio, h.best⟩, fun ⟨s, k, b⟩ => ⟨s, k, b⟩⟩
  have all (P : Events p → Prop) : (∀ x, P x) ↔ ∀ A, P (ticket p A) := (onto p).forall
  have ex (P : Events p → Prop) : (∃ x, P x) ↔ ∃ A, P (ticket p A) := (onto p).exists
  simp only [unpack, offers, all, ex]
  rfl

theorem pull_coverage (d : Events p → ℝ≥0∞) :
    Coverage (Reduction.mass p) d ↔ Coverage p (fun A => d (ticket p A)) := by
  have all (P : Events p → Prop) : (∀ x, P x) ↔ ∀ A, P (ticket p A) := (onto p).forall
  have ex (P : Events p → Prop) : (∃ x, P x) ↔ ∃ A, P (ticket p A) := (onto p).exists
  simp only [Coverage, all, ex]
  rfl

private theorem pull_tests (d : Events p → ℝ≥0∞) :
    Tests (Reduction.mass p) d ↔ Tests p (fun A => d (ticket p A)) := by
  have unpack {X : Type u} [SigmaFrame X] (a b : X → ℝ≥0∞) :
      Tests a b ↔ Pricing a b ∧ Coverage a b ∧ Separation a b :=
    ⟨fun h => ⟨h.toPricing, h.coverage, h.separation⟩, fun ⟨s, c, e⟩ => ⟨s, c, e⟩⟩
  have all (P : Events p → Prop) : (∀ x, P x) ↔ ∀ A, P (ticket p A) := (onto p).forall
  have ex (P : Events p → Prop) : (∃ x, P x) ↔ ∃ A, P (ticket p A) := (onto p).exists
  simp only [unpack, pull_pricing, pull_coverage, Separation, all, ex]
  rfl

/-- The pricing rules force attainment, even on raw tickets. The maximizing
ticket is unique up to a null difference. -/
theorem Pricing.attained (h : Pricing p c) (A : B) :
    IsGreatest (offers p c A) (c A) := by
  let d := h.descend
  have hd := (pull_pricing d).mpr h
  let hp := Reduction.faithful p
  obtain ⟨U, e⟩ := onto p (hd.cert hp (ticket p A))
  have s := (hd.spec hp (ticket p A)).1
  have eq := hd.price hp (ticket p A)
  rw [← e] at s eq
  refine ⟨⟨U, s.1, ?_, eq.symm⟩, (h.best A).1⟩
  change Reduction.mass p (ticket p (U ⊓ A)) = Reduction.mass p (ticket p U)
  rw [map_inf (ticket p), inf_eq_left.mpr s.2]

/-- Once p is a probability, the five tests can use a maximum in place
of a supremum. Only comparisons on individual bets and their finite
combinations occur on the right. -/
theorem tests_iff_max : Tests p c ↔
    c ⊤ = 1 ∧ (∀ A D, c A + c D ≤ c (A ⊔ D) + c (A ⊓ D)) ∧
    (∀ A, IsGreatest (offers p c A) (c A)) ∧ Coverage p c ∧ Separation p c :=
  ⟨fun h => ⟨h.sure, h.portfolio, h.toPricing.attained, h.coverage, h.separation⟩,
    fun ⟨s, k, best, cover, sep⟩ =>
      ⟨⟨s, k, fun A => (best A).isLUB⟩, cover, sep⟩⟩

/-- Equal-price maximizers cover the same wins almost surely. -/
theorem Pricing.unique_ticket (h : Pricing p c) {A U V : B}
    (hu : c U = p U) (su : p (U ⊓ A) = p U) (eu : p U = c A)
    (hv : c V = p V) (sv : p (V ⊓ A) = p V) (ev : p V = c A) :
    ticket p U = ticket p V := by
  have sub : p ((U ⊔ V) ⊓ A) = p (U ⊔ V) := by
    have test (D) (s : p (D ⊓ A) = p D) : ticket p D ≤ ticket p A := by
      have le := Reduction.faithful p (ticket p (D ⊓ A)) (ticket p D)
        ((ticket p).monotone inf_le_left) s
      exact le.ge.trans ((ticket p).monotone inf_le_right)
    change Reduction.mass p (ticket p ((U ⊔ V) ⊓ A)) = Reduction.mass p (ticket p (U ⊔ V))
    rw [map_inf (ticket p), SigmaFrameHom.map_sup, inf_eq_left.mpr (sup_le (test U su) (test V sv))]
  have le : p (U ⊔ V) ≤ c A := (h.best A).1 ⟨_, (h.pair hu hv).1, sub, rfl⟩
  have eq := le_antisymm le (eu.ge.trans (p.mono le_sup_left))
  exact (Reduction.faithful p _ (ticket p (U ⊔ V)) ((ticket p).monotone le_sup_left)
    (eu.trans eq.symm)).trans (Reduction.faithful p _ _ ((ticket p).monotone le_sup_right)
      (ev.trans eq.symm)).symm

/-- A realization uses the entire event algebra modulo null differences
and a fitted report space already equal to its random locale. -/
def Realized (p : SigmaValuation B) [IsProbabilityValuation p] (c : B → ℝ≥0∞) : Prop :=
  ∃ (X : Type u) (_ : SigmaFrame X) (μ : SigmaValuation X),
    IsProbabilityValuation μ ∧ SigmaSublocale.IsFitted X ∧ Random.ran μ = ⊤ ∧
      ∃ q : Presentation μ (Reduction.mass p),
        ∀ A, c A = Reduction.mass p (q.interior (ticket p A))

variable (hc : ComplementedLattice B)

include hc in
theorem numerical_iff : Tests p c ↔ Realized p c := by
  have hp := Reduction.faithful p
  have hb := boolean p hc
  constructor
  · intro h
    let d := h.toPricing.descend
    have hd := (pull_tests d).mpr h
    let I := hd.toPricing.interior hp
    have price : d = quotePrice (Reduction.mass p) I := funext (hd.toPricing.price hp)
    have dense := (coverage_iff hp hb I).mp (price ▸ hd.coverage)
    have sep := (separation_iff hp I).mp (price ▸ hd.separation)
    refine ⟨I.Reports, inferInstance, I.law (Reduction.mass p), inferInstance, I.fitted hp sep,
      I.ran_eq_top hp sep, I.presentation hp hb dense, fun A => ?_⟩
    rw [I.roundtrip]
    exact congrFun price (ticket p A)
  rintro ⟨X, frame, μ, prob, fit, _, q, e⟩
  rw [funext e]
  apply (pull_tests (quotePrice (Reduction.mass p) q.observation)).mp
  exact ⟨pricing hp _, (coverage_iff hp hb _).mpr (q.closed_dense fit),
    (separation_iff hp _).mpr (q.relative_separation fit)⟩

include hc in
/-- The left side uses only two tables of nonnegative prices. -/
theorem pair_iff (P C : B → ℝ≥0∞) :
    Ordinary P ∧ Tests P C ↔
      ∃ (p : SigmaValuation B) (_ : IsProbabilityValuation p), (∀ A, P A = p A) ∧ Realized p C := by
  constructor
  · rintro ⟨o, h⟩
    exact ⟨o.law, inferInstance, fun _ => rfl, (numerical_iff (p := o.law) hc).mp h⟩
  rintro ⟨p, prob, e, h⟩
  rw [funext e]
  exact ⟨ordinary p, (numerical_iff hc).mpr h⟩

end
end LocaleLean.Integration.Conditioning.Bets
