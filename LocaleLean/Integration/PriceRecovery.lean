/-
Copyright (c) 2026 LocaleLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LocaleLean contributors
-/
import LocaleLean.Integration.NumericalRepresentation

/-! # Recovering ordinary prices from certified prices alone

For every bet, take decreasing sequences of bets whose infimum is that bet.
The greatest limit of their certified prices is the ordinary price, even
before identifying tickets with the same payout almost surely.
-/

open scoped ENNReal
namespace LocaleLean.Integration.Conditioning.Bets
open SigmaValuation SigmaCompleteLattice
noncomputable section
universe u
variable {B : Type u} [SigmaFrame B]

/-- The possible limiting prices for successively tighter bets. -/
def limits (c : B → ℝ≥0∞) (A : B) : Set ℝ≥0∞ :=
  {r | ∃ f : ℕ → B, Antitone f ∧ IsGLB (Set.range f) A ∧ (⨅ n, c (f n)) = r}

def recover (c : B → ℝ≥0∞) (A : B) := sSup (limits c A)

variable [hc : ComplementedLattice B] {p : SigmaValuation B}
  [IsProbabilityValuation p] {c : B → ℝ≥0∞}

local instance : BooleanAlgebra B := DistribLattice.booleanAlgebraOfComplemented _

theorem complement (p : SigmaValuation B) [IsProbabilityValuation p] (A : B) :
    p Aᶜ = 1 - p A := by
  apply Eq.symm
  apply ENNReal.sub_eq_of_eq_add (p.measure_ne_top A)
  rw [← p.map_sup_of_disjoint isCompl_compl.symm.inf_eq_bot, isCompl_compl.symm.sup_eq_top,
    IsProbabilityValuation.measure_top]

/-- Continuity from above of the ordinary price. -/
theorem decreasing_limit (p : SigmaValuation B) [IsProbabilityValuation p]
    {f : ℕ → B} {A : B} (anti : Antitone f) (glb : IsGLB (Set.range f) A) :
    (⨅ n, p (f n)) = p A := by
  let g := fun n => (f n)ᶜ
  have inc : Monotone g := fun _ _ le => compl_le_compl (anti le)
  have eq : (σSup g)ᶜ = A := by
    refine le_antisymm (glb.2 ?_) ?_
    · rintro _ ⟨n, rfl⟩
      exact (compl_le_compl (le_σSup g n)).trans (compl_compl _).le
    rw [← compl_le_compl_iff_le, compl_compl]
    exact σSup_le _ _ fun n => compl_le_compl (glb.1 (Set.mem_range_self n))
  calc
    _ = ⨅ n, 1 - p (g n) := iInf_congr fun n => by rw [← complement, show (g n)ᶜ = _ from
      compl_compl (f n)]
    _ = p (σSup g)ᶜ := by rw [complement, p.σcontinuous inc, ENNReal.sub_iSup ENNReal.one_ne_top]
    _ = p A := congrArg p eq

/-- Lift closed pieces from the probability algebra and repair the null
remainder so that their union is literally A on the original tickets. -/
theorem Pricing.closed_cover (h : Pricing p c) (cov : Coverage p c) (A : B) :
    ∃ f : ℕ → B, (∀ n, c (f n)ᶜ = p (f n)ᶜ) ∧ σSup f = A := by
  let hp := Reduction.faithful p
  let hb := boolean p hc
  have hd := (pull_pricing h.descend).mpr h
  let I := hd.interior hp
  have price : h.descend = quotePrice (Reduction.mass p) I := funext (hd.price hp)
  have dense := (coverage_iff hp hb I).mp (price ▸ (pull_coverage h.descend).mpr cov)
  obtain ⟨U, F, pairs, join⟩ := (I.closedDense_iff hp hb).mp dense (ticket p A)
  choose V hv using fun n => onto p (F n)
  let D := σSup V
  have eq : ticket p D = ticket p A := by
    unfold D
    rw [SigmaFrameHom.map_σSup, funext hv, join]
  let f := fun n => (A ⊓ V n) ⊔ (A ⊓ Dᶜ)
  have lifted (n) : ticket p (f n) = F n := by
    have le := (le_σSup F n).trans join.le
    have zero := (map_compl_pair (ticket p) (isCompl_compl (x := D))).inf_eq_bot
    rw [eq] at zero
    unfold f
    rw [SigmaFrameHom.map_sup, map_inf (ticket p), map_inf (ticket p), zero, sup_bot_eq,
      hv, inf_eq_right.mpr le]
  refine ⟨f, fun n => ?_, ?_⟩
  · have a := map_compl_pair (ticket p) (isCompl_compl (x := f n))
    rw [lifted] at a
    have e := a.symm.left_unique (pairs n).2
    change h.descend (ticket p (f n)ᶜ) = Reduction.mass p (ticket p (f n)ᶜ)
    rw [price, e]
    exact (full_iff hp I).mpr (pairs n).1
  · unfold f
    rw [← σSup_sup_eq, ← SigmaFrame.inf_σSup_eq]
    exact sup_inf_inf_compl

theorem Tests.closed_cover (h : Tests p c) (A : B) :
    ∃ f : ℕ → B, (∀ n, c (f n)ᶜ = p (f n)ᶜ) ∧ σSup f = A :=
  h.toPricing.closed_cover h.coverage A

/-- Coverage alone suffices for full-price approximation under the pricing rules. -/
theorem Pricing.tighten (h : Pricing p c) (cov : Coverage p c) (A : B) :
    ∃ f : ℕ → B, Antitone f ∧ IsGLB (Set.range f) A ∧ ∀ n, c (f n) = p (f n) := by
  obtain ⟨g, full, join⟩ := h.closed_cover cov Aᶜ
  let f := fun n => (partialSup g n)ᶜ
  have eq : σSup (partialSup g) = Aᶜ := (σSup_eq_σSup_partialSup g).symm.trans join
  refine ⟨f, fun _ _ le => compl_le_compl (partialSup_mono g le), ⟨?_, ?_⟩, ?_⟩
  · rintro _ ⟨n, rfl⟩
    unfold f
    rw [← compl_le_compl_iff_le, compl_compl]
    exact (le_σSup _ _).trans eq.le
  · intro D hd
    rw [← compl_le_compl_iff_le, ← eq]
    exact σSup_le _ _ fun n => (compl_compl _).ge.trans
      (compl_le_compl (hd (Set.mem_range_self n)))
  · intro n
    unfold f
    induction n with
    | zero => rw [partialSup_zero, compl_bot, h.sure, IsProbabilityValuation.measure_top]
    | succ n ih =>
      rw [partialSup_succ, compl_sup]
      exact (h.pair (full n) ih).2

theorem Tests.tighten (h : Tests p c) (A : B) :
    ∃ f : ℕ → B, Antitone f ∧ IsGLB (Set.range f) A ∧ ∀ n, c (f n) = p (f n) :=
  h.toPricing.tighten h.coverage A

include hc in
theorem Tests.greatest_limit (h : Tests p c) (A : B) : IsGreatest (limits c A) (p A) := by
  obtain ⟨f, anti, glb, e⟩ := h.tighten A
  refine ⟨⟨f, anti, glb, (iInf_congr e).trans (decreasing_limit p anti glb)⟩, ?_⟩
  rintro _ ⟨g, down, inf, rfl⟩
  exact (iInf_mono fun _ => h.toPricing.discount _).trans_eq (decreasing_limit p down inf)

include hc in
theorem Tests.recover_price (h : Tests p c) : recover c = p :=
  funext fun A => (h.greatest_limit A).isLUB.sSup_eq

include hc in
theorem Tests.unique_dominating (h : Tests p c) (q : SigmaValuation B)
    [IsProbabilityValuation q] (dom : ∀ A, c A ≤ q A) : p = q := by
  have le (A) : p A ≤ q A := by
    obtain ⟨f, anti, glb, e⟩ := h.tighten A
    rw [← decreasing_limit p anti glb, ← decreasing_limit q anti glb]
    exact iInf_mono fun n => (e n).ge.trans (dom _)
  apply SigmaValuation.ext
  intro A
  refine le_antisymm (le A) ?_
  have a := le Aᶜ
  rw [← compl_compl A, complement q Aᶜ, complement p Aᶜ]
  exact tsub_le_tsub_left a _

include hc in
/-- A bet has full price precisely when every decreasing approximation
has the correct limiting certified price. -/
theorem Tests.full_iff_limits (h : Tests p c) (A : B) :
    c A = p A ↔ ∀ r ∈ limits c A, r = c A := by
  constructor
  · rintro e _ ⟨f, anti, glb, rfl⟩
    refine le_antisymm ((h.greatest_limit A).2 ⟨f, anti, glb, rfl⟩ |>.trans e.ge) ?_
    exact le_iInf fun n => h.toPricing.mono (glb.1 (Set.mem_range_self n))
  exact fun all => (all _ (h.greatest_limit A).1).symm

include hc in
/-- Comparing two valid certified prices already forces agreement of
the underlying ordinary laws. -/
theorem Tests.same_law (h : Tests p c) {q : SigmaValuation B} [IsProbabilityValuation q]
    {d : B → ℝ≥0∞} (k : Tests q d) (le : c ≤ d) : p = q :=
  h.unique_dominating q fun A => (le A).trans (k.toPricing.discount A)

include hc in
/-- A test on the certified table alone, with no existential ordinary law. -/
theorem certified_iff (c : B → ℝ≥0∞) :
    Ordinary (recover c) ∧ Tests (recover c) c ↔
      ∃ (p : SigmaValuation B) (_ : IsProbabilityValuation p), Realized p c := by
  constructor
  · intro h
    obtain ⟨p, prob, _, r⟩ := (pair_iff hc _ _).mp h
    exact ⟨p, prob, r⟩
  rintro ⟨p, prob, r⟩
  have h := (numerical_iff hc).mpr r
  rw [h.recover_price]
  exact ⟨ordinary p, h⟩

end
end LocaleLean.Integration.Conditioning.Bets
