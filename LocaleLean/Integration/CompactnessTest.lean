/-
Copyright (c) 2026 LocaleLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LocaleLean contributors
-/

import LocaleLean.Integration.CompactDecisions
import LocaleLean.Integration.UniformDigits

/-! # One bounded martingale tests local compactness

For every generating filtration there is a single bounded continuous
payoff whose prices converge uniformly on exactly the way-below-top
finite reports. Separate local deadlines always hold. A common cover
exists exactly when the original locale is locally compact.
-/

open scoped LocaleIntegral Topology
namespace LocaleLean.Integration.ObservationFiltration
open SigmaValuation SigmaCompleteLattice Certification Conditioning Reals Filter
open SigmaSublocale (IsFitted)
noncomputable section
universe u
variable {X : Type u} [SigmaFrame X] {μ : SigmaValuation X} [IsFiniteValuation μ]
  {F : ObservationFiltration μ}

/-- A bounded price tests compactness of every finite-time report.
The choice of price is allowed to depend on the filtration. -/
structure CompactnessTest (F : ObservationFiltration μ) (x : L¹ₗ μ)
    (f : NonnegFunction X) : Prop where
  unit : f.toLower ≤ 1
  rep : x.Represents f.toC
  detects : ∀ V, F.FiniteTest V → (F.UniformOn f.toC V ↔ WayBelow V ⊤)

theorem Generates.compactness_test (g : F.Generates) :
    ∃ x f, F.CompactnessTest x f := by
  obtain ⟨D, iff⟩ := g.compact_tests
  obtain ⟨f, unit, code⟩ := Digits.encode (μ := μ) D
  obtain ⟨x, rep⟩ := Digits.represents (μ := μ) unit
  exact ⟨x, f, unit, rep, fun V test => (code F V).trans (iff V test).symm⟩

namespace CompactnessTest
variable {x : L¹ₗ μ} {f : NonnegFunction X} (test : F.CompactnessTest x f)

include test

theorem quoted (n : ℕ) (i : (F.atTime n).Index) :
    (F.atTime n).quote (F.prices x n) i ∈ Set.Icc 0 1 := by
  rw [prices, Observation.quote_condExp]
  exact Digits.quote test.unit test.rep _ _

theorem locally (g : F.Generates) :
    F.LocallyCauchy (F.prices x) SigmaFrameHom.id :=
  (g.local_of_continuous test.rep).cauchy (F.martingale_prices x)

theorem realOn_iff {V} (fv : F.FiniteTest V) :
    F.RealOn (F.prices x) f.toC SigmaFrameHom.id V ↔ WayBelow V ⊤ :=
  ⟨fun ok => (test.detects _ fv).mp ok.uniformOn,
    fun compact => ((test.detects _ fv).mpr compact).realOn fv test.rep⟩

theorem finite_iff (g : F.Generates) (fit : IsFitted X)
    (faith : Random.IsFaithful μ) {V} (fv : F.FiniteTest V) :
    TailLaw.On (fun k => F.swings (F.prices x) (1 / (k+1 : ℝ))) SigmaFrameHom.id V ↔
      WayBelow V ⊤ :=
  (g.on_iff_uniformOn fit faith test.rep fv).trans (test.detects V fv)

theorem common_iff (g : F.Generates) (fit : IsFitted X) (faith : Random.IsFaithful μ) :
    F.CommonDeadlines (F.prices x) ↔ LocallyCompact X := by
  let _ := g.basis.subcover
  let _ := g.regular
  refine ⟨?_, (test.locally g).common_of_locallyCompact⟩
  intro ok
  obtain ⟨V, full, good⟩ := (g.common_iff fit faith test.rep).mp ok
  exact local_of_cover full fun i => (test.detects _ (good i).1).mp (good i).2

end CompactnessTest

/-- A generating sequence on a faithful fitted base tests the entire
promotion property with martingales priced in [0,1]. -/
theorem Generates.locallyCompact_iff_martingales (g : F.Generates)
    (fit : IsFitted X) (faith : Random.IsFaithful μ) :
    LocallyCompact X ↔ ∀ s, F.Martingale s →
      (∀ n i, (F.atTime n).quote (s n) i ∈ Set.Icc 0 1) →
      F.LocallyCauchy s SigmaFrameHom.id → F.CommonDeadlines s := by
  let _ := g.basis.subcover
  refine ⟨fun lc _ _ _ h => h.common_of_locallyCompact lc, fun all => ?_⟩
  obtain ⟨x, _, test⟩ := g.compactness_test
  exact (test.common_iff g fit faith).mp
    (all _ (F.martingale_prices x) test.quoted (test.locally g))

/-- This is also a test by one fixed range of terminal prizes. -/
theorem Generates.locallyCompact_iff_payoffs (g : F.Generates)
    (fit : IsFitted X) (faith : Random.IsFaithful μ) :
    LocallyCompact X ↔ ∀ (f : NonnegFunction X), f.toLower ≤ 1 →
      ∀ x : L¹ₗ μ, x.Represents f.toC → F.CommonDeadlines (F.prices x) := by
  let _ := g.basis.subcover
  refine ⟨fun lc _ _ x rep =>
    ((g.local_of_continuous rep).cauchy (F.martingale_prices x)).common_of_locallyCompact lc,
    fun all => ?_⟩
  obtain ⟨x, f, test⟩ := g.compactness_test
  exact (test.common_iff g fit faith).mp (all f test.unit x test.rep)

/-- If promotion of increasing covers fails, one uniformly integrable
martingale already witnesses the failure with a continuous limit. -/
theorem Generates.counterexample (g : F.Generates)
    (fit : IsFitted X) (faith : Random.IsFaithful μ) (fails : ¬ IncreasingPromotion X) :
    ∃ (s : ℕ → L¹ₗ μ) (x : L¹ₗ μ) (f : NonnegFunction X),
      F.Martingale s ∧ (∀ n i, (F.atTime n).quote (s n) i ∈ Set.Icc 0 1) ∧
      F.UniformlyIntegrable s ∧ Tendsto s atTop (𝓝 x) ∧ x.Represents f.toC ∧
      F.LocallyConverges s f.toC SigmaFrameHom.id ∧ F.divergence s = ⊥ ∧ ¬ F.CommonDeadlines s := by
  let _ := g.regular
  obtain ⟨x, f, test⟩ := g.compactness_test
  refine ⟨_, x, f, F.martingale_prices x, test.quoted, F.uniform_prices x, F.tendsto_prices g x,
    test.rep, g.local_of_continuous test.rep, (test.locally g).divergence_eq_bot, fun common => ?_⟩
  exact fails ((promotion_iff_locallyCompact g.basis).mpr ((test.common_iff g fit faith).mp common))

end
end LocaleLean.Integration.ObservationFiltration
