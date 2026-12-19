/-
Copyright (c) 2026 LocaleLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LocaleLean contributors
-/

import LocaleLean.Integration.FiniteTests
import LocaleLean.Integration.StakeInformation

/-! # Uniform convergence and finite approximation of a continuous price

The cells give a uniformity as well as a topology. On a finite-time
report, uniform convergence to a represented payoff is equivalent
to uniform continuity for that uniformity. This gives monotonicity
under acquiring more finite tests and a local compactness criterion.
-/

open scoped LocaleIntegral
namespace LocaleLean.Integration.ObservationFiltration
open SigmaValuation SigmaCompleteLattice Certification Conditioning Reals
open SigmaSublocale (IsFitted)
noncomputable section
universe u
variable {X : Type u} [SigmaFrame X] {μ : SigmaValuation X}
  {F G : ObservationFiltration μ} {V W : X} {f : C X}

/-- At every resolution a single finite stage confines the payoff
on each relative cell to an interval shorter than the tolerance. -/
def UniformOn (F : ObservationFiltration μ) (f : C X) (V : X) : Prop :=
  ∀ t : ℝ, 0 < t → ∃ n, ∀ i, ∃ p q : ℚ, (q : ℝ) - (p : ℝ) < t ∧
    (F.atTime n).cell i ⊓ V ≤ f (gen p q)

/-- A common cover with one deadline at each accuracy on each member. -/
def CommonDeadlines (F : ObservationFiltration μ) (s : ℕ → L¹ₗ μ) : Prop :=
  ∃ W : ℕ → X, σSup W = ⊤ ∧ ∀ i,
    TailLaw.On (fun k => F.swings s (1 / (k+1 : ℝ))) SigmaFrameHom.id (W i)

theorem UniformOn.mono (ok : F.UniformOn f W) (le : V ≤ W) : F.UniformOn f V := by
  intro t pos
  obtain ⟨n, bounds⟩ := ok t pos
  refine ⟨n, fun i => ?_⟩
  obtain ⟨p, q, short, sub⟩ := bounds i
  exact ⟨p, q, short, (inf_le_inf_left _ le).trans sub⟩

theorem UniformOn.refine (ok : F.UniformOn f V) (r : F.Subordinate G) : G.UniformOn f V := by
  intro t pos
  obtain ⟨n, bounds⟩ := ok t pos
  obtain ⟨m, sub⟩ := r n
  refine ⟨m, fun i => ?_⟩
  obtain ⟨j, le⟩ := sub i
  obtain ⟨p, q, short, u⟩ := bounds j
  exact ⟨p, q, short, (inf_le_inf_right _ le).trans u⟩

theorem RealOn.uniformOn {s : ℕ → L¹ₗ μ}
    (ok : F.RealOn s f SigmaFrameHom.id V) : F.UniformOn f V := by
  intro t pos
  obtain ⟨n, bounds⟩ := ok (t/2) (by positivity)
  refine ⟨n, fun i => ?_⟩
  obtain ⟨p, q, a, b, sub⟩ := bounds n le_rfl i
  exact ⟨p, q, by linarith only [a, b], sub⟩

theorem CommonDeadlines.local_cauchy {s : ℕ → L¹ₗ μ}
    (ok : F.CommonDeadlines s) : F.LocallyCauchy s SigmaFrameHom.id := by
  obtain ⟨W, cov, on⟩ := ok
  exact fun k => ⟨W, cov, fun i => on i k⟩

theorem LocallyCauchy.on_wayBelow {s : ℕ → L¹ₗ μ}
    (ok : F.LocallyCauchy s SigmaFrameHom.id) [CountableSubcoverProperty X]
    (compact : WayBelow V ⊤) :
    TailLaw.On (fun k => F.swings s (1 / (k+1 : ℝ))) SigmaFrameHom.id V := by
  intro k
  obtain ⟨U, cov, off⟩ := ok k
  obtain ⟨n, sub⟩ := wayBelow_iff.mp compact (partialSup U) (partialSup_mono U)
    (cov.ge.trans (σSup_eq_σSup_partialSup U).le)
  let A := F.swings s (1 / (k+1 : ℝ))
  have anti : Antitone A := swings_antitone _ _ _
  have good (m) : ∃ N, A N ⊓ partialSup U m = ⊥ := by
    induction m with
    | zero => exact ⟨0, by simp⟩
    | succ m ih =>
      obtain ⟨i, a⟩ := off m
      obtain ⟨j, b⟩ := ih
      refine ⟨max i j, ?_⟩
      rw [partialSup_succ, inf_sup_left]
      apply bot_unique
      exact sup_le ((inf_le_inf_right _ (anti (le_max_left i j))).trans a.le)
        ((inf_le_inf_right _ (anti (le_max_right i j))).trans b.le)
  obtain ⟨N, h⟩ := good n
  exact ⟨N, bot_unique ((inf_le_inf_left _ sub).trans h.le)⟩

theorem LocallyCauchy.common_of_locallyCompact {s : ℕ → L¹ₗ μ}
    (ok : F.LocallyCauchy s SigmaFrameHom.id) [CountableSubcoverProperty X]
    (lc : LocallyCompact X) : F.CommonDeadlines s := by
  obtain ⟨W, full, compact⟩ := lc.cover
  exact ⟨W, full, fun i => ok.on_wayBelow (compact i)⟩

variable [IsFiniteValuation μ] {x : L¹ₗ μ}

/-- A short interval for a whole cell controls all future quotes on
that cell. Finite detectability of the patch is used here. -/
theorem UniformOn.realOn (ok : F.UniformOn f V) (fv : F.FiniteTest V)
    (rep : x.Represents f) : F.RealOn (F.prices x) f SigmaFrameHom.id V := by
  intro t pos
  obtain ⟨n, bounds⟩ := ok t pos
  obtain ⟨m, dec⟩ := fv
  refine ⟨max n m, fun l ge i => ?_⟩
  rw [prices, Observation.quote_condExp]
  rcases dec.mono (F.refine (le_of_max_le_right ge)) i with inside | miss
  · obtain ⟨j, le⟩ := F.refine (le_of_max_le_left ge) i
    obtain ⟨p, q, short, sub⟩ := bounds j
    have cell := (le_inf le inside).trans sub
    obtain ⟨lo, hi⟩ := (F.atTime l).quote_of_interval rep cell
    exact ⟨p, q, by linarith, by linarith, inf_le_left.trans cell⟩
  obtain ⟨a, low, _⟩ := exists_rat_btwn (sub_lt_self ((F.atTime l).quote x i) pos)
  obtain ⟨d, _, high⟩ := exists_rat_btwn (lt_add_of_pos_right ((F.atTime l).quote x i) pos)
  exact ⟨a, d, low, high, miss.le_bot.trans bot_le⟩

theorem Generates.on_iff_realOn (g : F.Generates) (fit : IsFitted X)
    (faith : Random.IsFaithful μ) (rep : x.Represents f) (V : X) :
    TailLaw.On (fun k => F.swings (F.prices x) (1 / (k+1 : ℝ))) SigmaFrameHom.id V ↔
      F.RealOn (F.prices x) f SigmaFrameHom.id V := by
  obtain ⟨y, r, _, ok⟩ := g.represents fit faith
    ((g.local_of_continuous rep).cauchy (F.martingale_prices x))
  rw [rep.unique r faith]
  exact (ok V).symm

theorem Generates.on_iff_uniformOn (g : F.Generates) (fit : IsFitted X)
    (faith : Random.IsFaithful μ) (rep : x.Represents f) (fv : F.FiniteTest V) :
    TailLaw.On (fun k => F.swings (F.prices x) (1 / (k+1 : ℝ))) SigmaFrameHom.id V ↔
      F.UniformOn f V := by
  rw [g.on_iff_realOn fit faith rep]
  exact ⟨RealOn.uniformOn, fun ok => ok.realOn fv rep⟩

omit [IsFiniteValuation μ] in
theorem Generates.finite_cover (g : F.Generates) {W : ℕ → X} (full : σSup W = ⊤) :
    ∃ V : ℕ → X, σSup V = ⊤ ∧ ∀ i, F.FiniteTest (V i) ∧ ∃ j, V i ≤ W j := by
  choose U eq dec using fun j => g (W j)
  let V (k : ℕ) := U k.unpair.1 k.unpair.2
  refine ⟨V, top_unique ?_, fun i => ⟨dec _ _,
    i.unpair.1, (le_σSup _ i.unpair.2).trans (eq _).le⟩⟩
  rw [← full]
  apply σSup_le
  intro j
  rw [← eq j]
  apply σSup_le
  intro i
  simpa only [V, Nat.unpair_pair] using le_σSup V (Nat.pair j i)

/-- A common cover for the martingale exists exactly when the payoff
is locally uniformly continuous for the finite reports. -/
theorem Generates.common_iff (g : F.Generates) (fit : IsFitted X)
    (faith : Random.IsFaithful μ) (rep : x.Represents f) :
    F.CommonDeadlines (F.prices x) ↔
      ∃ V : ℕ → X, σSup V = ⊤ ∧ ∀ i, F.FiniteTest (V i) ∧ F.UniformOn f (V i) := by
  constructor
  · rintro ⟨W, full, ok⟩
    obtain ⟨V, cov, sub⟩ := g.finite_cover full
    refine ⟨V, cov, fun i => ⟨(sub i).1, ?_⟩⟩
    obtain ⟨j, le⟩ := (sub i).2
    exact ((g.on_iff_realOn fit faith rep _).mp (ok j)).uniformOn.mono le
  rintro ⟨V, cov, ok⟩
  exact ⟨V, cov, fun i => (g.on_iff_uniformOn fit faith rep (ok i).1).mpr (ok i).2⟩

/-- This changes the conditional prices, keeping the terminal payoff
and the observable opens fixed. -/
theorem CommonDeadlines.refine (h : F.CommonDeadlines (F.prices x))
    (g : F.Generates) (fit : IsFitted X) (faith : Random.IsFaithful μ)
    (r : F.Subordinate G) : G.CommonDeadlines (G.prices x) := by
  obtain ⟨f, rep⟩ := (g.prices_iff_continuous fit faith x).mp h.local_cauchy
  obtain ⟨V, cov, ok⟩ := (g.common_iff fit faith rep).mp h
  exact ((r.generates g).common_iff fit faith rep).mpr ⟨V, cov, fun i =>
    ⟨subordinate_iff.mp r _ (ok i).1, (ok i).2.refine r⟩⟩

end
end LocaleLean.Integration.ObservationFiltration
