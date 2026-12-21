/-
Copyright (c) 2026 LocaleLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LocaleLean contributors
-/

import LocaleLean.Integration.CauchyCriterion
import LocaleLean.Reals.Spatiality

/-! # When continuity of the limiting price gives local deadlines

A quote is trapped between the endpoints of any interval containing
the payoff throughout its cell. When the filtration generates the
opens, this gives local convergence to every represented payoff.
For uniformly integrable martingales on a faithful fitted base this
is an equivalence.
-/

open scoped LocaleIntegral Topology
namespace LocaleLean.Integration
open SigmaValuation SigmaCompleteLattice Conditioning Reals Filter
open SigmaSublocale (IsFitted)
noncomputable section
universe u
variable {X : Type u} [SigmaFrame X] {μ : SigmaValuation X} [IsFiniteValuation μ]
  {x : L¹ₗ μ} {f : C X}

theorem Observation.quote_of_interval (P : Observation μ) (rep : x.Represents f)
    {p q : ℚ} {i : P.Index} (sub : P.cell i ≤ f (gen p q)) :
    (p : ℝ) ≤ P.quote x i ∧ P.quote x i ≤ (q : ℝ) := by
  rw [gen_eq_upperRay_inf_lowerRay, f.map_inf, le_inf_iff] at sub
  have pos := P.weight_pos i
  constructor <;> apply le_of_mul_le_mul_right _ pos <;> rw [P.quote_mul]
  · exact rep.on_upperRay sub.1
  exact rep.on_lowerRay sub.2

namespace ObservationFiltration
variable {F : ObservationFiltration μ} {s : ℕ → L¹ₗ μ}

theorem short_intervals {t : ℝ} (pos : 0 < t) :
    ∃ p q : ℕ → ℚ, σSup (fun i => gen (p i) (q i)) = ⊤ ∧
      ∀ i, (q i : ℝ) - (p i : ℝ) < t := by
  let I := {u : ℚ × ℚ // (u.2 : ℝ) - (u.1 : ℝ) < t}
  have : Nonempty I := ⟨⟨(0, 0), by simpa using pos⟩⟩
  obtain ⟨e, onto⟩ := exists_surjective_nat I
  refine ⟨fun i => (e i).1.1, fun i => (e i).1.2, toOpens_injective ?_, fun i => (e i).2⟩
  rw [toOpens.map_σSup, toOpens.map_top]
  apply top_unique
  intro x _
  change x ∈ ⨆ i, toOpens (gen (e i).1.1 (e i).1.2)
  obtain ⟨p, lo, lt⟩ := exists_rat_btwn (show x - t/2 < x by linarith)
  obtain ⟨q, gt, hi⟩ := exists_rat_btwn (show x < x + t/2 by linarith)
  obtain ⟨i, eq⟩ := onto ⟨(p, q), by dsimp; linarith⟩
  apply TopologicalSpace.Opens.mem_iSup.mpr
  refine ⟨i, ?_⟩
  rw [eq, toOpens_gen]
  exact ⟨lt, gt⟩

/-- On a patch recognized at time N every later cell meeting the
patch lies inside it. Thus one interval controls all its quotes. -/
theorem within_of_interval (rep : x.Represents f)
    {U : X} {N : ℕ} (dec : (F.atTime N).Decides U)
    {p q : ℚ} (sub : U ≤ f (gen p q)) {t : ℝ} (short : (q : ℝ) - (p : ℝ) < t)
    (pos : 0 < t) :
    F.Within (F.prices x) f SigmaFrameHom.id U t := by
  refine ⟨N, fun n le i => ?_⟩
  rw [prices, Observation.quote_condExp]
  rcases dec.mono (F.refine le) i with inside | miss
  · obtain ⟨lo, hi⟩ := (F.atTime n).quote_of_interval rep (inside.trans sub)
    exact ⟨p, q, by linarith, by linarith, inf_le_right.trans sub⟩
  obtain ⟨a, l, _⟩ := exists_rat_btwn (sub_lt_self ((F.atTime n).quote x i) pos)
  obtain ⟨d, _, r⟩ := exists_rat_btwn (lt_add_of_pos_right ((F.atTime n).quote x i) pos)
  exact ⟨a, d, l, r, miss.le_bot.trans bot_le⟩

/-- Only finite detectability of the intervals of this particular
readout is needed here. -/
theorem local_of_observable (rep : x.Represents f)
    (obs : ∀ p q, F.Observable (f (gen p q))) :
    F.LocallyConverges (F.prices x) f SigmaFrameHom.id := by
  intro t pos
  obtain ⟨p, q, cover, short⟩ := short_intervals pos
  choose W eq seen using fun i => obs (p i) (q i)
  let V (k : ℕ) := W k.unpair.1 k.unpair.2
  have full : σSup V = ⊤ := by
    apply top_unique
    rw [← f.map_top, ← cover, f.map_σSup]
    apply σSup_le
    intro i
    rw [← eq i]
    apply σSup_le
    intro j
    simpa only [V, Nat.unpair_pair] using le_σSup V (Nat.pair i j)
  refine ⟨V, full, fun k => ?_⟩
  obtain ⟨n, dec⟩ := seen k.unpair.1 k.unpair.2
  apply within_of_interval rep dec _ (short k.unpair.1) pos
  exact (le_σSup _ k.unpair.2).trans (eq _).le

theorem Generates.local_of_continuous (gen : F.Generates) (rep : x.Represents f) :
    F.LocallyConverges (F.prices x) f SigmaFrameHom.id :=
  local_of_observable rep fun _ _ => gen _

theorem Generates.fixed (gen : F.Generates) (x : L¹ₗ μ) : F.condExp x = x :=
  SignedLayer.ext fun U => F.integralOn_condExp x (gen U)

theorem Generates.represents (gen : F.Generates)
    (fit : IsFitted X) (faith : Random.IsFaithful μ)
    (ok : F.LocallyCauchy (F.prices x) SigmaFrameHom.id) :
    ∃ f : C X, x.Represents f ∧ F.LocallyConverges (F.prices x) f SigmaFrameHom.id ∧
      ∀ V, F.RealOn (F.prices x) f SigmaFrameHom.id V ↔
        TailLaw.On (fun k => F.swings (F.prices x) (1 / (k+1 : ℝ))) SigmaFrameHom.id V := by
  obtain ⟨f, v, cov, iff⟩ := ok.version fit fit faith (fun _ => rfl)
    (F.martingale_prices x) (gen.fixed x) (F.prices_almostUniformly x)
  obtain ⟨g, _⟩ := v.choose_spec.2
  exact ⟨f, ⟨g, SignedLayer.ext (v.integralOn g)⟩, cov, iff⟩

/-- For a generating sequence of reports, local Cauchy certificates
at each requested precision are exactly continuous representability
of the underlying class on the original observer. -/
theorem Generates.prices_iff_continuous (gen : F.Generates)
    (fit : IsFitted X) (faith : Random.IsFaithful μ) (x : L¹ₗ μ) :
    F.LocallyCauchy (F.prices x) SigmaFrameHom.id ↔ ∃ f : C X, x.Represents f := by
  constructor
  · intro ok
    obtain ⟨f, rep, _⟩ := gen.represents fit faith ok
    exact ⟨f, rep⟩
  rintro ⟨f, rep⟩
  exact (gen.local_of_continuous rep).cauchy (F.martingale_prices x)

theorem Martingale.local_iff_continuous (mart : F.Martingale s) (ui : F.UniformlyIntegrable s)
    (gen : F.Generates) (fit : IsFitted X) (faith : Random.IsFaithful μ) :
    F.LocallyCauchy s SigmaFrameHom.id ↔
      ∃ (x : L¹ₗ μ) (f : C X), Tendsto s atTop (𝓝 x) ∧ x.Represents f := by
  obtain ⟨x, lim, rfl⟩ := mart.converges ui
  rw [gen.prices_iff_continuous fit faith]
  constructor
  · rintro ⟨f, rep⟩
    exact ⟨x, f, lim, rep⟩
  rintro ⟨y, f, lim', rep⟩
  exact ⟨f, tendsto_nhds_unique lim lim' ▸ rep⟩

/-- The existence of separate deadlines is independent of which
generating sequence is used to price the same integrable payoff. -/
theorem Generates.local_iff (a : F.Generates) {G : ObservationFiltration μ}
    (g : G.Generates) (fit : IsFitted X) (faith : Random.IsFaithful μ) (x : L¹ₗ μ) :
    F.LocallyCauchy (F.prices x) SigmaFrameHom.id ↔
      G.LocallyCauchy (G.prices x) SigmaFrameHom.id :=
  (a.prices_iff_continuous fit faith x).trans (g.prices_iff_continuous fit faith x).symm

end ObservationFiltration
end
end LocaleLean.Integration
