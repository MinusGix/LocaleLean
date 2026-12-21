/-
Copyright (c) 2026 LocaleLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LocaleLean contributors
-/

import LocaleLean.Integration.FiniteAcquisition
import LocaleLean.Integration.UniformDigits

/-! # Choosing a filtration for specified continuous prices

A faithful finite observer has a generating filtration exactly when
it is regular with a countable basis. After countably many prices
are specified, more finite tests on the very same observer suffice
for uniform convergence on every bounded finite report. A joint
cover exists precisely when the prices are locally bounded on the
same patches.
-/

open scoped LocaleIntegral
namespace LocaleLean.Integration.ObservationFiltration
open SigmaValuation SigmaCompleteLattice Certification Conditioning Reals
open SigmaSublocale (IsFitted)
noncomputable section
universe u v
variable {X : Type u} [SigmaFrame X] {μ : SigmaValuation X}
  [IsFiniteValuation μ] (faith : Random.IsFaithful μ)

theorem exists_generating_iff (faith : Random.IsFaithful μ) :
    (∃ F : ObservationFiltration μ, F.Generates) ↔ HasBasis X ∧ IsRegularσFrame X := by
  classical
  constructor
  · rintro ⟨_, g⟩
    exact ⟨g.basis, g.regular⟩
  rintro ⟨⟨B, detect⟩, reg⟩
  choose C eq using fun i => MeasuredCut.regular faith (B i)
  let D (k : ℕ) := C k.unpair.1 k.unpair.2
  let F : ObservationFiltration μ :=
    ⟨fun _ => Observation.bit faith ⊤, fun _ => Observation.self_refines _⟩
  let G := adjoin faith F D
  refine ⟨G, fun U => ?_⟩
  let W (k) := if (D k).elt ≤ U then (D k).elt else ⊥
  have sub (i j) (le : B i ≤ U) : (C i j).elt ≤ σSup W := by
    have h := ((le_σSup (fun k => (C i k).elt) j).trans (eq i).le).trans le
    simpa only [W, D, Nat.unpair_pair, ite_eq_left h] using le_σSup W (Nat.pair i j)
  refine ⟨W, le_antisymm (σSup_le _ _ ?_) ?_, fun k => ?_⟩
  · intro i
    unfold W
    split
    · assumption
    exact bot_le
  · by_contra bad
    obtain ⟨i, le, miss⟩ := detect _ _ bad
    exact miss ((eq i).ge.trans (σSup_le _ _ (fun j => sub i j le)))
  change G.FiniteTest (W k)
  unfold W
  split
  · exact adjoin_test faith F D k
  exact G.finite_bot

variable {ι : Type v} [Countable ι] (F : ObservationFiltration μ)
  {f : ι → C X} {x : ι → L¹ₗ μ}

include faith in
/-- Make every rational pair of cuts separable at finite time.
Exact comparisons are unnecessary. -/
theorem adapt (f : ι → C X) :
    ∃ G : ObservationFiltration μ, F.Subordinate G ∧
      ∀ i, G.Resolves ⊤ (fun q => f i (upperRay q)) := by
  rcases isEmpty_or_nonempty ι with emp | ne
  · exact ⟨F, .refl _, fun i => isEmptyElim i⟩
  let I := {v : ι × ℚ × ℚ // v.2.1 < v.2.2}
  have : Nonempty I := ⟨⟨(ne.some, 0, 1), zero_lt_one⟩⟩
  choose K lo hi using fun v : I => MeasuredCut.between faith
    (CompletelyBelow.map (f v.val.1) (CozeroScale.ray_above v.property))
  obtain ⟨G, le, test, _⟩ := adjoin_family faith F K
  refine ⟨G, le, fun i p q lt => ?_⟩
  let v : I := ⟨(i, p, q), lt⟩
  exact Separates.of_finite (test v) (lo v) (hi v)

variable {F}

def JointlyBounded (f : ι → C X) : Prop :=
  ∃ W : ℕ → X, σSup W = ⊤ ∧ ∀ j i, ∃ a b, W j ≤ f i (gen a b)

def CommonPrices (F : ObservationFiltration μ) (x : ι → L¹ₗ μ) : Prop :=
  ∃ W : ℕ → X, σSup W = ⊤ ∧ ∀ j i,
    TailLaw.On (fun k => F.swings (F.prices (x i)) (1 / (k+1 : ℝ))) SigmaFrameHom.id (W j)

omit [Countable ι] in
theorem CommonPrices.bounded (h : F.CommonPrices x) (g : F.Generates) (fit : IsFitted X)
    (faith : Random.IsFaithful μ) (rep : ∀ i, (x i).Represents (f i)) : JointlyBounded f := by
  obtain ⟨W, cov, on⟩ := h
  exact ⟨W, cov, fun j i =>
    ((g.on_iff_realOn fit faith (rep i) _).mp (on j i)).uniformOn.bounded⟩

include faith in
theorem Generates.adapt_common (g : F.Generates) (rep : ∀ i, (x i).Represents (f i))
    (bounded : JointlyBounded f) :
    ∃ G : ObservationFiltration μ, F.Subordinate G ∧ G.CommonPrices x := by
  obtain ⟨G, le, ok⟩ := adapt faith F f
  obtain ⟨W, cov, small⟩ := bounded
  obtain ⟨V, full, sub⟩ := g.finite_cover cov
  refine ⟨G, le, V, full, fun j i => ?_⟩
  obtain ⟨fv, n, inc⟩ := sub j
  obtain ⟨a, b, bound⟩ := small n i
  have sep : G.Resolves (V j) (fun q => f i (upperRay q)) :=
    fun p q lt => (ok i p q lt).restrict le_top
  exact ((sep.uniformOn (inc.trans bound)).realOn
    (subordinate_iff.mp le _ fv) (rep i)).cauchy (G.martingale_prices _)

include faith in
theorem Generates.adapt_iff (g : F.Generates) (fit : IsFitted X)
    (rep : ∀ i, (x i).Represents (f i)) :
    (∃ G : ObservationFiltration μ, F.Subordinate G ∧ G.CommonPrices x) ↔ JointlyBounded f := by
  refine ⟨?_, g.adapt_common faith rep⟩
  rintro ⟨G, le, ok⟩
  exact ok.bounded (le.generates g) fit faith rep

include faith in
/-- For bounded prices the same chosen filtration gives global
uniform convergence for every member of the family. -/
theorem adapt_bounded (F : ObservationFiltration μ)
    (rep : ∀ i, (x i).Represents (f i))
    (bounds : ∀ i, ∃ a b, f i (gen a b) = ⊤) :
    ∃ G : ObservationFiltration μ, F.Subordinate G ∧
      ∀ i, G.RealOn (G.prices (x i)) (f i) SigmaFrameHom.id ⊤ := by
  obtain ⟨G, le, ok⟩ := adapt faith F f
  refine ⟨G, le, fun i => ?_⟩
  obtain ⟨a, b, full⟩ := bounds i
  exact ((ok i).uniformOn full.ge).realOn G.finite_top (rep i)

include faith in
/-- For one payoff the only obstruction to obtaining some common
cover by changing the filtration is representability on the observer. -/
theorem Generates.adapt_single_iff (g : F.Generates) (fit : IsFitted X) (y : L¹ₗ μ) :
    (∃ G : ObservationFiltration μ, F.Subordinate G ∧ G.CommonDeadlines (G.prices y)) ↔
      ∃ f : C X, y.Represents f := by
  constructor
  · rintro ⟨G, le, ok⟩
    exact ((le.generates g).prices_iff_continuous fit faith y).mp ok.local_cauchy
  rintro ⟨u, rep⟩
  have bound : JointlyBounded (fun _ : Unit => u) := by
    obtain ⟨p, q, cov, _⟩ := short_intervals (show (0 : ℝ) < 1 by norm_num)
    refine ⟨fun i => u (gen (p i) (q i)), ?_, fun i _ => ⟨_, _, le_rfl⟩⟩
    rw [← u.map_σSup, cov, u.map_top]
  obtain ⟨G, le, W, full, ok⟩ := g.adapt_common faith (x := fun _ : Unit => y)
    (fun _ => rep) bound
  exact ⟨G, le, W, full, fun i => ok i ()⟩

include faith in
theorem Generates.adapt_single (g : F.Generates) (fit : IsFitted X) {y : L¹ₗ μ}
    (ok : F.LocallyCauchy (F.prices y) SigmaFrameHom.id) :
    ∃ G : ObservationFiltration μ, F.Subordinate G ∧ G.CommonDeadlines (G.prices y) :=
  (g.adapt_single_iff faith fit y).mpr ((g.prices_iff_continuous fit faith y).mp ok)

end
end LocaleLean.Integration.ObservationFiltration
