/-
Copyright (c) 2026 LocaleLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LocaleLean contributors
-/

import LocaleLean.Integration.AdaptedPrices

/-! # Comparing filtrations by local finite decisions

The order on finite tests has a local version. One cover suffices
to read every finite test of the source using finite tests in the
target. This relation is detected by the existence of common
convergence covers for prices. One bounded continuous price for
each source filtration is enough to perform the comparison.
-/

open scoped LocaleIntegral
namespace LocaleLean.Integration.ObservationFiltration
open SigmaValuation SigmaCompleteLattice Certification Reals
open SigmaSublocale (IsFitted)
noncomputable section
universe u
variable {X : Type u} [SigmaFrame X] {μ : SigmaValuation X}
  {F G L : ObservationFiltration μ} {V W U : X}

def LocallySubordinate (F G : ObservationFiltration μ) : Prop :=
  ∃ V : ℕ → X, σSup V = ⊤ ∧
    ∀ i U, F.FiniteTest U → G.FiniteTest (U ⊓ V i)

theorem finiteOn_iff_inf (v : F.FiniteTest V) :
    F.FiniteOn V U ↔ F.FiniteTest (U ⊓ V) := by
  rw [finiteOn_iff]
  constructor
  · rintro ⟨W, w, eq⟩
    exact eq ▸ w.inf v
  exact fun h => ⟨_, h, inf_eq_left.mpr inf_le_right⟩

theorem finiteOn_top_iff : F.FiniteOn ⊤ U ↔ F.FiniteTest U := by
  rw [finiteOn_iff_inf F.finite_top, inf_top_eq]

theorem Subordinate.locally (h : F.Subordinate G) : F.LocallySubordinate G :=
  ⟨fun _ => ⊤, σSup_const _, fun _ U ok => (subordinate_iff.mp h U ok).inf G.finite_top⟩

theorem LocallySubordinate.trans (a : F.LocallySubordinate G)
    (b : G.LocallySubordinate L) : F.LocallySubordinate L := by
  obtain ⟨W, cov, left⟩ := a
  obtain ⟨V, full, right⟩ := b
  refine ⟨_, refine_cover cov (fun _ => V) (fun _ => full), fun i U h => ?_⟩
  rw [← inf_assoc]
  exact right _ _ (left _ U h)

theorem UniformOn.localize {f : C X} (ok : F.UniformOn f W)
    (read : ∀ U, F.FiniteTest U → G.FiniteTest (U ⊓ V)) :
    G.UniformOn f (W ⊓ V) := by
  intro t pos
  obtain ⟨n, bounds⟩ := ok t pos
  let P := F.atTime n
  choose m dec using fun i => read (P.cell i) ⟨n, P.self_refines.decides i⟩
  obtain ⟨k, above⟩ := Finite.exists_le m
  refine ⟨k, fun j => ?_⟩
  let A := (G.atTime k).cell j
  by_cases z : A ⊓ V = ⊥
  · refine ⟨0, 0, by simpa using pos, ?_⟩
    exact (inf_le_inf_left A inf_le_right).trans (z.le.trans bot_le)
  obtain ⟨i, sub⟩ : ∃ i, A ≤ P.cell i ⊓ V := by
    by_contra! bad
    have d (i) : Disjoint A (P.cell i ⊓ V) :=
      (Observation.Decides.mono (dec i) (G.refine (above i)) j).resolve_left (bad i)
    apply z
    conv_lhs => rw [← top_inf_eq V, ← P.cover, Finset.sup_inf_distrib_right,
      Finset.sup_inf_distrib_left]
    exact bot_unique (Finset.sup_le fun i _ => (d i).le_bot)
  obtain ⟨p, q, short, le⟩ := bounds i
  exact ⟨p, q, short, (inf_le_inf (sub.trans inf_le_left) inf_le_left).trans le⟩

variable [IsFiniteValuation μ]

theorem CommonDeadlines.localize {x : L¹ₗ μ} (ok : F.CommonDeadlines (F.prices x))
    (g : F.Generates) (fit : IsFitted X) (faith : Random.IsFaithful μ)
    (h : F.LocallySubordinate G) : G.CommonDeadlines (G.prices x) := by
  obtain ⟨f, rep⟩ := (g.prices_iff_continuous fit faith x).mp ok.local_cauchy
  obtain ⟨W, cov, good⟩ := (g.common_iff fit faith rep).mp ok
  obtain ⟨V, full, read⟩ := h
  refine ⟨_, refine_cover cov (fun _ => V) (fun _ => full), fun i => ?_⟩
  let m := i.unpair.1
  let n := i.unpair.2
  exact (((good m).2.localize (read n)).realOn (read n _ (good m).1) rep).cauchy
    (G.martingale_prices _)

/-- One payoff detects both comparisons with all other presentations.
For the global comparison use uniform convergence on the whole base.
For the local comparison use a common cover. -/
structure PriceTest (F : ObservationFiltration μ) (x : L¹ₗ μ) (f : NonnegFunction X) : Prop where
  unit : f.toLower ≤ 1
  rep : x.Represents f.toC
  test : ∀ (G : ObservationFiltration μ) V,
    G.UniformOn f.toC V ↔ ∀ U, F.FiniteTest U → G.FiniteOn V U

theorem price_test (F : ObservationFiltration μ) : ∃ x f, F.PriceTest x f := by
  obtain ⟨U, test, all⟩ := F.enumerate
  choose K c using fun n => (test n).complemented
  let D (i) : Clopen X := ⟨_, _, c i⟩
  obtain ⟨f, unit, code⟩ := Digits.encode (μ := μ) D
  obtain ⟨x, rep⟩ := Digits.represents (μ := μ) unit
  refine ⟨x, f, unit, rep, fun G V => (code G V).trans ⟨?_, fun h i => h _ (test i)⟩⟩
  intro h W w
  obtain ⟨i, rfl⟩ := all _ w
  exact h i

namespace PriceTest
variable {x : L¹ₗ μ} {f : NonnegFunction X} (t : F.PriceTest x f)
include t

theorem global_iff (G : ObservationFiltration μ) :
    G.RealOn (G.prices x) f.toC SigmaFrameHom.id ⊤ ↔ F.Subordinate G := by
  rw [subordinate_iff]
  constructor
  · exact fun ok U h => finiteOn_top_iff.mp ((t.test G _).mp ok.uniformOn U h)
  intro h
  exact ((t.test G _).mpr (fun U d => finiteOn_top_iff.mpr (h U d))).realOn G.finite_top t.rep

theorem common_iff (g : G.Generates) (fit : IsFitted X) (faith : Random.IsFaithful μ) :
    G.CommonDeadlines (G.prices x) ↔ F.LocallySubordinate G := by
  rw [g.common_iff fit faith t.rep]
  constructor
  · rintro ⟨V, full, ok⟩
    exact ⟨V, full, fun i U h => (finiteOn_iff_inf (ok i).1).mp
      ((t.test G _).mp (ok i).2 _ h)⟩
  rintro ⟨V, full, read⟩
  have finite (i) : G.FiniteTest (V i) := by simpa using read i _ F.finite_top
  exact ⟨V, full, fun i => ⟨finite i, (t.test G _).mpr fun _ h =>
    (finiteOn_iff_inf (finite i)).mpr (read i _ h)⟩⟩

theorem common : F.CommonDeadlines (F.prices x) :=
  ⟨fun _ => ⊤, σSup_const _, fun _ =>
    ((t.global_iff F).mpr (.refl F)).cauchy (F.martingale_prices _)⟩

end PriceTest

theorem locallySubordinate_iff (f : F.Generates) (g : G.Generates)
    (fit : IsFitted X) (faith : Random.IsFaithful μ) :
    F.LocallySubordinate G ↔
      ∀ x, F.CommonDeadlines (F.prices x) → G.CommonDeadlines (G.prices x) := by
  refine ⟨fun le _ ok => ok.localize f fit faith le, fun all => ?_⟩
  obtain ⟨x, _, t⟩ := F.price_test
  exact (t.common_iff g fit faith).mp (all x t.common)

end
end LocaleLean.Integration.ObservationFiltration
