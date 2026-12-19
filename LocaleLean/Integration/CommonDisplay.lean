/-
Copyright (c) 2026 LocaleLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LocaleLean contributors
-/

import LocaleLean.Integration.TernaryPrice
import LocaleLean.Integration.ExactConvergence

/-! # Continuous limits and convergence deadlines on one refinement

Encode all the exceptional opens and the rational cuts of both accounts
of each signed class. The same bounded display gives versions of the
requested prices and simultaneous deadlines on clopen patches.
-/

open scoped LocaleIntegral ENNReal
namespace LocaleLean.Integration
open SigmaValuation SigmaCompleteLattice Reals
open SigmaSublocale (IsFitted)
noncomputable section
universe u v
variable {X : Type u} [SigmaFrame X] {μ : SigmaValuation X} [IsFiniteValuation μ]
  (fit : IsFitted X)

namespace Conditioning

omit [IsFiniteValuation μ] in
/-- Recover a continuous version on a refinement that decides the
rational cuts of both accounts of one representative. -/
theorem version_of_decisions {Y : Type u} [SigmaFrame Y] {ν : SigmaValuation Y}
    [IsFiniteValuation ν] (faith : Random.IsFaithful ν)
    (b : X →σ Y) (hm : ∀ U, ν (b U) = μ U) (p : IntegrablePair μ)
    (pos : ∀ q, IsComplemented (b (p.pos.above q)))
    (neg : ∀ q, IsComplemented (b (p.neg.above q))) :
    ∃ F, Version b hm (SignedLayer.mk p) F := by
  have sep (f : 𝓛₊ X) (dec : ∀ q, IsComplemented (b (f.above q))) :
      (f.pullback b).SeparatedCuts := by
    intro r q lt
    obtain ⟨V, c⟩ := dec q
    exact ⟨V, c.inf_eq_bot, top_unique (c.sup_eq_top.ge.trans
      (sup_le_sup_right (b.monotone (f.antitone lt.le)) V))⟩
  obtain ⟨F, h⟩ := (p.pullback b hm).exists_rep_of_separated faith (sep _ pos) (sep _ neg)
  exact ⟨F, p, rfl, h⟩

/-- The refinement by a single bounded lower price can decide a given
list of opens and realize any countable family of signed prices. -/
theorem common_display {ι : Type v} [Countable ι] (s : ι → L¹ₗ μ) (U : ℕ → X) :
    ∃ (f : 𝓛₊ X) (hf : f ≤ 1),
      (∀ n, IsComplemented (base fit (boundedPrice μ f hf) (U n))) ∧
      ∀ i, ∃ F, Version (base fit (boundedPrice μ f hf))
        (law_base fit (boundedPrice μ f hf)) (s i) F := by
  have ex (i) : ∃ p : IntegrablePair μ, SignedLayer.mk p = s i := by
    induction s i using Quotient.inductionOn
    exact ⟨_, rfl⟩
  choose p hp using ex
  let I := ℕ ⊕ (ι × Bool × ℚ)
  let tests : I → X := Sum.elim U fun a =>
    if a.2.1 then (p a.1).pos.above a.2.2 else (p a.1).neg.above a.2.2
  obtain ⟨e, sur⟩ := exists_surjective_nat I
  let V := tests ∘ e
  let t := boundedPrice μ _ (Ternary.bounded V)
  have dec (i : I) : IsComplemented (base fit t (tests i)) := by
    obtain ⟨n, rfl⟩ := sur i
    exact Ternary.decides V μ fit n
  refine ⟨_, Ternary.bounded V, fun n => dec (.inl n), fun i => ?_⟩
  rw [← hp i]
  exact version_of_decisions (law_faithful fit t) _ (law_base fit t) (p i)
    (fun q => dec (.inr (i, true, q))) (fun q => dec (.inr (i, false, q)))

end Conditioning

namespace ObservationFiltration
open Conditioning

/-- A common increasing clopen cover with a continuous version of each
limit on the very same price refinement. -/
theorem common_versions {G : ℕ → ObservationFiltration μ}
    {a : ℕ → ℕ → L¹ₗ μ} {y : ℕ → L¹ₗ μ} (h : ∀ j, (G j).AlmostUniformly (a j) (y j)) :
    ∃ (f : 𝓛₊ X) (hf : f ≤ 1) (U : ℕ → X) (V : ℕ → Space fit (boundedPrice μ f hf)),
      Antitone U ∧ Monotone V ∧ σSup V = ⊤ ∧
      (∀ n, IsCompl (base fit (boundedPrice μ f hf) (U n)) (V n) ∧
        (μ (U n)).toReal < 1 / (n + 1 : ℝ)) ∧
      ∀ j, (∃ F, Version (base fit (boundedPrice μ f hf))
          (law_base fit (boundedPrice μ f hf)) (y j) F) ∧
        (∀ n, (G j).StableOn (a j) (y j) (base fit (boundedPrice μ f hf)) (V n)) ∧
        SigmaSublocale.pullback (base fit (boundedPrice μ f hf)) ((G j).divergence (a j)) = ⊥ := by
  obtain ⟨g, hg, U, W, anti, _, _, c, ok⟩ := common_cover fit h
  obtain ⟨f, hf, dec, vers⟩ := common_display fit y U
  let t := boundedPrice μ f hf
  let b := base fit t
  let d := base fit (boundedPrice μ g hg)
  obtain ⟨V, cover, cv⟩ := cover_complements (law_faithful fit t) b (law_base fit t)
    (fun n => (c n).2) dec
  refine ⟨f, hf, U, V, anti, fun i j le => (cv j).Antitone (cv i) (b.monotone (anti le)),
    cover, fun n => ⟨cv n, (c n).2⟩, fun j => ?_⟩
  have st (n) : (G j).StableOn (a j) (y j) b (V n) := by
    intro ε pos
    obtain ⟨N, after⟩ := (ok j).1 n ε pos
    refine ⟨N, fun i hi m hm k hit => after i hi m hm k ?_⟩
    intro e
    let A := ((G j).atTime m).cell k
    have inside : d A ≤ d (U n) := (c n).1.le_left_iff.mpr (disjoint_iff.mpr e)
    have le : b A ≤ b (U n) := inside
    exact hit ((cv n).disjoint.mono_left le).eq_bot
  exact ⟨vers j, st, remove_divergence_of_cover cover st⟩

end ObservationFiltration
end
end LocaleLean.Integration
