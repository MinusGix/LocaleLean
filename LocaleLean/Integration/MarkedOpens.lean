/-
Copyright (c) 2026 LocaleLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LocaleLean contributors
-/
import LocaleLean.Integration.BooleanPresentation

/-! # Recovering the logic of open tests from a marked measure algebra

A faithful base is recovered as the distinguished positive classes.
Implication, when it exists, is the greatest positive solution to its
defining inequality. A map lifts exactly when it respects positivity.
-/

open scoped LocaleIntegral
namespace LocaleLean.Integration.Conditioning.Presentation
open SigmaValuation SigmaCompleteLattice
open SigmaSublocale (IsFitted)
noncomputable section
universe u
variable {X Y Z W : Type u} [SigmaFrame X] [SigmaFrame Y] [SigmaFrame Z] [SigmaFrame W]
  {μ : SigmaValuation X} {ν : SigmaValuation Y} {ρ : SigmaValuation Z} {τ : SigmaValuation W}
  (p : Presentation μ ν) (hμ : Random.IsFaithful μ)

include hμ in
theorem map_le_iff {U V : X} : p.map U ≤ p.map V ↔ U ≤ V := by
  rw [← inf_eq_left, ← map_inf, (p.injective hμ).eq_iff, inf_eq_left]

/-- Give the event algebra its marked subset and the original order is recovered.
All existing joins and meets in that order are therefore recovered as well. -/
def recover : X ≃o p.marking where
  toEquiv := Equiv.ofBijective (fun U => (⟨p.map U, U, rfl⟩ : p.marking))
    ⟨fun _ _ h => p.injective hμ (congrArg Subtype.val h),
      by rintro ⟨_, U, rfl⟩; exact ⟨U, rfl⟩⟩
  map_rel_iff' := p.map_le_iff hμ

@[simp] theorem recover_val (U : X) : (p.recover hμ U).val = p.map U := rfl

include hμ in
theorem complement_marked_iff {U : X} {B : Y} (c : IsCompl (p.map U) B) :
    B ∈ p.marking ↔ IsComplemented U := by
  constructor
  · rintro ⟨V, rfl⟩
    refine ⟨V, disjoint_iff.mpr (p.injective hμ ?_), codisjoint_iff.mpr (p.injective hμ ?_)⟩
    · rw [map_inf, c.inf_eq_bot, p.map.map_bot]
    · rw [p.map.map_sup, c.sup_eq_top, p.map.map_top]
  · rintro ⟨V, hv⟩
    exact ⟨V, (map_compl_pair p.map hv).right_unique c⟩

include hμ in
/-- The case V = ⊥ describes logical negation. In a σ-frame a greatest
solution need not exist, so this states a criterion for a candidate. -/
theorem implication_iff (U V T : X) :
    IsGreatest {D | D ⊓ U ≤ V} T ↔
    IsGreatest {B | B ∈ p.marking ∧ B ⊓ p.map U ≤ p.map V} (p.map T) := by
  have test (D : X) : p.map D ⊓ p.map U ≤ p.map V ↔ D ⊓ U ≤ V := by
    rw [← map_inf, p.map_le_iff hμ]
  constructor
  · rintro ⟨ht, hg⟩
    refine ⟨⟨⟨T, rfl⟩, (test T).mpr ht⟩, ?_⟩
    rintro _ ⟨⟨D, rfl⟩, hd⟩
    exact p.map.monotone (hg ((test D).mp hd))
  · rintro ⟨⟨_, ht⟩, hg⟩
    exact ⟨(test T).mp ht, fun D hd =>
      (p.map_le_iff hμ).mp (hg ⟨⟨D, rfl⟩, (test D).mpr hd⟩)⟩

variable (q : Presentation ρ τ) (hρ : Random.IsFaithful ρ) (k : Y →σ W)

include hρ in
/-- Exactly which Boolean maps come from maps on report opens?
Faithfulness of the receiving frame is enough for uniqueness. -/
theorem lift_iff :
    (∃! f : X →σ Z, ∀ U, q.map (f U) = k (p.map U)) ↔
      Set.MapsTo k p.marking q.marking := by
  constructor
  · rintro ⟨f, e, _⟩ _ ⟨U, rfl⟩
    exact ⟨_, e U⟩
  intro hk
  choose g hg using fun U => (show ∃ V, q.map V = k (p.map U) from hk ⟨U, rfl⟩)
  have inj := q.injective hρ
  let f : X →σ Z := {
    toFun := g
    map_inf' := fun U V => inj (by rw [hg, map_inf, map_inf, map_inf, hg, hg])
    map_bot' := inj (by rw [hg, p.map.map_bot, k.map_bot, q.map.map_bot])
    map_top' := inj (by rw [hg, p.map.map_top, k.map_top, q.map.map_top])
    map_σSup' := fun a => inj (by
      rw [hg, p.map.map_σSup, k.map_σSup, q.map.map_σSup, funext (fun n => hg (a n))]) }
  exact ⟨f, hg, fun l hl => SigmaFrameHom.ext fun U => inj ((hl U).trans (hg U).symm)⟩

include hρ in
theorem measured_lift_iff (hm : ∀ A, τ (k A) = ν A) :
    (∃! f : X →σ Z, (∀ U, q.map (f U) = k (p.map U)) ∧ ∀ U, ρ (f U) = μ U) ↔
      Set.MapsTo k p.marking q.marking := by
  constructor
  · rintro ⟨f, ⟨e, _⟩, _⟩ _ ⟨U, rfl⟩
    exact ⟨_, e U⟩
  intro hk
  obtain ⟨f, e, unique⟩ := (p.lift_iff q hρ k).mpr hk
  exact ⟨f, ⟨e, fun U => by rw [← q.mass, e, hm, p.mass]⟩, fun g a => unique g a.1⟩

variable [IsFiniteValuation μ] (fit : IsFitted X)

/-- Keeping the original positive classes always recovers Ran, even
if the source valuation identifies distinct open tests. -/
def recover_random : (Random.ran μ).Quotient ≃o p.marking :=
  ((p.random fit).recover (Random.quotientValuation_faithful μ fit)).trans
    (Set.orderIsoOfEq _ _ (p.random_marking fit))

end
end LocaleLean.Integration.Conditioning.Presentation
