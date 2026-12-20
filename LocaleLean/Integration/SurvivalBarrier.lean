/-
Copyright (c) 2026 LocaleLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LocaleLean contributors
-/
import LocaleLean.Integration.FailureArray
import LocaleLean.Integration.RowForcing

/-! # A price-preserving survival pattern with no faithful realization

All the original prices survive in a regular target. Even if prices
can change arbitrarily, retaining the anchor while eliminating all
the missing-label tests is impossible in a target with principal
σ-ideals. This holds for coframe maps, including all pullbacks.
-/

open scoped ENNReal
open SigmaValuation SigmaCompleteLattice SigmaSublocale LocaleLean.Integration
noncomputable section
namespace CantorSpace.NullPieces.Rows
open BlockCodes NoAlarm SigmaValuation.ExactChange
local notation "X" => RandomOpens
local notation "L" => SigmaSublocale RandomOpens
local notation "μ" => randomValuation
local notation "Q" => Exact

def array {S : Set Exact} (h : every ∈ S) (l : ∀ r, missing r ∉ S) :
    Order.FailureArray S (Set ℕ) where
  anchor := every
  live := h
  test r n := cut every (Delta.positive (alarm r n))
  missing r := ⟨missing r,cut_sup _ _,l r⟩
  separate r s e n := by
    refine ⟨_,cut_inf _ _ _,Order.DenseBelow.of_le ?_⟩
    change allCells ≤ (openSub (alarm r n) ⊔ openSub (alarm s n)) ⊓ allCells
    rw [← openSub_sup]
    obtain ⟨k,m⟩ := different e n
    exact le_inf ((_root_.iInf_le (fun i => openSub (cell i)) k).trans (openSub_mono m)) le_rfl

variable {Y : Type*} [SigmaFrame Y] {F : SigmaSublocale RandomOpens → SigmaSublocale Y}

theorem countable_missing (pr : SigmaFrame.HasPrincipalIdeals Y) (m : Order.IsCoframeMap F)
    (h : F allCells ≠ ⊥) : {r | F (missing r).val.val = ⊥}.Countable := by
  let I := {r | F (missing r).val.val = ⊥}
  apply Set.countable_coe_iff.mp
  apply Failures.countable pr h (fun r : I => fun n => F (openSub (alarm r.val n)))
  · intro r
    have z := r.property
    change F (missing r.val).val.val = ⊥ at z
    rwa [missing_eq,m.map_inf,m.map_iInf,inf_comm] at z
  intro i j e n
  obtain ⟨k,t⟩ := different (show i.val ≠ j.val from fun l => e (Subtype.ext l)) n
  rw [← m.map_sup,← openSub_sup]
  exact m.mono ((_root_.iInf_le (fun a => openSub (cell a)) k).trans (openSub_mono t))

theorem impossible (pr : SigmaFrame.HasPrincipalIdeals Y) (m : Order.IsCoframeMap F) :
    survivors μ F ≠ pattern := by
  intro e
  have a : Order.FailureArray (survivors μ F) (Set ℕ) := e.symm ▸ array retained lost
  have c := array_countable random_fitted pr m a
  obtain ⟨f,d⟩ := @exists_surjective_nat (Set ℕ) _ c
  exact Function.cantor_surjective f d

theorem no_faithful {ν : SigmaValuation Y} (f : Random.IsFaithful ν)
    (b : X →σ Y) : survivors μ (pullback b) ≠ pattern :=
  impossible f.principalIdeals (coframe_pullback b)

/-- The law on the target is a probability but no law there can be faithful. -/
theorem realization :
    ∃ (Z : Type) (_ : SigmaFrame Z) (_ : ClopenGenerated Z)
      (b : X →σ Z) (ν : SigmaValuation Z) (_ : IsProbabilityValuation ν),
      survivors μ (pullback b) = pattern ∧ (∀ x, ν (b x) = (μ) x) ∧
      (∀ A : L, ν.outerSub (pullback b A) = (μ).outerSub A) ∧
      ¬ SigmaFrame.HasPrincipalIdeals Z := by
  obtain ⟨Z,i,g,b,ν,_,s,p,r⟩ := (priced_iff random_fitted pattern).mp allowed
  have a : IsProbabilityValuation ν :=
    ⟨by rw [← b.map_top,p,IsProbabilityValuation.measure_top]⟩
  exact ⟨Z,i,g,b,ν,a,s,p,r,fun pr => impossible pr (coframe_pullback b) s⟩

end CantorSpace.NullPieces.Rows
end
