/-
Copyright (c) 2026 LocaleLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LocaleLean contributors
-/
import LocaleLean.Integration.SurvivalBarrier
import LocaleLean.Integration.ObservedCoin

/-! # Exact threshold for the row tests in faithful targets

Any countable choice of labels can be installed by erasing one exact
exception on the original coin. This also preserves the prices and
gives a surjection on regions. The tests for every label outside
the choice stay live simultaneously.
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

variable {R : Set (Set ℕ)} (f : ℕ → Option R)

def banned : Set ℕ := {j | ∃ n r, f n = some r ∧ j ∈ forbidden n r.val}

theorem member {n i b t} (a : slotId (Nat.pair n i) b t ∈ banned f) :
    ∃ r, f n = some r ∧ b = bit r.val i := by
  obtain ⟨j,r,h,l⟩ := a
  obtain ⟨rfl,k⟩ := avoids l
  exact ⟨r,h,k⟩

theorem spare : available (banned f) := by
  intro k
  obtain ⟨⟨n,i⟩,e⟩ := Nat.pairEquiv.surjective k
  change Nat.pair n i = k at e
  subst k
  cases h : f n with
  | none =>
    refine ⟨false,fun t a => ?_⟩
    obtain ⟨r,d,_⟩ := member f a
    rw [h] at d
    contradiction
  | some r =>
    refine ⟨!(bit r.val i),fun t a => ?_⟩
    obtain ⟨s,d,w⟩ := member f a
    obtain rfl := Option.some.inj (h.symm.trans d)
    cases l : bit r.val i <;> simp [l] at w

theorem others : outside R (banned f) := by
  intro s u n
  cases h : f n with
  | none =>
    refine ⟨0,fun t a => ?_⟩
    obtain ⟨r,d,_⟩ := member f a
    rw [h] at d
    contradiction
  | some r =>
    obtain ⟨i,m⟩ := differ (show s ≠ r.val from fun e => u (e.symm ▸ r.property))
    refine ⟨i,fun t a => ?_⟩
    obtain ⟨j,d,w⟩ := member f a
    obtain rfl := Option.some.inj (h.symm.trans d)
    exact m w

def discard : Q := cut every (Delta.positive (alarmFor (banned f)))

theorem still_live : ¬ allCells ≤ (discard f).val.val := by
  intro h
  exact core_not_le _ ((spare f).le.trans
    (h.trans (inf_le_left (a := openSub (alarmFor (banned f))))))

theorem installed (a : Function.Surjective f) (r : Set ℕ) :
    (missing r).val.val ≤ (discard f).val.val ↔ r ∈ R := by
  rw [missing_eq]
  change _ ≤ openSub (alarmFor (banned f)) ⊓ allCells ↔ _
  constructor
  · intro h
    by_contra l
    exact core_not_le _ ((le_inf (_root_.le_iInf ((others f).dense l)) (spare f).le).trans
      (h.trans inf_le_left))
  intro k
  obtain ⟨n,e⟩ := a (some ⟨r,k⟩)
  apply inf_le_inf_right
  refine (_root_.iInf_le (fun j => openSub (alarm r j)) n).trans (openSub_mono ?_)
  exact (alarm_le _ _).mpr fun i m =>
    (alarm_le _ _).mp le_rfl i ⟨n,⟨r,k⟩,e,m⟩


theorem realized (h : R.Countable) :
    ∃ b : X →σ X, (∀ u, (μ) (b u) = (μ) u) ∧ Function.Surjective (pullback b) ∧
      records R (survivors μ (pullback b)) := by
  have := h.to_subtype
  obtain ⟨g,d⟩ := exists_surjective_nat (Option R)
  obtain ⟨b,m,k,o⟩ := erase (discard g)
  refine ⟨b,m,o,fun l => still_live g ((k _).mp l),fun r => ?_⟩
  change ¬pullback b (missing r).val.val ≠ ⊥ ↔ _
  rw [not_ne_iff,k,installed g d]

theorem countable_of_records {Y : Type*} [SigmaFrame Y]
    {F : SigmaSublocale RandomOpens → SigmaSublocale Y}
    (pr : SigmaFrame.HasPrincipalIdeals Y) (m : Order.IsCoframeMap F)
    (p : records R (survivors μ F)) : R.Countable := by
  apply (countable_missing pr m p.1).mono
  intro r h
  exact not_ne_iff.mp ((p.2 r).mpr h)

theorem coin_iff (R : Set (Set ℕ)) :
    (∃ b : X →σ X, (∀ u, (μ) (b u) = (μ) u) ∧ Function.Surjective (pullback b) ∧
      records R (survivors μ (pullback b))) ↔ R.Countable :=
  ⟨fun ⟨b,_,_,p⟩ => countable_of_records randomValuation_faithful.principalIdeals
    (coframe_pullback b) p,realized⟩

theorem faithful_iff (R : Set (Set ℕ)) :
    (∃ (Y : Type) (_ : SigmaFrame Y) (ν : SigmaValuation Y) (_ : Random.IsFaithful ν)
      (b : X →σ Y), records R (survivors μ (pullback b))) ↔ R.Countable := by
  constructor
  · rintro ⟨Y,_,ν,h,b,p⟩
    exact countable_of_records h.principalIdeals (coframe_pullback b) p
  intro h
  obtain ⟨b,_,_,p⟩ := realized h
  exact ⟨X,inferInstance,μ,randomValuation_faithful,b,p⟩

theorem unrestricted (R : Set (Set ℕ)) :
    ∃ (Y : Type) (_ : SigmaFrame Y) (_ : ClopenGenerated Y)
      (b : X →σ Y) (ν : SigmaValuation Y) (_ : IsProbabilityValuation ν),
      records R (survivors μ (pullback b)) ∧ (∀ u, ν (b u) = (μ) u) ∧
      ∀ A : L, ν.outerSub (pullback b A) = (μ).outerSub A := by
  obtain ⟨Y,i,g,b,ν,_,s,p,r⟩ := (priced_iff random_fitted _).mp (possible R)
  have a : IsProbabilityValuation ν :=
    ⟨by rw [← b.map_top,p,IsProbabilityValuation.measure_top]⟩
  exact ⟨Y,i,g,b,ν,a,by rw [s]; exact recorded R,p,r⟩

end CantorSpace.NullPieces.Rows
end
