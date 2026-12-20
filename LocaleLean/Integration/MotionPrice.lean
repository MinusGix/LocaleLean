/-
Copyright (c) 2026 LocaleLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LocaleLean contributors
-/
import LocaleLean.Integration.InvariantCoin
import LocaleLean.Integration.CarrierTest

/-! # An invariant probability on the reconstructed lattice

Invariance under the allowed involutions determines the unique
σ-valuation on the completed order itself. No extra continuity
assumption on that σ-valuation is needed.
-/

namespace Order
variable {D E : Type*} [CompleteLattice D] [CompleteLattice E]

def InvariantPrice (S : Set (D → D)) (ρ : SigmaValuation D) :=
  ρ ⊤ = 1 ∧ ∀ F ∈ S, Function.Involutive F → ∀ A, ρ (F A) = ρ A

theorem InvariantPrice.reindex {S : Set (D → D)} {T : Set (E → E)}
    {ρ : SigmaValuation E} (h : InvariantPrice T ρ) (e : D ≃o E)
    (a : ∀ F ∈ S, ∃ G ∈ T, ∀ x, G (e x) = e (F x)) :
    InvariantPrice S (ρ.reindex e) := by
  constructor
  · change ρ (e ⊤) = 1
    rw [e.map_top,h.1]
  intro F m k A
  obtain ⟨G,t,f⟩ := a F m
  change ρ (e (F A)) = ρ (e A)
  rw [← f]
  refine h.2 G t ?_ _
  intro y
  obtain ⟨x,rfl⟩ := e.surjective y
  rw [f,f,k]

end Order

open Order SigmaValuation SigmaSublocale SigmaCompleteLattice LocaleLean.Integration
noncomputable section
namespace CantorSpace.NullPieces
open NoAlarm Toggle
local notation "X" => RandomOpens
local notation "L" => SigmaSublocale X

theorem action_flip (s : Set ℕ) : (action s : L → L) = pullback (flip s) :=
  Observable.coframe_ext (IsCoframeMap.of_iso _) (coframe_pullback _) fun u =>
    (action_open _ u).trans (pullback_openSub _ _).symm

theorem action_twice (s : Set ℕ) : Function.Involutive (action s) := fun A =>
  (action s).symm_apply_apply A

theorem fair_action (s : Set ℕ) : FairMotion (action s) :=
  ⟨_,flip_mass s,(action_flip s).symm⟩

theorem invariant_price (ρ : SigmaValuation L) :
    InvariantPrice {F | FairMotion F} ρ ↔ ρ = randomValuation.outerSubValuation random_fitted := by
  constructor
  · intro h
    have e : ρ.onOpens = randomValuation := by
      apply flip_invariant (ρ.onOpens_top.trans h.1)
      intro s _ u
      change ρ (openSub (flip s u)) = ρ (openSub u)
      rw [← action_open]
      exact h.2 _ (fair_action s) (action_twice s) _
    refine FiniteLaw.faithful_unique (μ := ⟨randomValuation,inferInstance⟩)
      randomValuation_faithful e ?_
    exact SigmaValuation.ext (fun u => randomValuation.outerSub_openSub u)
  rintro rfl
  exact ⟨randomValuation.outerSub_top.trans IsProbabilityValuation.measure_top,fun F m _ =>
    FairMotion.price m⟩

variable {D : Type*} [CompleteLattice D] {S : Set (D → D)} (e : L ≃o D)
  (a : ∀ F, FairMotion F → ∃ G ∈ S, ∀ x, G (e x) = e (F x))
  (b : ∀ G ∈ S, ∃ F, FairMotion F ∧ ∀ x, G (e x) = e (F x))
include a b

theorem motion_recovers_opens :
    MotionOpens S = Set.range (e ∘ openSub) := by
  ext d
  constructor
  · intro h
    have k := MotionOpens.map (S := S) (T := {F | FairMotion F}) e.symm (by
      intro G m
      obtain ⟨F,f,r⟩ := b G m
      refine ⟨F,f,fun z => ?_⟩
      obtain ⟨x,rfl⟩ := e.surjective z
      rw [r,e.symm_apply_apply,e.symm_apply_apply]) h
    rw [from_motion] at k
    obtain ⟨u,t⟩ := k
    exact ⟨u,e.eq_symm_apply.mp t⟩
  rintro ⟨u,rfl⟩
  exact MotionOpens.map (S := {F | FairMotion F}) e a (from_motion ▸ Set.mem_range_self u)

theorem motion_recovers_price (ρ : SigmaValuation D) :
    InvariantPrice S ρ ↔ ∀ A, ρ (e A) = randomValuation.outerSub A := by
  refine ⟨fun h A => ?_,fun r => ⟨?_,?_⟩⟩
  · exact congrArg (fun τ : SigmaValuation L => τ A)
      ((invariant_price _).mp (h.reindex e a))
  · rw [← e.map_top,r,randomValuation.outerSub_top,IsProbabilityValuation.measure_top]
  intro G m _ z
  obtain ⟨F,f,k⟩ := b G m
  obtain ⟨A,rfl⟩ := e.surjective z
  rw [k,r,r,f.price]

theorem motion_unique_price : ∃! ρ : SigmaValuation D, InvariantPrice S ρ := by
  refine ⟨(randomValuation.outerSubValuation random_fitted).reindex e.symm,
    (motion_recovers_price e a b _).mpr (fun A => ?_),fun ρ h => ?_⟩
  · change randomValuation.outerSub (e.symm (e A)) = _
    rw [e.symm_apply_apply]
  apply SigmaValuation.ext
  intro z
  obtain ⟨x,rfl⟩ := e.surjective z
  change ρ (e x) = randomValuation.outerSub (e.symm (e x))
  rw [e.symm_apply_apply,(motion_recovers_price e a b ρ).mp h]

end CantorSpace.NullPieces
end
