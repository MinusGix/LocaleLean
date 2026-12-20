/-
Copyright (c) 2026 LocaleLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LocaleLean contributors
-/
import LocaleLean.Integration.ContinuousDescent
import LocaleLean.Integration.CarrierTransport

/-! # All finite laws on any coframe quotient of a region lattice

The only test for descent is zero Boolean price on every disappearing
region. This already determines the inequality of prices on any pair
ordered in the quotient. There is no fittedness assumption.
-/

open scoped ENNReal
open Order OrderDual SigmaCompleteLattice
noncomputable section
namespace SigmaValuation.FiniteLaw
open SigmaSublocale (openSub closedSub Constructible)
variable {X Y : Type*} [SigmaFrame X] [SigmaFrame Y]
  {F : SigmaSublocale X → SigmaSublocale Y} (m : IsCoframeMap F)
  (o : Function.Surjective F) {μ : FiniteLaw X}
local notation "L" => SigmaSublocale X
local notation "K" => SigmaSublocale Y

section General
variable {M : Type*} [CompleteLattice M]
  {G : SigmaSublocale X → M} (g : IsCoframeMap G)

def VanishesOn (F : L → M) (μ : FiniteLaw X) := ∀ A, F A = ⊥ → μ.price A = 0

include g in
theorem VanishesOn.compare (z : VanishesOn G μ) {A B : SigmaSublocale X}
    (l : G A ≤ G B) : μ.price A ≤ μ.price B := by
  rw [μ.price_envelope B]
  refine le_iInf₂ fun C h => ?_
  obtain ⟨D,k,_⟩ := Constructible.complement h.1
  have n : G (A ⊓ D) = ⊥ := by
    rw [g.map_inf]
    exact ((g.isCompl k).disjoint.mono_left (l.trans (g.mono h.2))).eq_bot
  have r := μ.price_modular (A ⊓ D) C
  rw [z _ n,zero_add,inf_assoc,k.symm.inf_eq_bot,inf_bot_eq,price_bot,add_zero] at r
  exact (μ.price_mono (k.symm.le_sup_right_iff_inf_left_le.mpr
    (le_refl (A ⊓ D)))).trans r.ge

include g in
theorem VanishesOn.agree (z : VanishesOn G μ) {A B : SigmaSublocale X}
    (e : G A = G B) : μ.price A = μ.price B :=
  le_antisymm (z.compare g e.le) (z.compare g e.ge)

end General

theorem vanishes_transport (ν : FiniteLaw Y) : VanishesOn F (ν.transport m) :=
  fun _ h => by rw [transport_price,h,price_bot]

include o

theorem transport_le_iff {ν ρ : FiniteLaw Y} :
    ν.transport m ≤ ρ.transport m ↔ ν ≤ ρ := by
  refine ⟨fun h => le_iff_prices.mpr ?_,fun l => transport_mono m l⟩
  intro A
  obtain ⟨B,rfl⟩ := o A
  rw [← transport_price m,← transport_price m]
  exact le_iff_prices.mp h B

theorem transport_injective : Function.Injective (fun ν : FiniteLaw Y => ν.transport m) :=
  fun _ _ e => le_antisymm ((transport_le_iff m o).mp e.le) ((transport_le_iff m o).mp e.ge)

include m in
theorem descends_iff : VanishesOn F μ ↔ ∃! ν : FiniteLaw Y, ν.transport m = μ := by
  refine ⟨fun z => ?_,fun ⟨ν,e,_⟩ => e ▸ vanishes_transport m ν⟩
  have s : Function.Surjective (congruenceMap m) := by
    intro y
    obtain ⟨x,e⟩ := o (ofDual y)
    exact ⟨toDual x,congrArg toDual e⟩
  have k : ∀ a b, congruenceMap m a = congruenceMap m b →
      μ.congruenceLaw a = μ.congruenceLaw b := by
    intro a b e
    rw [congruence_apply,congruence_apply,z.agree m (congrArg ofDual e)]
  obtain ⟨ρ,h,r⟩ := ContinuousDescent.finite (congruenceMap m)
    (congruenceMap_sup m) s μ.congruenceLaw μ.congruence_continuous k
  let τ : FiniteLaw Kᵒᵈ := ρ
  have ht : τ.val.IsContinuous := h
  have v : τ ⊤ = μ ⊤ :=
    (congrArg τ (congruenceMap m).map_top).symm.trans ((r ⊤).trans μ.congruence_top)
  have t : τ.onClosed.transport m = μ := by
    ext x
    rw [transport_apply,price_of_congruence,congruence_unique _ ht,onClosed_top,v]
    exact (congrArg (μ ⊤ - ·) (r (toDual (openSub x)))).trans
      ((μ.price_of_congruence _).symm.trans (μ.price_open x))
  exact ⟨_,t,fun _ a => transport_injective m o (a.trans t.symm)⟩

def quotientLaws : FiniteLaw Y ≃o {μ : FiniteLaw X // VanishesOn F μ} :=
  OrderIso.ofSurjective (OrderEmbedding.ofMapLEIff
    (fun ν => ⟨ν.transport m,vanishes_transport m ν⟩) fun _ _ => transport_le_iff m o) (by
      intro a
      obtain ⟨ν,e,_⟩ := (descends_iff m o).mp a.property
      exact ⟨ν,Subtype.ext e⟩)

end SigmaValuation.FiniteLaw
end
