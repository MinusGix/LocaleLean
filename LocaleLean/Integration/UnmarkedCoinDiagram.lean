/-
Copyright (c) 2026 LocaleLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LocaleLean contributors
-/
import LocaleLean.Integration.CoinDiagramMarks
import LocaleLean.Integration.MotionPrice

/-! # No extra price or observable marks for the full diagram

The diagram uses a single common abstract order Q at every node. All
measured coin copies are included, with their choices of coordinates.
Precomposition then realizes every price-preserving endomorphism
as a transition. The available actions recover both the standard
opens and the unique invariant probability on the completed order.
-/

open SigmaValuation SigmaCompleteLattice LocaleLean.Integration
noncomputable section
namespace CantorSpace
open NullPieces NoAlarm
variable {Y : Type*} [SigmaFrame Y] {ν : SigmaValuation Y}
local notation "X" => RandomOpens
namespace CoinCopy
variable {c d : CoinCopy ν} {ι : Type*}
open Order SigmaSublocale
local notation "W" => ExactCompletion Exact
local notation "μ" => randomValuation

/-- Defined using only the arrows on the one common order. -/
def actions (ν : SigmaValuation Y) : Set (W → W) :=
  {G | ∃ c d : CoinCopy ν, ∃ l : c ≤ d, ExactCompletion.extend (arrow c d l) = G}

variable (h : Covers ν)

include h in
theorem all_transitions (f : X →σ X) (p : ∀ x, (μ) (f x) = (μ) x) :
    ∃ c d : CoinCopy ν, ∃ l : c ≤ d, transition l = f := by
  obtain ⟨d,_,_⟩ := h.one ⊥
  let c : CoinCopy ν := ⟨d.j.comp f,fun x => (d.price _).trans (p x)⟩
  have l : c ≤ d := le_iff.mpr (fun x => ⟨f x,rfl⟩)
  exact ⟨c,d,l,SigmaFrameHom.ext fun x => d.injective (transition_apply l x)⟩

include h in
theorem realized (F) (a : FairMotion F) :
    ∃ G ∈ actions ν, ∀ x, G (fromExact x) = fromExact (F x) := by
  obtain ⟨f,p,rfl⟩ := a
  obtain ⟨c,d,l,rfl⟩ := all_transitions h f p
  exact ⟨_,⟨c,d,l,rfl⟩,arrow_extend l⟩

theorem only_transitions (ν : SigmaValuation Y) (G) (m : G ∈ actions ν) :
    ∃ F, FairMotion F ∧ ∀ x, G (fromExact x) = fromExact (F x) := by
  obtain ⟨c,d,l,rfl⟩ := m
  exact ⟨_,⟨_,transition_price l,rfl⟩,arrow_extend l⟩

include h

theorem Covers.opens : MotionOpens (actions ν) = Set.range (fromExact ∘ openSub) :=
  motion_recovers_opens fromExact (realized h) (only_transitions ν)

theorem Covers.unique_price : ∃! ρ : SigmaValuation W, InvariantPrice (actions ν) ρ :=
  motion_unique_price fromExact (realized h) (only_transitions ν)

theorem Covers.global_open (A : SigmaSublocale Y) :
    A ∈ Set.range openSub ↔ ∃ c, ∃ u ∈ MotionOpens (actions ν),
      FromStage (h.regions A) c u := by
  rw [h.opens,h.open_iff]

theorem Covers.global_price {ρ : SigmaValuation W} (p : InvariantPrice (actions ν) ρ)
    (A : SigmaSublocale Y) :
    IsLeast (Set.range fun c => ρ ((h.regions A).val c)) (ν.outerSub A) := by
  have e := (motion_recovers_price fromExact (realized h) (only_transitions ν) ρ).mp p
  obtain ⟨c,k⟩ := h.system.price_min (f := fun _ => μ) h.system_price A
  refine ⟨⟨c,?_⟩,?_⟩
  · exact (e _).trans (k c le_rfl)
  rintro _ ⟨d,rfl⟩
  exact (SigmaFrame.DirectedUnion.le_image_price _ d.price A).trans_eq (e _).symm

end CoinCopy
end CantorSpace
end
