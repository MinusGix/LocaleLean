/-
Copyright (c) 2026 LocaleLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LocaleLean contributors
-/
import LocaleLean.Integration.MarkingPrices
import LocaleLean.Integration.BetweenMarkings
import LocaleLean.Integration.BoundarySpectra

/-! # Exact size of the choice of marking at a fixed law -/

open scoped ENNReal
open Order SigmaValuation SigmaSublocale LocaleLean.Integration
noncomputable section
namespace CantorSpace.NullPieces
open NoAlarm
local notation "X" => RandomOpens
local notation "L" => SigmaSublocale RandomOpens
local notation "μ" => randomValuation
local notation "p" => randomValuation.outerSub
namespace Separation
variable {R S T U V : SigmaSublocale RandomOpens}
open IntervalWitness UpperRecovery
local notation "P" => randomValuation.nullAbove
local notation "Q" => randomValuation.exactAbove
local notation "faith" => randomValuation_faithful
local notation "fit" => random_fitted
local notation "gen" => random_clopen_cover
local notation "basis" => random_basis
open Quotients
variable {M : Type*} [Coframe M] {D E H : Set (Clopen M)}
variable {π : M → ℝ≥0∞}

theorem marking_codes (w : D ∈ Markings L M) : Nonempty (↥(Markings L M) ↪ Set ℕ) := by
  obtain ⟨A,r,e,-⟩ := w
  have t := clopen_codes e (basis_regions X) (FiniteLaw.complemented_ccc faithful) r
    LimitCoin.complemented_codes
  obtain ⟨f⟩ := coframe_codes basis t
  have h (s : Markings L M) : ∃ q : {F : L → M // IsCoframeMap F},
      s.val = Set.range q.property.clopens := by
    obtain ⟨T,-,y,k⟩ := s.property
    exact ⟨⟨_,coframe le_top y⟩,k.symm⟩
  choose q k using h
  refine ⟨⟨fun s => f (q s),fun {i j} l => ?_⟩⟩
  apply Subtype.ext
  rw [k i,k j,f.injective l]

theorem antichain_between (w : D ∈ Markings L M) (z : E ∈ Markings L M) (l : D ⊂ E) :
    ∃ F : Set ℕ → Set (Clopen M),
      (∀ i, F i ∈ Markings L M ∧ D ⊂ F i ∧ F i ⊂ E) ∧
      ∀ i j, F i ⊆ F j ↔ i = j := by
  obtain ⟨G,-,t,u⟩ := between w z l
  exact ⟨fun i => G {i},fun i => ⟨(t _).mpr (Set.finite_singleton _),u i⟩,
    fun _ _ => G.le_iff_le.trans Set.singleton_subset_singleton⟩

/-- A continuum of incomparable alternatives strictly below any given
marking with the very same numerical prices on the target. -/
theorem priced_antichain (w : PricedMarking D π) :
    ∃ F : Set ℕ → Set (Clopen M), (∀ i, PricedMarking (F i) π ∧ F i ⊂ D) ∧
      ∀ i j, F i ⊆ F j ↔ i = j := by
  obtain ⟨z,k⟩ := priced_iff.mp w
  obtain ⟨E,m,u⟩ := smaller z
  obtain ⟨F,f,h⟩ := antichain_between m z u
  exact ⟨F,fun i => ⟨priced_iff.mpr ⟨(f i).1,k⟩,(f i).2.2⟩,h⟩

theorem price_count (w : PricedMarking D π) :
    Nonempty ({E // PricedMarking E π} ≃ Set ℕ) := by
  obtain ⟨g⟩ := marking_codes (priced_iff.mp w).1
  obtain ⟨F,h,d⟩ := priced_antichain w
  have k (t : {E // PricedMarking E π}) : t.val ∈ Markings L M :=
    (priced_iff.mp t.property).1
  exact Function.Embedding.antisymm
    ⟨fun t => g ⟨_,k t⟩,fun a b e => Subtype.ext (congrArg (fun s : Markings L M =>
      s.val) (g.injective e))⟩
    ⟨fun i => ⟨_,(h i).1⟩,fun i j e => (d i j).mp (congrArg Subtype.val e).le⟩

end Separation
end CantorSpace.NullPieces
end
