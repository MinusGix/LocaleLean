/-
Copyright (c) 2026 LocaleLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LocaleLean contributors
-/
import LocaleLean.Integration.PrincipalErasure
import LocaleLean.Integration.ObservedCoin

/-! # Recognizing an exact null by the order above it

The upper intervals in the null order and the region lattice are
simultaneously copies of the originals precisely at the exact
nulls. One morphism induces all the isomorphisms including that on
the exact nulls. It preserves every old price.
-/

open Order SigmaCompleteLattice SigmaValuation SigmaSublocale LocaleLean.Integration
open scoped LocaleIntegral
noncomputable section
namespace CantorSpace.NullPieces
open NoAlarm Conditioning
local notation "X" => RandomOpens
local notation "L" => SigmaSublocale RandomOpens
local notation "μ" => randomValuation

theorem erase_iso (p : Exact) :
    ∃ (b : X →σ X) (e : Set.Ici p.val.val ≃o L),
      (∀ u, (μ) (b u) = (μ) u) ∧ RemovesExactly b p.val.val ∧
      (∀ z : Set.Ici p.val.val, e z = pullback b z.val) ∧
      (∀ z, (μ).outerSub (e z) = (μ).outerSub z.val) := by
  obtain ⟨b,h,k,o⟩ := erase p
  refine ⟨b,principal_iso random_fitted (coframe_pullback b) k o,h,k,fun _ => rfl,?_⟩
  exact fun z => outer_pullback random_fitted random_fitted b h z.val

theorem erase_orders (p : Exact) :
    ∃ (b : X →σ X) (e : Set.Ici p.val.val ≃o L)
      (f : Set.Ici p.val ≃o Piece) (g : Set.Ici p ≃o Exact),
      (∀ A, (μ).outerSub (pullback b A) = (μ).outerSub A) ∧
      (∀ z, e z = pullback b z.val) ∧
      (∀ z, (f z).val = pullback b z.val.val) ∧
      (∀ z, (g z).val.val = pullback b z.val.val.val) := by
  obtain ⟨b,e,h,_,k,r⟩ := erase_iso p
  have n (z : Set.Ici p.val.val) : (μ).outerSub (e z) = 0 ↔ (μ).outerSub z.val = 0 :=
    by rw [r]
  exact ⟨b,e,upper_null_iso p.val e n,upper_exact_iso random_fitted random_fitted p e n,
    outer_pullback random_fitted random_fitted b h,k,
    fun z => k ⟨z.val.val,z.property⟩,fun z => k ⟨z.val.val.val,z.property⟩⟩

theorem regions_above (p : Piece) :
    Nonempty (Set.Ici p.val ≃o L) ↔ IsGDelta p.val := by
  refine ⟨fun ⟨e⟩ => upper_necessary random_fitted e,fun h => ?_⟩
  obtain ⟨_,e,_⟩ := erase_iso ⟨p,h⟩
  exact ⟨e⟩

theorem nulls_above (p : Piece) :
    Nonempty (Set.Ici p ≃o Piece) ↔ IsGDelta p.val := by
  refine ⟨fun ⟨e⟩ => (null_gdelta_iff random_fitted p).mpr
    (ici_nulls_necessary p e),fun h => ?_⟩
  obtain ⟨_,_,e,_⟩ := erase_orders ⟨p,h⟩
  exact ⟨e⟩

theorem above_any_nulls (p : Piece) :
    (∃ (Y : Type) (_ : SigmaFrame Y) (ν : SigmaValuation Y),
       Nonempty (Set.Ici p ≃o ↥ν.nullPieces)) ↔ IsGDelta p.val := by
  exact ⟨fun ⟨_,_,_,⟨e⟩⟩ => (null_gdelta_iff random_fitted p).mpr
    (ici_nulls_necessary p e), fun h => ⟨X,inferInstance,μ,(nulls_above p).mpr h⟩⟩

end CantorSpace.NullPieces
end
