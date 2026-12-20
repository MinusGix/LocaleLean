/-
Copyright (c) 2026 LocaleLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LocaleLean contributors
-/
import LocaleLean.Integration.FullDiagram

/-! # Recognition and completion of entire coin diagrams

All given arrows are recovered on a cofinal system. The purely
incoming-arrow condition is equivalent to an isomorphism of indexed
diagrams with the system of *all* measured coin copies.
-/

open Order SigmaSublocale SigmaValuation SigmaCompleteLattice LocaleLean.Integration
noncomputable section
namespace CantorSpace
open NullPieces NoAlarm
local notation "X" => RandomOpens
local notation "L" => SigmaSublocale RandomOpens
local notation "μ" => randomValuation
universe u
variable {ι : Type u} [Preorder ι] {Y : Type u} [SigmaFrame Y] {ν : SigmaValuation Y}
namespace CoinSystem
open NullPieces.Coordinates
variable {T : ExceptionDiagram ι step} {i j k : ι} {c d : CoinCopy ν}

def listing (T : ExceptionDiagram ι step) : Listing T (Priced.law (priced T)) where
  node := Priced.node (priced T)
  mono := fun _ _ l => Priced.refines (priced T) l
  cofinal := Priced.cofinal (priced T)
  rule := by
    intro i j l
    let k := Priced.refines (priced T) l
    have d : Acts (CoinCopy.arrow _ _ k) (CoinCopy.transition k) :=
      ⟨CoinCopy.transition_price k,fun _ => rfl⟩
    have a : CoinCopy.transition k = decode T l := Priced.transition (priced T) l
    exact d.action_unique (by rw [a]; exact decoded T l)

theorem full_iff (T : ExceptionDiagram ι step) : T.Full ↔
    ∃ (Y : Type u) (_ : SigmaFrame Y) (ν : SigmaValuation Y) (_ : CoinCopy.Covers ν)
      (e : ι ≃o CoinCopy ν), ∀ i j (l : i ≤ j),
        CoinCopy.arrow (e i) (e j) (e.monotone l) = T.arrow l := by
  constructor
  · intro h
    exact ⟨_,inferInstance,_,Priced.covers (priced T),(listing T).iso h,
      fun _ _ l => (listing T).rule l⟩
  rintro ⟨Y,_,ν,_,e,h⟩
  let E : Listing T ν :=
    ⟨e,e.monotone,fun c => ⟨e.symm c,(e.apply_symm_apply c).ge⟩,fun {_ _} l => h _ _ l⟩
  exact E.full e.surjective e.injective fun i j => e.le_iff_le.mp

theorem all_full (h : CoinCopy.Covers ν) :
    (diagram (priced_ofCovers h)).Full :=
  (full_iff _).mpr ⟨Y,inferInstance,ν,h,OrderIso.refl _,fun _ _ _ => rfl⟩

/-- Every diagram has a cofinal monotone map to a full one with the
very same transition on every original edge. It may identify nodes. -/
theorem completion (T : ExceptionDiagram ι step) :
    ∃ (κ : Type u) (_ : Preorder κ) (V : ExceptionDiagram κ step)
      (e : ι →o κ), V.Full ∧ (∀ c, ∃ i, c ≤ e i) ∧
        ∀ i j (l : i ≤ j), V.arrow (e.monotone l) = T.arrow l := by
  have h := Priced.covers (priced T)
  exact ⟨_,inferInstance,_,⟨(listing T).node,(listing T).mono⟩,all_full h,(listing T).cofinal,
    fun _ _ l => (listing T).rule l⟩

end CoinSystem
end CantorSpace
end
