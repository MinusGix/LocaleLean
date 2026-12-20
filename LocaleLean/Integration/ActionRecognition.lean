/-
Copyright (c) 2026 LocaleLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LocaleLean contributors
-/
import LocaleLean.Integration.ActionDiagram

/-! # Representation by right actions on sets

Every nonempty action of the exception monoid in which each orbit
map is injective and every countable set lies in one orbit arises
as all measured coin copies of one regular faithful probability logic.
-/

open Order SigmaSublocale SigmaValuation SigmaCompleteLattice LocaleLean.Integration
noncomputable section
namespace CantorSpace
open NullPieces NoAlarm
local notation "X" => RandomOpens
local notation "L" => SigmaSublocale RandomOpens
local notation "μ" => randomValuation
namespace CoinSystem
open NullPieces.Coordinates
universe u
variable {I : Type u} {Y Z : Type*} [SigmaFrame Y] [SigmaFrame Z]
  {ν : SigmaValuation Y} {ρ : SigmaValuation Z}

namespace CopyAction
variable (A : CopyAction I)

theorem represents :
    ∃ (Y : Type u) (_ : SigmaFrame Y) (ν : SigmaValuation Y) (_ : CoinCopy.Covers ν)
      (e : I ≃ CoinCopy ν), ∀ i a, e (A.act i a) = pre (e i) a := by
  let := A.order
  obtain ⟨Y,_,ν,h,e,r⟩ := (full_iff A.diagram).mp A.full
  refine ⟨Y,inferInstance,ν,h,e.toEquiv,fun i a => ?_⟩
  obtain ⟨l,k⟩ := A.label i a
  exact ((pre_iff (e.monotone l) a).mpr ((r _ _ l).trans k)).symm

theorem criterion (g : I → Transition → I) :
    (∃ A : CopyAction I, A.act = g) ↔
    ∃ (Y : Type u) (_ : SigmaFrame Y) (ν : SigmaValuation Y) (_ : CoinCopy.Covers ν)
      (e : I ≃ CoinCopy ν), ∀ i a, e (g i a) = pre (e i) a := by
  constructor
  · rintro ⟨B,rfl⟩
    exact B.represents
  rintro ⟨Y,_,ν,h,e,k⟩
  let B := action h
  have d (i a) : e (g i a) = B.act (e i) a := k i a
  refine ⟨⟨g,?_,?_,?_,?_,?_⟩,rfl⟩
  · intro i
    exact e.injective ((d i _).trans (B.unit _))
  · intro i a b
    apply e.injective
    rw [d,d,d,B.comp]
  · exact B.start.map e.symm
  · intro i a b t
    exact B.inj (e i) ((d i a).symm.trans ((congrArg e t).trans (d i b)))
  intro s
  obtain ⟨c,t⟩ := B.cover (fun n => e (s n))
  obtain ⟨i,rfl⟩ := e.surjective c
  refine ⟨i,fun n => ?_⟩
  obtain ⟨a,r⟩ := t n
  exact ⟨a,e.injective ((d i a).trans r)⟩

/-- Equivariant functions between these actions automatically reflect
equality and the orbit preorder. -/
theorem reflects {J : Type*} (B : CopyAction J) (f : I → J)
    (k : ∀ i a, f (A.act i a) = B.act (f i) a) : Function.Injective f := by
  intro i j e
  obtain ⟨u,h⟩ := A.cover (fun n => if n = 0 then i else j)
  obtain ⟨a,x⟩ := h 0
  obtain ⟨b,y⟩ := h 1
  change A.act u a = i at x
  change A.act u b = j at y
  have q := B.inj (f u) ((k u a).symm.trans
    ((congrArg f x).trans (e.trans ((congrArg f y).symm.trans (k u b)))))
  exact x.symm.trans ((congrArg (A.act u) q).trans y)

theorem order_iff {J : Type*} (B : CopyAction J) (f : I → J)
    (k : ∀ i a, f (A.act i a) = B.act (f i) a) (i j : I) :
    B.below (f i) (f j) ↔ A.below i j := by
  constructor
  · rintro ⟨a,e⟩
    exact ⟨a,A.reflects B f k ((k j a).trans e)⟩
  rintro ⟨a,rfl⟩
  exact ⟨a,(k j a).symm⟩

end CopyAction
end CoinSystem
end CantorSpace
end
