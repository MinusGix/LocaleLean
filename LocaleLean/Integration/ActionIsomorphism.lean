/-
Copyright (c) 2026 LocaleLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LocaleLean contributors
-/
import LocaleLean.Integration.ActionMaps

/-! # Identification of measured logics by their copy actions

An equivariant bijection is induced by a unique measured isomorphism.
The same assertion follows in either direction of an isomorphism
between abstract actions and their representing logics.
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
variable {V : Type*} [SigmaFrame V] {τ : SigmaValuation V}
  (h : CoinCopy.Covers ν)


theorem equivariant_inverse (e : CoinCopy ν ≃ CoinCopy ρ) (a : Equivariant e) :
    Equivariant e.symm := by
  intro c t
  apply e.injective
  rw [e.apply_symm_apply,a,e.apply_symm_apply]

theorem iso_action (e : Y ≃o Z) (a : ∀ u, ρ (e u) = ν u) :
    ∃ k : CoinCopy ν ≃ CoinCopy ρ, Equivariant k ∧
      ∀ c x, (k c).j x = e (c.j x) := by
  let f : Measured ν ρ := ⟨e.toSigmaFrameHom,a⟩
  let g : Measured ρ ν := ⟨e.symm.toSigmaFrameHom,fun v =>
    (a _).symm.trans (congrArg ρ (e.apply_symm_apply _))⟩
  have l : Function.LeftInverse (post g) (post f) :=
    fun _ => copies_eq (SigmaFrameHom.ext fun _ => e.symm_apply_apply _)
  have r : Function.RightInverse (post g) (post f) :=
    fun _ => copies_eq (SigmaFrameHom.ext fun _ => e.apply_symm_apply _)
  exact ⟨⟨_,_,l,r⟩,post_equivariant f,fun _ _ => rfl⟩

variable (w : CoinCopy.Covers ρ)
include h w

theorem action_iso (e : CoinCopy ν ≃ CoinCopy ρ) (a : Equivariant e) :
    ∃! k : Y ≃o Z, (∀ x, ρ (k x) = ν x) ∧ ∀ c x, k (c.j x) = (e c).j x := by
  obtain ⟨f,m,_⟩ := from_action h e a
  obtain ⟨g,n,_⟩ := from_action w e.symm (equivariant_inverse e a)
  have l : composite f g = identity ν :=
    post_injective h (funext fun c => by rw [post_comp,m,n,e.symm_apply_apply,post_identity])
  have r : composite g f = identity ρ :=
    post_injective w (funext fun c => by rw [post_comp,n,m,e.apply_symm_apply,post_identity])
  have x (u : Y) : g.val (f.val u) = u :=
    congrArg (fun s : Measured ν ν => s.val u) l
  have y (v : Z) : f.val (g.val v) = v :=
    congrArg (fun s : Measured ρ ρ => s.val v) r
  let k : Y ≃o Z := ⟨⟨f.val,g.val,x,y⟩,fun {u v} =>
    ⟨fun d => (x u).ge.trans ((g.val.monotone d).trans (x v).le),fun d => f.val.monotone d⟩⟩
  have p (c : CoinCopy ν) (i) : k (c.j i) = (e c).j i :=
    congrArg (fun d : CoinCopy ρ => d.j i) (congrFun m c)
  refine ⟨k,⟨f.property,p⟩,fun f t => OrderIso.ext (funext fun u => ?_)⟩
  obtain ⟨c,i,rfl⟩ := h.one u
  exact (t.2 c i).trans (p _ _).symm

theorem classification :
    (∃ e : Y ≃o Z, ∀ u, ρ (e u) = ν u) ↔
      ∃ e : CoinCopy ν ≃ CoinCopy ρ, Equivariant e := by
  constructor
  · rintro ⟨e,k⟩
    obtain ⟨a,b,_⟩ := iso_action e k
    exact ⟨a,b⟩
  rintro ⟨e,k⟩
  obtain ⟨a,⟨b,_⟩,_⟩ := action_iso h w e k
  exact ⟨a,b⟩

end CoinSystem
end CantorSpace
end
