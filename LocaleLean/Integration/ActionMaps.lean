/-
Copyright (c) 2026 LocaleLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LocaleLean contributors
-/
import LocaleLean.Integration.ActionRecognition

/-! # All measured homomorphisms from equivariant maps of copy sets

Precomposition by the exception monoid is the only structure needed
on the sets of copies. Every function respecting it is induced by a
unique measured σ-frame homomorphism. The target is arbitrary.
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


abbrev Measured (ν : SigmaValuation Y) (ρ : SigmaValuation Z) :=
  {f : Y →σ Z // ∀ x, ρ (f x) = ν x}

def Equivariant (g : CoinCopy ν → CoinCopy ρ) :=
  ∀ c a, g (pre c a) = pre (g c) a

def post (f : Measured ν ρ) (c : CoinCopy ν) : CoinCopy ρ :=
  ⟨f.val.comp c.j,fun x => (f.property _).trans (c.price x)⟩

theorem post_equivariant (f : Measured ν ρ) : Equivariant (post f) :=
  fun _ _ => copies_eq (SigmaFrameHom.comp_assoc _ _ _).symm

def identity (ν : SigmaValuation Y) : Measured ν ν := ⟨SigmaFrameHom.id,fun _ => rfl⟩

def composite (f : Measured ν ρ) (g : Measured ρ τ) : Measured ν τ :=
  ⟨g.val.comp f.val,fun x => (g.property _).trans (f.property x)⟩

theorem post_identity (c : CoinCopy ν) : post (identity ν) c = c := copies_eq rfl

theorem post_comp (f : Measured ν ρ) (g : Measured ρ τ) (c : CoinCopy ν) :
    post (composite f g) c = post g (post f c) := copies_eq rfl

include h

theorem post_injective : Function.Injective (post (ν := ν) (ρ := ρ)) := by
  intro f g p
  apply Subtype.ext
  apply SigmaFrameHom.ext
  intro x
  obtain ⟨c,u,rfl⟩ := h.one x
  exact congrArg (fun d : CoinCopy ρ => d.j u) (congrFun p c)

theorem from_action (g : CoinCopy ν → CoinCopy ρ) (k : Equivariant g) :
    ∃! f : Measured ν ρ, post f = g := by
  have m : h.system.Compatible (fun c => (g c).j) := by
    intro c d l u
    have e : pre (g d) (letter l) = g c :=
      (k _ _).symm.trans (congrArg g (pre_letter l))
    have r : (letter l).read = CoinCopy.transition l :=
      (letter l).acts.unique ⟨CoinCopy.transition_price _,fun _ => rfl⟩
    have a : (g d).j ((letter l).read u) = (g c).j u :=
      congrArg (fun z : CoinCopy ρ => z.j u) e
    rw [r] at a
    exact a
  obtain ⟨f,d,_⟩ := h.system.colimit (fun c => (g c).j) m
  have p (x : Y) : ρ (f x) = ν x := by
    obtain ⟨c,u,rfl⟩ := h.one x
    exact (congrArg ρ (DFunLike.congr_fun (d c) u)).trans
      (((g c).price _).trans (c.price _).symm)
  have a : post (ν := ν) (ρ := ρ) ⟨f,p⟩ = g := funext fun c => copies_eq (d c)
  exact ⟨_,a,fun _ e => post_injective h (e.trans a.symm)⟩

def mapEquiv (h : CoinCopy.Covers ν) (ρ : SigmaValuation Z) :
    Measured ν ρ ≃ {g : CoinCopy ν → CoinCopy ρ // Equivariant g} :=
  Equiv.ofBijective (fun f => ⟨post f,post_equivariant f⟩)
    ⟨fun _ _ e => post_injective h (congrArg Subtype.val e),by
      rintro ⟨g,k⟩
      obtain ⟨f,a,_⟩ := from_action h g k
      exact ⟨f,Subtype.ext a⟩⟩

end CoinSystem
end CantorSpace
end
