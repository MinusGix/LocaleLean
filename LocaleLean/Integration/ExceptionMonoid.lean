/-
Copyright (c) 2026 LocaleLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LocaleLean contributors
-/
import LocaleLean.Integration.DiagramRecognition

/-! # The monoid of measured transitions

The elements are functions on the order of exact exceptions, with
the test already expressed using the named shift. We prove the
composition law and recover the measured homomorphism for each.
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


@[ext] structure Transition where
  run : Exact → Exact
  allowed : MeasuredArrow step run

namespace Transition

def read (a : Transition) : X →σ X := ((allowed_iff a.run).mp a.allowed).exists.choose

theorem acts (a : Transition) : Acts a.run a.read :=
  ((allowed_iff a.run).mp a.allowed).exists.choose_spec

theorem read_injective : Function.Injective read := by
  intro a b e
  exact Transition.ext (a.acts.action_unique (e.symm ▸ b.acts))

def ofMap (f : X →σ X) (p : ∀ x, (μ) (f x) = (μ) x) : Transition :=
  ⟨pullExact f p,Acts.allowed (f := f) ⟨p,fun _ => rfl⟩⟩

theorem read_map (f : X →σ X) (p : ∀ x, (μ) (f x) = (μ) x) :
    (ofMap f p).read = f :=
  (ofMap f p).acts.unique ⟨p,fun _ => rfl⟩

instance : Monoid Transition where
  one := ⟨id,acts_id.allowed⟩
  mul a b := ⟨a.run ∘ b.run,(b.acts.comp a.acts).allowed⟩
  mul_assoc _ _ _ := Transition.ext rfl
  one_mul _ := Transition.ext rfl
  mul_one _ := Transition.ext rfl

theorem read_one : (1 : Transition).read = SigmaFrameHom.id :=
  (1 : Transition).acts.unique acts_id

theorem read_mul (a b : Transition) : (a * b).read = a.read.comp b.read :=
  (a * b).acts.unique (b.acts.comp a.acts)

theorem cancel (a b c : Transition) (e : a * b = a * c) : b = c := by
  have k := congrArg read e
  rw [read_mul,read_mul] at k
  apply read_injective
  apply SigmaFrameHom.ext
  intro u
  exact (⟨_,a.acts.price⟩ : CoinCopy μ).injective (DFunLike.congr_fun k u)

end Transition

/-- Three requirements on a right action in addition to its laws.
It is nonempty, each orbit map is injective, and every sequence
lies in one orbit. -/
structure CopyAction (I : Type*) where
  act : I → Transition → I
  unit : ∀ i, act i 1 = i
  comp : ∀ i a b, act (act i a) b = act i (a * b)
  start : Nonempty I
  inj : ∀ i, Function.Injective (act i)
  cover : ∀ s : ℕ → I, ∃ i, ∀ n, ∃ a, act i a = s n

end CoinSystem
end CantorSpace
end
