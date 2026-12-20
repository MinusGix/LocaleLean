/-
Copyright (c) 2026 LocaleLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LocaleLean contributors
-/
import LocaleLean.Integration.ExceptionMonoid

/-! # Full diagrams are actions with a countable covering property

Recover the index preorder and transition labels from the action.
Conversely the measured copies of any covered logic carry such an
action by precomposition.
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


def pre (c : CoinCopy ν) (a : Transition) : CoinCopy ν :=
  ⟨c.j.comp a.read,fun x => (c.price _).trans (a.acts.price x)⟩

theorem pre_le (c : CoinCopy ν) (a : Transition) : pre c a ≤ c :=
  CoinCopy.le_iff.mpr fun x => ⟨a.read x,rfl⟩

theorem pre_iff {c d : CoinCopy ν} (l : c ≤ d) (a : Transition) :
    pre d a = c ↔ CoinCopy.arrow c d l = a.run := by
  have t : Acts (CoinCopy.arrow c d l) (CoinCopy.transition l) :=
    ⟨CoinCopy.transition_price _,fun _ => rfl⟩
  constructor
  · intro k
    have e : CoinCopy.transition l = a.read := by
      apply SigmaFrameHom.ext
      intro x
      exact d.injective ((CoinCopy.transition_apply l x).trans
        (congrArg (fun b : CoinCopy ν => b.j x) k.symm))
    exact t.action_unique (by rw [e]; exact a.acts)
  intro k
  have e : CoinCopy.transition l = a.read := t.unique (by rw [k]; exact a.acts)
  apply copies_eq
  apply SigmaFrameHom.ext
  intro x
  exact (congrArg d.j (DFunLike.congr_fun e.symm x)).trans (CoinCopy.transition_apply _ _)

def letter {c d : CoinCopy ν} (l : c ≤ d) : Transition :=
  ⟨CoinCopy.arrow c d l,Acts.allowed (f := CoinCopy.transition l)
    ⟨CoinCopy.transition_price _,fun _ => rfl⟩⟩

theorem pre_letter {c d : CoinCopy ν} (l : c ≤ d) : pre d (letter l) = c :=
  (pre_iff l _).mpr rfl

def action (h : CoinCopy.Covers ν) : CopyAction (CoinCopy ν) where
  act := pre
  unit c := copies_eq (by
    change c.j.comp (1 : Transition).read = c.j
    rw [Transition.read_one,SigmaFrameHom.comp_id])
  comp c a b := copies_eq (by
    change (c.j.comp a.read).comp b.read = c.j.comp (a * b).read
    rw [Transition.read_mul,SigmaFrameHom.comp_assoc])
  start := (h.one ⊥).nonempty
  inj c a b k := Transition.ext (((pre_iff (pre_le c a) a).mp rfl).symm.trans
    ((pre_iff (pre_le c a) b).mp k.symm))
  cover s := by
    obtain ⟨c,k⟩ := h.upper s
    exact ⟨c,fun n => ⟨_,pre_letter (k n)⟩⟩

namespace CopyAction
variable (A : CopyAction I)

def below (i j : I) := ∃ a, A.act j a = i

@[instance_reducible] def order : Preorder I where
  le := A.below
  le_refl i := ⟨1,A.unit i⟩
  le_trans i j k := by
    rintro ⟨a,rfl⟩ ⟨b,rfl⟩
    exact ⟨b * a,(A.comp _ _ _).symm⟩

def diagram : letI := A.order
    ExceptionDiagram I step := by
  letI := A.order
  let t := fun {i j : I} (l : i ≤ j) => (show A.below i j from l).choose
  have k {i j : I} (l : i ≤ j) : A.act j (t l) = i := (show A.below i j from l).choose_spec
  refine ⟨fun {_ _} l => (t l).run,fun _ => Transition.allowed _,?_,?_,A.start,?_⟩
  · intro i
    have e : t (le_refl i) = 1 := A.inj i ((k (le_refl i)).trans (A.unit i).symm)
    rw [e]
    rfl
  · intro i j u l m
    have e : t m * t l = t (l.trans m) := A.inj u (by
      rw [← A.comp,k m,k l,k (l.trans m)])
    exact congrArg Transition.run e
  intro s
  obtain ⟨u,p⟩ := A.cover s
  exact ⟨u,p⟩

theorem label (i : I) (a : Transition) :
    letI := A.order
    ∃ l : A.act i a ≤ i, A.diagram.arrow l = a.run := by
  let := A.order
  have l : A.below (A.act i a) i := ⟨a,rfl⟩
  exact ⟨l,congrArg Transition.run (A.inj _ l.choose_spec)⟩

theorem full : letI := A.order
    A.diagram.Full := by
  let := A.order
  intro j t k
  refine ⟨A.act j ⟨t,k⟩,A.label j _,?_⟩
  rintro i ⟨l,e⟩
  have b : A.below i j := l
  have r : b.choose = ⟨t,k⟩ := Transition.ext e
  rw [← r]
  exact b.choose_spec.symm

end CopyAction
end CoinSystem
end CantorSpace
end
