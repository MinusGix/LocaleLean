/-
Copyright (c) 2026 LocaleLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LocaleLean contributors
-/
import LocaleLean.Integration.FaithfulSurvival

/-! # Recognizing the full diagram of measured copies

A single test suffices. For each target node and every allowed
arrow there must be exactly one input node below it with that
transition. A partial listing can always be completed by taking
all precompositions, identifying repetitions.
-/

namespace Order.ExceptionDiagram
variable {P ι : Type*} [PartialOrder P] [Preorder ι] {s : P ≃o P}

def Full (T : ExceptionDiagram ι s) :=
  ∀ j (t : P → P), MeasuredArrow s t → ∃! i, ∃ h : i ≤ j, T.arrow h = t

end Order.ExceptionDiagram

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

theorem copies_eq (l : c.j = d.j) : c = d := by
  cases c
  cases d
  congr

theorem incoming (d : CoinCopy ν) (t : Exact → Exact) (a : MeasuredArrow step t) :
    ∃! c, ∃ l : c ≤ d, CoinCopy.arrow c d l = t := by
  obtain ⟨f,e,_⟩ := (allowed_iff _).mp a
  let c : CoinCopy ν := ⟨d.j.comp f,fun u => (d.price _).trans (e.price u)⟩
  have l : c ≤ d := CoinCopy.le_iff.mpr fun u => ⟨f u,rfl⟩
  have k : CoinCopy.transition l = f :=
    SigmaFrameHom.ext fun u => d.injective (CoinCopy.transition_apply l u)
  have r : Acts (CoinCopy.arrow c d l) (CoinCopy.transition l) :=
    ⟨CoinCopy.transition_price l,fun _ => rfl⟩
  refine ⟨c,⟨l,r.action_unique (by rwa [k])⟩,?_⟩
  rintro b ⟨i,h⟩
  have g : Acts t (CoinCopy.transition i) :=
    h ▸ (show Acts (CoinCopy.arrow b d i) (CoinCopy.transition i) from
      ⟨CoinCopy.transition_price i,fun _ => rfl⟩)
  apply copies_eq
  apply SigmaFrameHom.ext
  intro u
  exact (CoinCopy.transition_apply i u).symm.trans
    (congrArg d.j (DFunLike.congr_fun (g.unique e) u))

structure Listing (T : ExceptionDiagram ι step) (ν : SigmaValuation Y) where
  node : ι → CoinCopy ν
  mono : Monotone node
  cofinal : ∀ c, ∃ i, c ≤ node i
  rule : ∀ {i j} (l : i ≤ j), CoinCopy.arrow _ _ (mono l) = T.arrow l

namespace Listing
variable (E : Listing T ν)

theorem full (sur : Function.Surjective E.node) (inj : Function.Injective E.node)
    (refl : ∀ i j, E.node i ≤ E.node j → i ≤ j) : T.Full := by
  intro j t h
  obtain ⟨c,⟨l,k⟩,m⟩ := incoming (E.node j) t h
  obtain ⟨i,rfl⟩ := sur c
  refine ⟨i,⟨refl _ _ l,(E.rule _).symm.trans k⟩,?_⟩
  rintro z ⟨v,p⟩
  exact inj (m (E.node z) ⟨E.mono v,(E.rule v).trans p⟩)

theorem lift (h : T.Full) {c : CoinCopy ν} (l : c ≤ E.node j) :
    ∃ i, i ≤ j ∧ E.node i = c := by
  let t := CoinCopy.arrow c (E.node j) l
  have w : MeasuredArrow step t := Acts.allowed (f := CoinCopy.transition l)
    ⟨CoinCopy.transition_price l,fun _ => rfl⟩
  obtain ⟨i,⟨d,e⟩,_⟩ := h j t w
  exact ⟨i,d,(incoming _ t w).unique ⟨E.mono d,(E.rule d).trans e⟩ ⟨l,rfl⟩⟩

theorem onto (h : T.Full) : Function.Surjective E.node := by
  intro c
  obtain ⟨j,l⟩ := E.cofinal c
  obtain ⟨i,_,e⟩ := E.lift h l
  exact ⟨i,e⟩

theorem inj (h : T.Full) : Function.Injective E.node := by
  intro i j e
  obtain ⟨k,w⟩ := T.upper fun n => if n = 0 then i else j
  have a : i ≤ k := w 0
  have b : j ≤ k := w 1
  have v (c d : CoinCopy ν) (r : c = d) (l : c ≤ E.node k) (m : d ≤ E.node k) :
      CoinCopy.arrow _ _ l = CoinCopy.arrow _ _ m := by subst d; rfl
  exact (h k _ (T.acts a)).unique ⟨a,rfl⟩ ⟨b,(E.rule b).symm.trans
    ((v _ _ e.symm (E.mono b) (E.mono a)).trans (E.rule a))⟩

theorem order (h : T.Full) : E.node i ≤ E.node j ↔ i ≤ j := by
  refine ⟨fun l => ?_,fun l => E.mono l⟩
  obtain ⟨a,v,e⟩ := E.lift h l
  exact E.inj h e ▸ v

def iso (h : T.Full) : ι ≃o CoinCopy ν where
  toEquiv := Equiv.ofBijective E.node ⟨E.inj h,E.onto h⟩
  map_rel_iff' := E.order h

end Listing
end CoinSystem
end CantorSpace
end
