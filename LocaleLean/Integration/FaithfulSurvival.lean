/-
Copyright (c) 2026 LocaleLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LocaleLean contributors
-/
import LocaleLean.Integration.ExceptionDiagram
import LocaleLean.Integration.SurvivalInterval

/-! # A diagram criterion for faithful regular realizations

A survival pattern comes from an observation map into a regular
faithfully measured logic precisely when it is the set of tests
surviving all outgoing arrows at a node of an abstract diagram.
The index and target can be taken in the same universe.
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
variable {D : CoinSystem ι} {i j k : ι} (r : Priced D)
  (T : ExceptionDiagram ι step)
open SigmaValuation.ExactChange

theorem cover_of_copy (c : CoinCopy ν) (g : IsRegularσFrame Y) (f : Random.IsFaithful ν) :
    CoinCopy.Covers ν := by
  have p : IsProbabilityValuation ν :=
    ⟨by rw [← c.j.map_top,c.price,IsProbabilityValuation.measure_top]⟩
  exact CoinCopy.covers f g (no_atom_of_coin_map c.j)

theorem of_copy (c : CoinCopy ν) (h : CoinCopy.Covers ν) :
    (diagram (priced_ofCovers h)).live c = survivors μ (pullback c.j) :=
  (live _ _).trans (persistent_ofCovers h c)

theorem of_node (i : ι) :
    T.live i = survivors μ (pullback (Priced.node (priced T) i).j) :=
  (live_system T i).trans (Priced.survival (priced T) i).symm

theorem faithful_iff (S : Set Exact) :
    (∃ (Y : Type u) (_ : SigmaFrame Y) (ν : SigmaValuation Y)
      (c : CoinCopy ν), IsRegularσFrame Y ∧ Random.IsFaithful ν ∧
        survivors μ (pullback c.j) = S) ↔
    ∃ (ι : Type u) (_ : Preorder ι) (T : ExceptionDiagram ι step) (i : ι), T.live i = S := by
  constructor
  · rintro ⟨Y,_,ν,c,g,f,rfl⟩
    exact ⟨CoinCopy ν,inferInstance,_,c,of_copy c (cover_of_copy c g f)⟩
  rintro ⟨ι,_,T,i,rfl⟩
  have h := Priced.covers (priced T)
  exact ⟨_,inferInstance,_,Priced.node (priced T) i,h.regular,h.faithful,(of_node T i).symm⟩

def retained (t : Exact → Exact) : Set Exact :=
  {p | ¬ IsBot (t p)}

theorem retained_iff {t : Exact → Exact} {f : X →σ X} (a : Acts t f) :
    retained t = survivors μ (pullback f) := by
  ext p
  change (¬ IsBot (t p)) ↔ pullback f p.val.val ≠ ⊥
  rw [a.rule,bot_iff]

theorem countable_iff (S : Set Exact) :
    (∃ (Y : Type) (_ : SigmaFrame Y) (ν : SigmaValuation Y) (c : CoinCopy ν),
      IsRegularσFrame Y ∧ Random.IsFaithful ν ∧ SigmaFrame.HasCountableBasis Y ∧
        survivors μ (pullback c.j) = S) ↔
    ∃ t, MeasuredArrow step t ∧ retained t = S := by
  constructor
  · rintro ⟨Y,_,ν,c,g,f,d,rfl⟩
    have h := cover_of_copy c g f
    obtain ⟨e,k⟩ := h.terminal_iff.mpr d
    let T := diagram (priced_ofCovers h)
    have l : c ≤ e := CoinCopy.le_iff.mpr fun x => k _
    refine ⟨T.arrow l,T.acts l,?_⟩
    rw [← of_copy c h]
    ext p
    refine ⟨fun m a i q => ?_,fun m => m _ l⟩
    have w : a ≤ e := CoinCopy.le_iff.mpr fun x => k _
    have z := (T.acts w).1.bot _ q
    rw [← Function.comp_apply (f := T.arrow w) (g := T.arrow i),T.comp] at z
    exact m z
  rintro ⟨t,a,rfl⟩
  obtain ⟨f,k,_⟩ := (allowed_iff _).mp a
  exact ⟨X,inferInstance,μ,⟨f,k.price⟩,ClopenGenerated.regular random_clopen_cover,
    randomValuation_faithful,random_basis,(retained_iff k).symm⟩

end CoinSystem
end CantorSpace
end
