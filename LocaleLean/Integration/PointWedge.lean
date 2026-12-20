/-
Copyright (c) 2026 LocaleLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LocaleLean contributors
-/
import LocaleLean.Integration.PointNeighborhoods

/-! # Two pointed σ-locales joined at the distinguished point

The glued atom can be charged by a finite region law exactly when
both original atoms can. The maps to the two original logics are
surjective. No hypothesis on the sizes of bases is used.
-/

open SigmaCompleteLattice SigmaValuation
namespace SigmaFrame
variable {X Y : Type*} [SigmaFrame X] [SigmaFrame Y]

/-- Identify one point of each of two spaces. -/
def Wedge (p : Point X) (q : Point Y) := {t : X × Y // p t.1 = q t.2}

namespace Wedge
variable (p : Point X) (q : Point Y)
instance : PartialOrder (Wedge p q) := inferInstanceAs (PartialOrder (Subtype _))

def fst (a : Wedge p q) : X := a.val.1
def snd (a : Wedge p q) : Y := a.val.2

theorem agree (a : Wedge p q) : p (fst p q a) = q (snd p q a) := a.property

instance : SigmaFrame (Wedge p q) where
  inf a b := ⟨(fst p q a ⊓ fst p q b,snd p q a ⊓ snd p q b),by
    change p (_ ⊓ _) = q (_ ⊓ _)
    rw [p.map_inf,q.map_inf,agree,agree]⟩
  sup a b := ⟨(fst p q a ⊔ fst p q b,snd p q a ⊔ snd p q b),by
    change p (_ ⊔ _) = q (_ ⊔ _)
    rw [p.map_sup,q.map_sup,agree,agree]⟩
  top := ⟨(⊤,⊤),p.map_top.trans q.map_top.symm⟩
  bot := ⟨(⊥,⊥),p.map_bot.trans q.map_bot.symm⟩
  inf_le_left _ _ := ⟨inf_le_left,inf_le_left⟩
  inf_le_right _ _ := ⟨inf_le_right,inf_le_right⟩
  le_inf _ _ _ h k := ⟨le_inf h.1 k.1,le_inf h.2 k.2⟩
  le_sup_left _ _ := ⟨le_sup_left,le_sup_left⟩
  le_sup_right _ _ := ⟨le_sup_right,le_sup_right⟩
  sup_le _ _ _ h k := ⟨sup_le h.1 k.1,sup_le h.2 k.2⟩
  le_top _ := ⟨le_top,le_top⟩
  bot_le _ := ⟨bot_le,bot_le⟩
  σSup f := ⟨(σSup (fst p q ∘ f),σSup (snd p q ∘ f)),by
    change p (σSup _) = q (σSup _)
    rw [p.map_σSup,q.map_σSup]
    exact congrArg σSup (funext fun i => agree p q (f i))⟩
  le_σSup f i := ⟨le_σSup (fst p q ∘ f) i,le_σSup (snd p q ∘ f) i⟩
  σSup_le _ _ h := ⟨σSup_le _ _ fun i => (h i).1,σSup_le _ _ fun i => (h i).2⟩
  inf_σSup_le a f := ⟨(inf_σSup_eq (fst p q a) (fst p q ∘ f)).le,
    (inf_σSup_eq (snd p q a) (snd p q ∘ f)).le⟩

def first : Wedge p q →σ X where
  toFun := fst p q
  map_bot' := rfl
  map_top' := rfl
  map_inf' _ _ := rfl
  map_σSup' _ := rfl

def second : Wedge p q →σ Y where
  toFun := snd p q
  map_bot' := rfl
  map_top' := rfl
  map_inf' _ _ := rfl
  map_σSup' _ := rfl

theorem first_onto : Function.Surjective (first p q) := by
  intro x
  by_cases e : p x
  · exact ⟨⟨(x,⊤),(eq_true e).trans q.map_top.symm⟩,rfl⟩
  exact ⟨⟨(x,⊥),(eq_false e).trans q.map_bot.symm⟩,rfl⟩

theorem second_onto : Function.Surjective (second p q) := by
  intro y
  by_cases e : q y
  · exact ⟨⟨(⊤,y),p.map_top.trans (eq_true e).symm⟩,rfl⟩
  exact ⟨⟨(⊥,y),p.map_bot.trans (eq_false e).symm⟩,rfl⟩

def joint : Point (Wedge p q) := p.comp (first p q)

theorem joint_eq : joint p q = q.comp (second p q) := by
  ext a
  exact (agree p q a).to_iff

open SigmaValuation.FiniteLaw

theorem joint_iff : (pointLaw (joint p q)).BooleanContinuity ↔
    (pointLaw p).BooleanContinuity ∧ (pointLaw q).BooleanContinuity := by
  constructor
  · intro h
    refine ⟨point_on_quotient p _ (first_onto p q) h,
      point_on_quotient q _ (second_onto p q) ?_⟩
    rwa [← joint_eq]
  simp only [Point.boolean_iff_refines]
  rintro ⟨h,k⟩ u yes
  obtain ⟨a,b,t,n,l⟩ := h (fst p q ∘ u) yes
  obtain ⟨c,d,v,m,r⟩ := k (snd p q ∘ u) (fun i => (agree _ _ _).mp (yes i))
  exact ⟨⟨(a,c),(eq_true t).trans (eq_true v).symm⟩,
    ⟨(b,d),(eq_false n).trans (eq_false m).symm⟩,t,n,fun i => ⟨l i,r i⟩⟩

end Wedge
end SigmaFrame
