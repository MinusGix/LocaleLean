/-
Copyright (c) 2026 LocaleLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LocaleLean contributors
-/
import LocaleLean.Integration.RegularMeets

/-! # Protecting the least dense part on two sides of a split

Given D(u) ≤ Y, partition an open z above u into two opens meeting
along u. The two new closed complements will again have their least
dense parts in Y. One clopen at a time protects the required tests.
This is a σ-frame argument and uses no valuation.
-/

open Order SigmaCompleteLattice SigmaValuation SigmaSublocale LocaleLean.Integration
noncomputable section
namespace SigmaValuation.RegularAvoidance
variable {X : Type*} [SigmaFrame X]
  (g : ClopenGenerated X) (b : SigmaFrame.HasCountableBasis X)
  {Y K : SigmaSublocale X} {u v w z : X}
local notation "L" => SigmaSublocale X
local notation "D" => (fun u : X => clearCongr (SigmaIdeal.principal u))

namespace TwoOpens
include g in
theorem certificate (T : L) (z u : X) :
    ∃ c : Clopen X, c.elt ≤ z ∧
      (T ≤ openSub z → T ⊓ openSub c.elt ≤ openSub u → T ≤ openSub u) := by
  obtain ⟨f,e⟩ := g z
  by_contra! h
  have l (i) := h (f i) ((le_σSup (fun j => (f j).elt) i).trans e.le)
  apply (l 0).2.2
  rw [← inf_eq_left.mpr (l 0).1,← e,inf_openSub_σSup]
  exact SigmaSublocale.iSup_le _ _ fun i => (l i).2.1

/-- The two finite lists of allocations have no overlap. -/
structure Pair (z : X) where
  left : Clopen X
  right : Clopen X
  l : left.elt ≤ z
  r : right.elt ≤ z
  sep : Disjoint left.elt right.elt

def Pair.swap (p : Pair z) : Pair z := ⟨p.right,p.left,p.r,p.l,p.sep.symm⟩

/-- One test on the left is secured for every future allocation. -/
def Protect (Y : L) (u z x : X) (a d : Clopen X) :=
  ∀ v ≤ z, u ⊔ a.elt ≤ v → v ≤ u ⊔ d.compl →
    Y ⊓ openSub x ≤ openSub v → x ≤ v

include g in
theorem allocate (h : D u ≤ Y) (p : Pair z) (x : X) (c : Clopen X) (l : c.elt ≤ z) :
    ∃ q : Pair z, p.left = q.left ∧ p.right ≤ q.right ∧
      c.elt ≤ q.left.elt ⊔ q.right.elt ∧ Protect Y u z x q.left q.right := by
  obtain ⟨d,t,m⟩ := certificate g (Y ⊓ openSub x) z (u ⊔ p.left.elt)
  let b := p.right ⊔ ((c ⊔ d) ⊓ p.leftᶜ)
  have r : b.elt ≤ z := sup_le p.r (inf_le_left.trans (sup_le l t))
  have s : Disjoint p.left.elt b.elt :=
    disjoint_sup_right.mpr ⟨p.sep,p.left.isCompl'.disjoint.mono_right inf_le_right⟩
  have v : c.elt ⊔ d.elt ≤ p.left.elt ⊔ b.elt := by
    rw [sup_comm p.left.elt]
    apply p.left.isCompl'.symm.le_sup_right_iff_inf_left_le.mpr
    exact le_sup_right
  refine ⟨⟨_,_,p.l,r,s⟩,rfl,le_sup_left,le_sup_left.trans v,?_⟩
  intro y yz a w e
  apply le_trans _ a
  apply (clear_iff _ _).mp (clear_extend h ⟨_,p.left.isCompl'⟩)
  apply m (e.trans (openSub_mono yz))
  refine (inf_le_inf_right _ e).trans ?_
  rw [← openSub_inf]
  apply openSub_mono
  have j : y ⊓ b.elt ≤ u := b.isCompl'.le_sup_right_iff_inf_left_le.mp w
  have i := inf_le_inf_left y (le_sup_right.trans v)
  rw [inf_sup_left] at i
  exact i.trans (sup_le (inf_le_right.trans le_sup_right) (j.trans le_sup_left))


include g in
theorem step (h : D u ≤ Y) (p : Pair z) (x : X) (c : Clopen X) (l : c.elt ≤ z) :
    ∃ q : Pair z, p.left ≤ q.left ∧ p.right ≤ q.right ∧
      c.elt ≤ q.left.elt ⊔ q.right.elt ∧
      Protect Y u z x q.left q.right ∧ Protect Y u z x q.right q.left := by
  obtain ⟨m,a,d,k,t⟩ := allocate g h p x c l
  obtain ⟨n,w,i,_,r⟩ := allocate g h m.swap x ⊥ bot_le
  change m.right = n.left at w
  change m.left ≤ n.right at i
  refine ⟨n.swap,a.le.trans i,d.trans w.le,k.trans (sup_le_sup i w.le),?_,r⟩
  intro y s v p l
  exact t y s ((sup_le_sup le_rfl (show m.left.elt ≤ n.right.elt from i)).trans v)
    (p.trans (sup_le_sup le_rfl (congrArg Clopen.compl w).ge)) l

end TwoOpens

end SigmaValuation.RegularAvoidance
end
