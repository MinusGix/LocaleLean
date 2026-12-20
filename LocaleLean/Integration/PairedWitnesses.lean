/-
Copyright (c) 2026 LocaleLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LocaleLean contributors
-/
import LocaleLean.Integration.SplitWitness

/-! # Binary splitting above a clear witness

Inside any prescribed open above u, the two sides cover the open
and intersect in precisely u. Their clear witnesses remain in Y.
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
variable (a d : ℕ → Clopen X)
def total (a : ℕ → Clopen X) := σSup (fun i => (a i).elt)

theorem le_total (i : ℕ) : (a i).elt ≤ total a := le_σSup (fun j => (a j).elt) i

theorem total_le {z} (k : ∀ i, (a i).elt ≤ z) : total a ≤ z := σSup_le _ _ k

theorem all_disjoint (m : Monotone a) (n : Monotone d)
    (h : ∀ i, Disjoint (a i).elt (d i).elt) : Disjoint (total a) (total d) := by
  have t (i) : Disjoint (total a) (d i).elt := by
    apply (d i).isCompl'.le_right_iff.mp
    apply total_le
    intro j
    apply (d i).isCompl'.le_right_iff.mpr
    exact (h (max j i)).mono (m (le_max_left j i)) (n (le_max_right j i))
  rw [disjoint_iff]
  change total a ⊓ (σSup fun i => (d i).elt) = ⊥
  rw [SigmaFrame.inf_σSup_eq]
  exact bot_unique (σSup_le _ _ fun i => (t i).le_bot)

theorem preserve (A : ℕ → X) (q : ∀ x y : X, (∀ i, A i ≤ x → A i ≤ y) → x ≤ y)
    (l : u ≤ z) (r : total a ≤ z) (t : Disjoint (total a) (total d))
    (p : ∀ i, Protect Y u z (A i) (a (i+1)) (d (i+1))) : D (u ⊔ total a) ≤ Y := by
  apply (clear_iff _ _).mpr
  intro x h
  apply q
  intro i s
  have w := (d (i+1)).isCompl'.le_right_iff.mpr (t.mono_right (le_total _ _))
  exact p i _ (sup_le l r) (sup_le_sup le_rfl (le_total _ _)) (sup_le_sup le_rfl w)
    ((inf_le_inf_left _ (openSub_mono s)).trans h)

end TwoOpens
open TwoOpens

include g b in
theorem paired (h : D u ≤ Y) (l : u ≤ z) :
    ∃ v w, v ⊔ w = z ∧ v ⊓ w = u ∧ D v ≤ Y ∧ D w ≤ Y := by
  obtain ⟨A,q⟩ := b
  obtain ⟨C,e⟩ := g z
  have d (i) := (le_σSup (fun j => (C j).elt) i).trans e.le
  let start : Pair z := ⟨⊥,⊥,bot_le,bot_le,disjoint_bot_left⟩
  choose next k using fun i a => step g h a (A i) (C i) (d i)
  let p : ℕ → Pair z := Nat.rec start next
  let a := fun i => (p i).left
  let s := fun i => (p i).right
  have ma : Monotone a := monotone_nat_of_le_succ fun i => (k i (p i)).1
  have ms : Monotone s := monotone_nat_of_le_succ fun i => (k i (p i)).2.1
  have t := all_disjoint a s ma ms fun i => (p i).sep
  have r := total_le a fun i => (p i).l
  have j := total_le s fun i => (p i).r
  refine ⟨_,_,le_antisymm (sup_le (sup_le l r) (sup_le l j)) ?_,?_,
    TwoOpens.preserve a s A q l r t (fun i => (k i (p i)).2.2.2.1),
    TwoOpens.preserve s a A q l j t.symm (fun i => (k i (p i)).2.2.2.2)⟩
  · exact e.ge.trans (σSup_le _ _ fun i => (k i (p i)).2.2.1.trans (sup_le_sup
      (le_sup_of_le_right (le_total a (i+1))) (le_sup_of_le_right (le_total s (i+1)))))
  rw [← sup_inf_left,t.eq_bot,sup_bot_eq]


end SigmaValuation.RegularAvoidance
end
