/-
Copyright (c) 2026 LocaleLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LocaleLean contributors
-/
import LocaleLean.Integration.PastingDecisions
import LocaleLean.Integration.CountableHitTests

/-! # Countable tests whose every complete answer is empty -/

open Order LocaleLean.Integration
noncomputable section
namespace Order
variable {L M : Type*} [Coframe L] [Coframe M] {A B : L} {F : L → M}

/-- No nonzero region simultaneously settles all tests.
This does not require a valuation. -/
def VanishingTests (L : Type*) [Coframe L] : Prop :=
  ∃ W : ℕ → Clopen L, ∀ Y : L, (∀ i, Y ≤ (W i).elt ∨ Y ≤ (W i).compl) → Y = ⊥

open SigmaCompleteLattice SigmaSublocale in
theorem vanishing_of_no_atoms {X : Type*} [SigmaFrame X] (fit : IsFitted X)
    (b : SigmaFrame.HasCountableBasis X) (n : ∀ Y : SigmaSublocale X, ¬ IsAtom Y) :
    VanishingTests (SigmaSublocale X) := by
  classical
  obtain ⟨B,k⟩ := b
  refine ⟨fun i => ⟨_,_,openSub_isCompl_closedSub (B i)⟩,fun Y h => ?_⟩
  by_contra z
  apply n Y
  refine ⟨z,fun Z l => ?_⟩
  by_contra d
  apply l.not_ge
  apply fit
  intro x a
  by_contra p
  let u i := if B i ≤ x then B i else ⊥
  have e : x = σSup u := by
    refine le_antisymm (k x _ fun i t => ?_) (σSup_le _ _ fun i => ?_)
    · have w := le_σSup u i
      rwa [show u i = B i from ite_eq_left t] at w
    · unfold u
      split
      · assumption
      · exact bot_le
  apply d
  rw [← inf_eq_left.mpr a,e,inf_openSub_σSup]
  apply bot_unique
  apply SigmaSublocale.iSup_le
  intro i
  unfold u
  split
  next m =>
    have q : Y ≤ closedSub (B i) := (h i).resolve_left fun t =>
      p (t.trans (openSub_mono m))
    exact (openSub_isCompl_closedSub _).symm.disjoint
      ((inf_le_left.trans l.le).trans q) inf_le_right
  · rw [openSub_bot,inf_bot_eq]

namespace VanishingTests

def exits (t : ℕ → Clopen L) (i : ℕ) := t i ⊓ (t (i+1))ᶜ

theorem partition {t : ℕ → Clopen L} (z : t 0 = ⊤) (d : Antitone t)
    (h : ∀ Y : L, (∀ i, Y ≤ (t i).elt) → Y = ⊥) :
    RegionsCover (exits t) ⊤ ∧ Pairwise (fun i j => Disjoint (exits t i) (exits t j)) := by
  have p (i j) (m : i < j) : Disjoint (exits t i) (exits t j) :=
    isCompl_compl.symm.disjoint.mono inf_le_right (inf_le_left.trans (d m))
  refine ⟨fun Y => ⟨fun l i => l.trans bot_le,fun k => ?_⟩,fun i j m =>
    m.lt_or_gt.elim (p i j) (fun v => (p j i v).symm)⟩
  suffices o : ∀ i, Y ≤ (t i).elt from (h Y o).le
  intro i
  induction i with
  | zero => rw [z,Clopen.coe_top]; exact le_top
  | succ i ih =>
    have q : Y ≤ (t i).compl ⊔ (t (i+1)).elt := k i
    exact (t i).isCompl'.inf_left_le_of_le_sup_right (q.trans_eq (sup_comm _ _))
      |>.trans' (inf_eq_left.mpr ih).ge

end VanishingTests
end Order
end
