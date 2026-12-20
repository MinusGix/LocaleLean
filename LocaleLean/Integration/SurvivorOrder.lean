/-
Copyright (c) 2026 LocaleLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LocaleLean contributors
-/
import LocaleLean.Integration.Survival
import LocaleLean.Integration.ExtendCongruence

/-! # Recovering inverse image comparisons from the survivors

On the exact null tests every failed comparison has a surviving
witness cut out by a closed sublocale and disjoint from the test
on the right. This is precisely separativity in the survivor order.
-/

open Order SigmaSublocale SigmaCompleteLattice
noncomputable section
namespace SigmaValuation
variable {X Y : Type*} [SigmaFrame X] [SigmaFrame Y] {μ : SigmaValuation X}
local notation "Q" => (μ.exactPieces)
local notation "L" => SigmaSublocale X
namespace ExactChange
variable {K : Type*} [Coframe K] {F : SigmaSublocale X → K}
  (fit : IsFitted X) (m : IsCoframeMap F)


def survivors (μ : SigmaValuation X) (F : SigmaSublocale X → K) : Set μ.exactPieces :=
  {p | F p.val.val ≠ ⊥}

def zero (μ : SigmaValuation X) : μ.exactPieces :=
  ⟨⟨⊥,μ.outerSub_bot⟩,by
    change IsGDelta (⊥ : L)
    rw [← openSub_bot]
    exact Delta.ofOpen _⟩

theorem bottom (μ : SigmaValuation X) : IsBot (zero μ) :=
  fun _ => bot_le (α := L)

include m fit

theorem closed_witness {A B : SigmaSublocale X} (n : ¬ F A ≤ F B) :
    ∃ u, B ≤ openSub u ∧ F (A ⊓ closedSub u) ≠ ⊥ := by
  by_contra! h
  apply n
  have e : B = InfSet.sInf {Z : L | ∃ u, B ≤ openSub u ∧ Z = openSub u} :=
    isFitted_iff_eq_sInf.mp fit B
  conv_rhs => rw [e,m.map_sInf]
  apply _root_.le_sInf
  rintro _ ⟨_,⟨u,l,rfl⟩,rfl⟩
  exact (m.isCompl (openSub_isCompl_closedSub u)).le_left_iff.mpr
    (disjoint_iff.mpr ((m.map_inf _ _).symm.trans (h u l)))

theorem dense_iff (p q : Q) :
    DenseBelow (survivors μ F) p q ↔ F p.val.val ≤ F q.val.val := by
  constructor
  · intro k
    by_contra n
    obtain ⟨u,l,t⟩ := closed_witness fit m n
    let v : Delta X := ⟨_,gdelta_of_complemented fit ⟨_,closedSub_isCompl_openSub u⟩⟩
    obtain ⟨z,b,i,j⟩ := k (cut p v) (show F (closedSub u ⊓ p.val.val) ≠ ⊥ from
      by rwa [inf_comm]) (inf_le_right (α := L))
    have d : z.val.val ≤ closedSub u :=
      (show z.val.val ≤ closedSub u ⊓ p.val.val from i).trans inf_le_left
    have e := (openSub_isCompl_closedSub u).disjoint
      ((show z.val.val ≤ q.val.val from j).trans l) d
    exact b ((congrArg F (bot_unique e)).trans m.map_bot)
  intro k x a i
  refine ⟨cut q (includeTest x),?_,inf_le_left (α := L),inf_le_right (α := L)⟩
  change F (x.val.val ⊓ q.val.val) ≠ ⊥
  rw [m.map_inf,inf_eq_left.mpr ((m.mono (show x.val.val ≤ p.val.val from i)).trans k)]
  exact a

theorem necessary (μ : SigmaValuation X) : Survival (survivors μ F) where
  upper := fun _ _ l a => ne_bot_of_le_ne_bot a (m.mono l)
  bot p n := by
    rw [le_antisymm (n (zero μ)) (bottom μ _)]
    exact fun a => a m.map_bot
  prime a b c l k := by
    by_contra! f
    have x : F a.val.val = ⊥ := not_not.mp f.1
    have y : F b.val.val = ⊥ := not_not.mp f.2
    exact k (by rw [(exact_lub _ _ _).mp l,m.map_sup,x,y,sup_idem])
  meet a k f b l d := by
    have e : F a.val.val ≤ F b.val.val := by
      rw [(exact_glb _ _).mp l,m.map_iInf]
      exact _root_.le_iInf fun i => (dense_iff fit m _ _).mp (d i)
    exact (dense_iff fit m a b).mpr e _ k le_rfl

theorem same_iff (p q : Q) :
    SameTests (survivors μ F) p q ↔ F p.val.val = F q.val.val := by
  rw [SameTests,dense_iff fit m,dense_iff fit m,le_antisymm_iff]

end ExactChange
end SigmaValuation
end
