/-
Copyright (c) 2026 LocaleLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LocaleLean contributors
-/
import LocaleLean.Integration.SurvivalCriterion

/-! # What the disappearance predicate determines

Two changes with the same surviving exact nulls agree about
disappearance on every null, and about every comparison on nulls.
If neither change removes a positive region, they induce precisely
the same order on *all* old regions. The order test uses no choice
of original observations once the ambient lattice is reconstructed.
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


omit m fit in
theorem removed_iff (fit : IsFitted X) (b : X →σ Y) (N : μ.nullPieces) :
    pullback b N.val = ⊥ ↔
      ∃ p : μ.exactPieces, N ≤ p.val ∧ p ∉ survivors μ (pullback b) := by
  constructor
  · intro z
    obtain ⟨G,g,l,r⟩ := removed_gdelta fit b z
    obtain ⟨q,h,e⟩ := null_gdelta_envelope μ N
    let p : Q := ⟨⟨G ⊓ q.val,μ.nullPieces_lower inf_le_right q.property⟩,g.binary_inf fit e⟩
    exact ⟨p,le_inf l h,fun k => k (bot_unique
      ((pullback_mono b (show p.val.val ≤ G from inf_le_left)).trans r.le))⟩
  rintro ⟨p,l,e⟩
  exact bot_unique ((pullback_mono b (show N.val ≤ p.val.val from l)).trans
    (not_not.mp e).le)

include fit m in
theorem compare_region (A B : L) :
    F A ≤ F B ↔ ∀ D ≤ A, Disjoint D B → F D = ⊥ := by
  refine ⟨fun l D a b => ?_,fun k => ?_⟩
  · rw [← inf_eq_left.mpr ((m.mono a).trans l),← m.map_inf,b.eq_bot,m.map_bot]
  by_contra n
  obtain ⟨u,l,e⟩ := closed_witness fit m n
  exact e (k _ inf_le_left ((closedSub_isCompl_openSub u).disjoint.mono inf_le_right l))

def Vanishes (μ : SigmaValuation X) (S : Set μ.exactPieces) (A : L) :=
  ∃ p : μ.exactPieces, A ≤ p.val.val ∧ p ∉ S

def NoPositiveLoss (μ : SigmaValuation X) (F : SigmaSublocale X → K) :=
  ∀ A : SigmaSublocale X, F A = ⊥ → A ∈ μ.nullPieces

variable {b : X →σ Y}
include fit

theorem compare_null (N : μ.nullPieces) (A : L) :
    pullback b N.val ≤ pullback b A ↔
      ∀ D ≤ N.val, Disjoint D A → Vanishes μ (survivors μ (pullback b)) D := by
  rw [compare_region fit (coframe_pullback b)]
  exact forall_congr' fun D => forall_congr' fun l => forall_congr' fun _ =>
    removed_iff fit b ⟨D,μ.nullPieces_lower l N.property⟩

theorem vanish_iff (z : NoPositiveLoss μ (pullback b)) (A : L) :
    pullback b A = ⊥ ↔ Vanishes μ (survivors μ (pullback b)) A := by
  refine ⟨fun e => (removed_iff fit b ⟨A,z A e⟩).mp e,?_⟩
  rintro ⟨p,l,n⟩
  exact bot_unique ((pullback_mono b l).trans (not_not.mp n).le)

theorem compare_all (z : NoPositiveLoss μ (pullback b)) (A B : L) :
    pullback b A ≤ pullback b B ↔
      ∀ D ≤ A, Disjoint D B → Vanishes μ (survivors μ (pullback b)) D := by
  rw [compare_region fit (coframe_pullback b)]
  simp only [vanish_iff fit z]

theorem comparison_order {Z : Type*} [SigmaFrame Z] {c : X →σ Z}
    (z : NoPositiveLoss μ (pullback b)) :
    survivors μ (pullback c) ⊆ survivors μ (pullback b) ↔
      ∀ A B : L, pullback b A ≤ pullback b B → pullback c A ≤ pullback c B := by
  constructor
  · intro l A B k
    apply (compare_region fit (coframe_pullback c) _ _).mpr
    intro D i j
    obtain ⟨p,m,n⟩ := (compare_all fit z _ _).mp k D i j
    have e : pullback c p.val.val = ⊥ := not_not.mp (fun h => n (l h))
    exact bot_unique ((pullback_mono c m).trans e.le)
  intro k p h n
  exact h (bot_unique ((k _ ⊥ (n.trans (pullback_bot _).symm).le).trans (pullback_bot c).le))

end ExactChange
end SigmaValuation
end
