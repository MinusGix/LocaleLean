/-
Copyright (c) 2026 LocaleLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LocaleLean contributors
-/
import LocaleLean.Integration.PointJoins

/-! # A test on true observations alone

A point can be charged by a finite region law iff every countable
list of its true reports admits a single true report implying all
the others modulo a single false report. It suffices to test whether
the atom detects countable joins of closed regions.
-/

open SigmaCompleteLattice SigmaValuation
open SigmaSublocale (closedSub)
namespace Point
variable {X : Type*} [SigmaFrame X] (p : Point X)

def RefinesSequences := ∀ u : ℕ → X, (∀ n, p (u n)) →
  ∃ a b : X, p a ∧ ¬ p b ∧ ∀ n, a ≤ b ⊔ u n

theorem misses {Z : SigmaSublocale X} (h : ¬ SigmaSublocale.kernel p ≤ Z) :
    ∃ a b, p a ∧ ¬ p b ∧ Z.rel a b := by
  by_contra! k
  exact h (fun a b e => propext ⟨fun m => Classical.byContradiction fun n => k a b m n e,
    fun m => Classical.byContradiction fun n => k b a m n (Z.symm e)⟩)

def DetectsClosed := ∀ u : ℕ → X, SigmaSublocale.kernel p ≤ σSup (closedSub ∘ u) →
  ∃ n, SigmaSublocale.kernel p ≤ closedSub (u n)

theorem refines_of_closed (h : p.DetectsClosed) : p.RefinesSequences := by
  intro u t
  have n : ¬ SigmaSublocale.kernel p ≤ σSup (closedSub ∘ u) := by
    intro l
    obtain ⟨i,k⟩ := h u l
    have e : p (u i) = p ⊥ := k _ _ (show u i ⊔ u i = ⊥ ⊔ u i by simp)
    exact (show p ⊥ = False from p.map_bot).mp (e.mp (t i))
  obtain ⟨a,b,y,z,r⟩ := p.misses n
  change (SigmaSublocale.sSup (Set.range (closedSub ∘ u))).rel a b at r
  rw [← SigmaSublocale.iSup_eq_sSup,SigmaSublocale.iSup_rel] at r
  exact ⟨a,b,y,z,fun i => le_sup_left.trans (show a ⊔ u i = b ⊔ u i from r i).le⟩

theorem detects_of_refines (h : p.RefinesSequences) : DetectsJoins (SigmaSublocale.kernel p) := by
  intro f l
  by_contra! miss
  choose u v yes no eq using fun i => p.misses (miss i)
  obtain ⟨a,b,pa,pb,c⟩ := h u yes
  let w := b ⊔ σSup v
  have n : ¬ p w := by
    rw [show w = b ⊔ σSup v from rfl,p.map_sup,p.map_σSup]
    exact fun e => Or.elim e pb (fun t => (Point.σSup_prop_iff _ |>.mp t).elim no)
  have r : (σSup f).rel (a ⊔ w) w := by
    change (SigmaSublocale.sSup (Set.range f)).rel _ _
    rw [← SigmaSublocale.iSup_eq_sSup,SigmaSublocale.iSup_rel]
    intro i
    have le : a ≤ w ⊔ u i := (c i).trans (sup_le_sup_right le_sup_left _)
    have k := (f i).sup_congr ((f i).refl w) (eq i)
    have d := (f i).inf_congr ((f i).refl (a ⊔ w)) k
    rwa [inf_eq_left.mpr (sup_le le le_sup_left),
      sup_eq_left.mpr ((le_σSup v i).trans le_sup_right),inf_eq_right.mpr le_sup_right] at d
  exact n ((show p (a ⊔ w) = p w from l _ _ r).mp (p.monotone le_sup_left pa))

theorem detects_iff_closed : DetectsJoins (SigmaSublocale.kernel p) ↔ p.DetectsClosed :=
  ⟨fun h u => h (closedSub ∘ u),fun k => p.detects_of_refines (p.refines_of_closed k)⟩

theorem boolean_iff_refines : (FiniteLaw.pointLaw p).BooleanContinuity ↔ p.RefinesSequences := by
  rw [FiniteLaw.point_iff_detects]
  exact ⟨fun h => p.refines_of_closed (p.detects_iff_closed.mp h),p.detects_of_refines⟩

end Point
