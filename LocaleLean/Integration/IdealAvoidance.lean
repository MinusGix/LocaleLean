/-
Copyright (c) 2026 LocaleLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LocaleLean contributors
-/
import LocaleLean.Integration.RestoreAtom
import LocaleLean.Integration.NullEnvelope
import LocaleLean.Integration.ProbabilityLogic

/-! # Regions inside one member of a σ-ideal of opens

The regions avoiding the generalized closed sublocale are exactly
these regions. Countable reduction at bottom turns a cover by a
possibly large σ-ideal into one open set.
-/

noncomputable section
open Order BoundedJoinIdeal

namespace Order.BoundedJoinIdeal
variable {L : Type*} [Coframe L] {R S : L}

theorem avoids_anti (b : ComplementedBasis L) :
    avoids R ⊆ avoids S ↔ S ≤ R := by
  refine ⟨fun h => avoids_residual b R S (fun v k c m => ?_),
    fun l _ d => Disjoint.mono_right l d⟩
  exact c.le_left_iff.mpr (Disjoint.symm (h m))

theorem avoids_injective (b : ComplementedBasis L) :
    Function.Injective (avoids (L := L)) :=
  fun _ _ h => le_antisymm ((avoids_anti b).mp h.ge) ((avoids_anti b).mp h.le)

end Order.BoundedJoinIdeal

open SigmaSublocale (openSub closedSub)
open SigmaCompleteLattice

namespace SigmaIdeal
variable {X : Type*} [SigmaFrame X] (J : SigmaIdeal X) {A : SigmaSublocale X}

theorem countable_bound (S : Set X) (c : S.Countable) (s : ∀ u ∈ S, u ∈ J) :
    ∃ u ∈ J, u ∈ upperBounds S := by
  rcases S.eq_empty_or_nonempty with rfl|ne
  · exact ⟨⊥,J.bot_mem,by simp⟩
  obtain ⟨f,rfl⟩ := c.exists_eq_range ne
  exact ⟨σSup f,J.σSup_mem f (fun i => s _ (Set.mem_range_self i)),
    by rintro _ ⟨i,rfl⟩; exact le_σSup f i⟩

theorem avoids_generalized :
    Disjoint A (generalizedClosed J) ↔ ∃ u ∈ J, A ≤ openSub u := by
  refine ⟨fun d => ?_,?_⟩
  · let S := closedSub '' (J : Set X)
    have e : IsGLB (insert A S) ⊥ := by
      refine ⟨fun _ _ => bot_le,fun B h => d (h (Set.mem_insert _ _))
        (le_generalizedClosed fun u k => h ?_)⟩
      exact Set.mem_insert_of_mem _ (Set.mem_image_of_mem _ k)
    obtain ⟨T,s,c,b⟩ := SigmaSublocale.countableMeets_bot _ e
    let M := T ∩ S
    have m (x : M) : ∃ u ∈ J, closedSub u = x.val := x.property.2
    choose f t a using m
    have : Countable M := (c.mono Set.inter_subset_left).to_subtype
    obtain ⟨u,k,l⟩ := J.countable_bound (Set.range f) (Set.countable_range _)
      (by rintro _ ⟨x,rfl⟩; exact t x)
    refine ⟨u,k,(openSub_isCompl_closedSub u).le_left_iff.mpr ?_⟩
    refine disjoint_iff.mpr (bot_unique (b.2 ?_))
    intro B h
    rcases Set.mem_insert_iff.mp (s h) with rfl|n
    · exact inf_le_left
    let i : M := ⟨B,h,n⟩
    exact inf_le_right.trans ((SigmaSublocale.closedSub_anti
      (l (Set.mem_range_self i))).trans_eq (a i))
  rintro ⟨u,k,l⟩
  exact (openSub_isCompl_closedSub u).disjoint.mono l
    (generalizedClosed_le_closedSub k)

theorem complemented_iff_principal :
    IsComplemented (generalizedClosed J) ↔ ∃ u : X, principal u = J := by
  refine ⟨fun h => ?_,?_⟩
  · obtain ⟨p,k⟩ := (complemented_iff_greatest (basis_regions X) _).mp h
    obtain ⟨u,m,l⟩ := J.avoids_generalized.mp p.property
    refine ⟨u,le_antisymm (principal_le_iff.mpr m) (fun {v} t => mem_principal.mpr ?_)⟩
    exact SigmaSublocale.openSub_le_openSub_iff.mp ((show openSub v ≤ p.val from
      k ⟨_,J.avoids_generalized.mpr ⟨v,t,le_rfl⟩⟩).trans l)
  rintro ⟨u,rfl⟩
  rw [generalizedClosed_principal]
  exact ⟨_,closedSub_isCompl_openSub u⟩

end SigmaIdeal

namespace SigmaValuation
variable {X : Type*} [SigmaFrame X] (μ : SigmaValuation X)

theorem inNullOpen_eq :
    μ.inNullOpen = avoids (generalizedClosed μ.zeroIdeal) :=
  Set.ext fun _ => μ.zeroIdeal.avoids_generalized.symm

def recoverOverClosed :
    Set.Ici (generalizedClosed μ.zeroIdeal) ≃o BoundedJoinIdeal μ.inNullOpen :=
  (upper (basis_regions X) _).trans (congr (Set.orderIsoOfEq _ _ μ.inNullOpen_eq.symm))

end SigmaValuation
end
