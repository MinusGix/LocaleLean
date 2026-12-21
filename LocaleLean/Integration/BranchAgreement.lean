/-
Copyright (c) 2026 LocaleLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LocaleLean contributors
-/
import LocaleLean.Integration.RowAgreement
import LocaleLean.Integration.BranchFilters

/-! # Countably based alternatives with identical responses

Two distinct branch filters have the cofinite filter as their join.
Finite masks supporting a test for both filters give one for their
join. Consequently a law can distinguish at most countably many
of these alternatives from the cofinite presentation.
-/

open scoped ENNReal
open Filter SigmaValuation SigmaCompleteLattice
noncomputable section
namespace LimitOpens
variable {X : Type*} [SigmaFrame X] {F G : Filter ℕ}
variable {μ ν : SigmaValuation (LimitOpens ⊥ X)} {x y : X}

theorem Visible.common (u : Visible F μ x) (v : Visible G μ x) : Visible (F ⊔ G) μ x := by
  obtain ⟨S,s,f⟩ := u
  obtain ⟨T,t,g⟩ := v
  have m : S ∪ T ∈ F ⊔ G := mem_sup.mpr
    ⟨mem_of_superset s Set.subset_union_left,mem_of_superset t Set.subset_union_right⟩
  have l : below ⊥ (mask (S ∪ T) x) ≤ below ⊥ (mask S x) ⊔ below ⊥ (mask T x) := by
    refine ⟨bot_le,mask_le.mpr fun n k => ?_⟩
    rcases k with a|a
    · exact (mask_le.mp (le_refl (mask S x)) n a).trans le_sup_left
    exact (mask_le.mp (le_refl (mask T x)) n a).trans le_sup_right
  exact ⟨_,m,ne_top_of_le_ne_top (ENNReal.add_ne_top.mpr ⟨f,g⟩)
    ((μ.mono l).trans (μ.map_sup _ _))⟩

namespace Branch
open Independent Cardinal

def extra (μ : SigmaValuation (LimitOpens ⊥ X)) (x : X) :=
  {a | Visible (branch a) μ x ∧ ¬ Visible cofinite μ x}

theorem at_most_one (μ : SigmaValuation (LimitOpens ⊥ X)) (x : X) :
    (extra μ x).Subsingleton := by
  intro a h b k
  by_contra ne
  have l := h.1.common k.1
  rw [pair ne] at l
  exact h.2 l

theorem exceptions (b : SigmaFrame.HasCountableBasis X)
    (μ : SigmaValuation (LimitOpens ⊥ X)) :
    ∃ U : Codes, U.Countable ∧ ∀ a ∉ U, ∀ ν, Agree cofinite μ ν ↔ Agree (branch a) μ ν := by
  obtain ⟨s,p⟩ := b
  refine ⟨⋃ i, extra μ (s i),Set.countable_iUnion fun i => (at_most_one μ (s i)).countable,
    fun a m ν => ⟨Agree.transfer p ?_,fun h t => h (loosen (free a) t)⟩⟩
  intro i v
  exact Classical.byContradiction fun k => m (Set.mem_iUnion.mpr ⟨i,v,k⟩)

theorem alternatives {ι : Type} (b : SigmaFrame.HasCountableBasis X)
    (p : ι → SigmaValuation (LimitOpens ⊥ X)) (small : #ι < 𝔠) :
    ∃ f : Index ↪ Index, ∀ a i ν, Agree cofinite (p i) ν ↔ Agree (branch (f a)) (p i) ν := by
  choose U c m using fun i => exceptions b (p i)
  obtain ⟨e⟩ := outside (small_union U c small)
  exact ⟨⟨fun a => (e a).val,fun _ _ h => e.injective (Subtype.ext h)⟩,fun a i =>
    m i _ fun k => (e a).property (Set.mem_iUnion.mpr ⟨i,k⟩)⟩

end Branch

end LimitOpens
end
