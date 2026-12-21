/-
Copyright (c) 2026 LocaleLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LocaleLean contributors
-/
import LocaleLean.Integration.RareReconstruction
import LocaleLean.Integration.ConditioningFitted

/-! # The orders omitting regular intersections

Take all regions that contain no nonempty intersection of a
specified number of regular factors. For each positive finite or
countably infinite number of factors this is a σ-ideal. Every one
of the orders reconstructs the same lower interval as the nulls.
-/

open Order
namespace Order
variable {L : Type*} [Coframe L] {A B C Y T : L} {ι κ : Type*}

def withoutMeets (ι : Type*) (L : Type*) [Coframe L] : Set L :=
  {T | ∀ A ≤ T, RegularMeet ι A → A = ⊥}

theorem withoutMeets_lower (ι : Type*) (L : Type*) [Coframe L] :
    IsLowerSet (withoutMeets ι L) := fun _ _ l h _ m => h _ (m.trans l)

theorem withoutMeets_bot (ι : Type*) (L : Type*) [Coframe L] :
    ⊥ ∈ withoutMeets ι L := fun _ l _ => bot_unique l

theorem withoutMeets_anti {p : κ → ι} (s : Function.Surjective p) :
    withoutMeets κ L ⊆ withoutMeets ι L := fun _ h _ l r => h _ l (r.expand s)

theorem withoutMeets_countable [Nonempty ι] [Countable ι] :
    withoutMeets ℕ L ⊆ withoutMeets ι L :=
  fun _ h _ l r => h _ l r.sequence

theorem rare_of_withoutMeets [Nonempty ι] (h : A ∈ withoutMeets ι L) : IsRare A :=
  rare_iff_double.mpr (h _ hnot_hnot_le (regular_meet (hnot_hnot_hnot _)))

theorem withoutMeets_one : A ∈ withoutMeets Unit L ↔ IsRare A := by
  refine ⟨rare_of_withoutMeets,?_⟩
  rintro h _ l ⟨R,k,rfl⟩
  have e : (⨅ i, R i) = R () :=
    le_antisymm (iInf_le _ _) (le_iInf fun | () => le_rfl)
  rw [e] at l ⊢
  exact (k ()).symm.trans (rare_iff_double.mp (fun _ a => h _ (a.trans (sup_le_sup l le_rfl))))

theorem withoutMeets_iff [Nonempty ι] (b : ComplementedBasis L) :
    T ∈ withoutMeets ι L ↔ ∀ Y, RegularMeet ι Y → RareAt Y T := by
  constructor
  · intro h Y k
    apply (rareAt_iff_noCut b).mpr
    rintro ⟨C,c,l,n⟩
    exact n (h _ l (k.cut c))
  exact fun h A l r => bot_unique (h A r _ (l.trans le_sup_left))

theorem noBoundary_of_withoutMeets (h : T ∈ withoutMeets Bool L) : NoBoundary T :=
  fun x l => h _ l (boundary_meet x)

end Order

open Order SigmaCompleteLattice SigmaValuation SigmaSublocale LocaleLean.Integration
open scoped ENNReal
noncomputable section
namespace SigmaValuation.UpperRecovery
variable {X : Type*} [SigmaFrame X] (μ : SigmaValuation X) [μ.IsFiniteValuation]
  (g : ClopenGenerated X) (a : ∀ Z : SigmaSublocale X, ¬ IsAtom Z)
  (b : SigmaFrame.HasCountableBasis X)

include g a b in
theorem cover : SupSet.sSup μ.nullPieces = ⊤ :=
  (μ.null_cover_iff_atoms b (Conditioning.fitted_of_clopens g)).mpr
    fun z w => (a z w).elim

end SigmaValuation.UpperRecovery

namespace SigmaValuation.RegularAvoidance
variable {X : Type*} [SigmaFrame X] {μ : SigmaValuation X} [μ.IsFiniteValuation]
  (f : Random.IsFaithful μ) (g : ClopenGenerated X)
  (a : ∀ Y : SigmaSublocale X, ¬ IsAtom Y) (b : SigmaFrame.HasCountableBasis X)
local notation "L" => SigmaSublocale X

variable (ι : Type*) [Nonempty ι] [Countable ι]
include f g b

omit b [Countable ι] in
theorem withoutMeets_null :
    withoutMeets ι L ⊆ μ.nullPieces :=
  fun _ h => (Random.null_iff_rare μ (Conditioning.fitted_of_clopens g) f _).mpr
    (rare_of_withoutMeets h)

theorem withoutMeets_closed (S : Set L) (s : S ⊆ withoutMeets ι L)
    (c : S.Countable) : SupSet.sSup S ∈ withoutMeets ι L := by
  obtain ⟨T,e⟩ := (c.insert ⊥).exists_eq_range (Set.insert_nonempty _ _)
  have m (i) : T i ∈ withoutMeets ι L :=
    Set.insert_subset (withoutMeets_bot ι _) s (e.symm ▸ Set.mem_range_self i)
  apply (withoutMeets_iff (basis_regions X)).mpr
  intro Y r
  have k := join_rare f g b r.sequence T
    (fun i => withoutMeets_null f g ι (m i))
    (fun i => (withoutMeets_iff (basis_regions X)).mp (m i) Y r)
  rwa [← _root_.sSup_range,← e,sSup_insert,bot_sup_eq] at k

theorem withoutMeets_join :
    SupSet.sSup (withoutMeets ι L) = SupSet.sSup μ.nullPieces := by
  refine le_antisymm (_root_.sSup_le_sSup (withoutMeets_null f g ι)) (b.generated _ _ ?_)
  intro K h u
  obtain ⟨S,s,j,v⟩ := h _ u
  have z := μ.nullPieces_lower v (μ.nullPieces_closed S s j)
  apply _root_.le_sSup
  intro Y l r
  obtain ⟨R,k,rfl⟩ := r.sequence
  exact disjoint_of_null f g b z h R k l

def withoutMeets_interval (f : Random.IsFaithful μ) (g : ClopenGenerated X)
    (b : SigmaFrame.HasCountableBasis X) :
    Set.Iic (SupSet.sSup μ.nullPieces) ≃o BoundedJoinIdeal (withoutMeets ι L) :=
  (Set.orderIsoOfEq _ _ (congrArg Set.Iic (withoutMeets_join f g b ι).symm)).trans
    (BoundedJoinIdeal.intervalIso b.generated (withoutMeets_lower ι _)
      (withoutMeets_closed f g b ι))

def fromWithoutMeets (f : Random.IsFaithful μ) (g : ClopenGenerated X)
    (a : ∀ Y : SigmaSublocale X, ¬ IsAtom Y) (b : SigmaFrame.HasCountableBasis X) :
    L ≃o BoundedJoinIdeal (withoutMeets ι L) :=
  BoundedJoinIdeal.orderIso b.generated (withoutMeets_lower ι _)
    (withoutMeets_closed f g b ι) ((withoutMeets_join f g b ι).trans
      (UpperRecovery.cover μ g a b))

end SigmaValuation.RegularAvoidance
end
