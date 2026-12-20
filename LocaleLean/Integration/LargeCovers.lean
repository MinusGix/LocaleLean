/-
Copyright (c) 2026 LocaleLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LocaleLean contributors
-/
import LocaleLean.Integration.ClosedFamilies

/-! # Irredundant covers inside rare countable intersections

A cover by relative cuts as above has no proper subcover, and so tests
the countable subcover property at every nonempty complemented cut.
-/

open Order LocaleLean.Integration
namespace Order
variable {L : Type*} [Coframe L] {A Y C : L} {ι : Type*}

theorem HasCountableSubcover.cut (h : HasCountableSubcover A) (c : IsComplemented C) :
    HasCountableSubcover (A ⊓ C) := by
  obtain ⟨D,k⟩ := c
  intro S t
  have l : A ≤ SupSet.sSup (insert D S) := by
    rw [sSup_insert,sup_comm]
    exact k.le_sup_right_iff_inf_left_le.mpr t
  obtain ⟨T,m,n,d⟩ := h _ l
  refine ⟨T ∩ S,Set.inter_subset_right,n.mono Set.inter_subset_left,
    k.le_sup_right_iff_inf_left_le.mp (d.trans (sSup_le fun v p => ?_))⟩
  rcases m p with rfl|z
  · exact le_sup_right
  exact le_sup_of_le_left (le_sSup ⟨p,z⟩)

namespace CutFamily
variable (f : CutFamily Y ι)

theorem piece_injective : Function.Injective f.piece := by
  intro i j h
  by_contra n
  have t : Disjoint (f.piece i) (f.piece j) := f.pair n
  rw [h] at t
  exact f.nonzero _ (disjoint_self.mp t)

theorem irredundant {S : Set L} (m : S ⊆ Set.range f.piece) (l : Y ≤ sSup S) :
    S = Set.range f.piece := by
  refine Set.Subset.antisymm m ?_
  rintro _ ⟨i,rfl⟩
  by_contra h
  apply f.nonzero i
  have k : Y ≤ (f.test i).compl := by
    apply l.trans
    apply sSup_le
    intro x a
    obtain ⟨j,rfl⟩ := m a
    exact f.pieces i j (fun e => h (e ▸ a))
  exact ((f.test i).isCompl'.symm.disjoint.mono_left k).eq_bot

theorem countable_cover (r : RareAt Y f.rest) (h : HasCountableSubcover Y) :
    Countable ι := by
  have l : Y ≤ sSup (Set.range f.piece) := by
    rw [sSup_range,f.cover_iff.mp r]
  obtain ⟨T,t,c,u⟩ := h _ l
  rw [f.irredundant t u] at c
  have := c.to_subtype
  let a : ι → Set.range f.piece := fun i => ⟨_,Set.mem_range_self i⟩
  have d : Function.Injective a := fun _ _ e =>
    f.piece_injective (congrArg Subtype.val e)
  exact d.countable

end CutFamily
end Order

open Order SigmaCompleteLattice SigmaValuation SigmaSublocale LocaleLean.Integration
noncomputable section
namespace SigmaValuation.RegularAvoidance
variable {X : Type*} [SigmaFrame X]
  (g : ClopenGenerated X) (b : SigmaFrame.HasCountableBasis X)
  {Y K : SigmaSublocale X} {A : SigmaSublocale X}
local notation "L" => SigmaSublocale X

theorem uncountable_codes : ¬ Countable (Set ℕ) := by
  rw [← Cardinal.mk_le_aleph0_iff,Cardinal.mk_set_nat]
  exact Cardinal.aleph0_lt_continuum.not_ge

include g b

theorem not_small (h : RegularMeet ℕ Y) (r : IsRare Y) (n : Y ≠ ⊥) :
    ¬ HasCountableSubcover Y := by
  obtain ⟨f,k,_⟩ := closed_cover g b h r n (bot_le (a := Y)) (rareParts_bot Y).2
  exact fun c => uncountable_codes (f.countable_cover k c)

theorem local_small (h : RegularMeet ℕ Y) (r : IsRare Y)
    (c : HasCountableSubcover K) (l : K ≤ Y) : RareAt Y K := by
  apply (rareAt_iff_noCut (basis_regions X)).mpr
  rintro ⟨C,k,m,n⟩
  have e : Y ⊓ C = K ⊓ C :=
    le_antisymm (le_inf m inf_le_right) (inf_le_inf_right _ l)
  exact not_small g b (h.cut k) (RareAt.down r inf_le_left) n (e.symm ▸ c.cut k)


end SigmaValuation.RegularAvoidance
end
