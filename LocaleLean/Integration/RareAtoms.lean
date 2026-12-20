/-
Copyright (c) 2026 LocaleLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LocaleLean contributors
-/
import LocaleLean.Integration.RareEnvelopes
import LocaleLean.Integration.BandAtoms

/-! # The regular kernel in the presence of atoms

Form the join of the atoms and the countably testable rare parts.
This works unchanged for mixed logics, including when the atomic
part has nontrivial accumulation. The join of the atoms need not
be complemented.
-/

open Order
namespace Order
variable {M : Type*} [CompleteLattice M]

noncomputable def mixedCore (M : Type*) [CompleteLattice M] : M :=
  rareTestJoin M ⊔ sSup {x : M | IsAtom x}

theorem atom_Iic_join (Y : M) : (sSup {x : Set.Iic Y | IsAtom x}).val =
    sSup {P : M | IsAtom P ∧ P ≤ Y} := by
  rw [Set.Iic.coe_sSup]
  congr 1
  refine Set.ext fun P => ⟨?_,fun m => ⟨⟨P,m.2⟩,m.1.Iic m.2,rfl⟩⟩
  rintro ⟨x,h,rfl⟩
  exact ⟨IsAtom.of_isAtom_coe_Iic h,x.property⟩

end Order

open Order SigmaCompleteLattice SigmaValuation SigmaSublocale LocaleLean.Integration
open scoped ENNReal
noncomputable section
namespace SigmaValuation.RegularAvoidance
variable {X : Type*} [SigmaFrame X] {μ : SigmaValuation X} [μ.IsFiniteValuation]
  (f : Random.IsFaithful μ) (g : ClopenGenerated X)
  (a : ∀ Y : SigmaSublocale X, ¬ IsAtom Y) (b : SigmaFrame.HasCountableBasis X)
local notation "L" => SigmaSublocale X
local notation "D" => (fun u : X => clearCongr (SigmaIdeal.principal u))


variable {Y A B : SigmaSublocale X}

include g b in
theorem small_or_atom (μ : SigmaValuation X) [μ.IsFiniteValuation]
    (t : ∀ K ≤ A, HasCountableSubcover K → μ.outerSub K = 0 → K ≤ B)
    (p : ∀ P ≤ A, IsAtom P → P ≤ B) : A ≤ B := by
  apply basis_regions
  rintro U ⟨V,c⟩ l
  apply c.le_left_iff.mpr
  rw [disjoint_iff]
  have cover : A ⊓ V ≤ SupSet.sSup μ.nullPieces := by
    apply (μ.le_join_null_iff b (Conditioning.fitted_of_clopens g) _).mpr
    intro P u a
    exact (a.ne_bot (bot_unique (c.disjoint ((p _ (u.trans inf_le_left) a).trans l)
      (u.trans inf_le_right)))).elim
  apply bot_unique
  apply b.generated
  intro K h u
  obtain ⟨S,s,j,v⟩ := h _ (u.trans cover)
  have z := μ.nullPieces_lower v (μ.nullPieces_closed S s j)
  exact c.disjoint ((t K (u.trans inf_le_left) h z).trans l) (u.trans inf_le_right)

include f g in
theorem atom_complemented (p : IsAtom A) : IsComplemented A := by
  have i := Conditioning.fitted_of_clopens g
  have n := mt (Random.null_iff_no_probability μ i A f).mp
    (not_not.mpr (FiniteLaw.Band.atom_carries p))
  by_contra h
  apply n ((Random.null_iff_no_complemented μ i f A).mpr ?_)
  intro C l c
  exact (p.le_iff.mp l).resolve_right fun e => h (e ▸ c)

variable (r : RegularMeet ℕ Y)
include f g b r

theorem rare_and_atoms :
    Y = SupSet.sSup (rareParts Y) ⊔ SupSet.sSup {P | IsAtom P ∧ P ≤ Y} :=
  le_antisymm (small_or_atom g b μ
    (fun K l c z => le_sup_of_le_left (_root_.le_sSup
      (show K ∈ rareParts Y from ⟨l,rareAt_of_small_null f g b r z c⟩)))
    (fun _ l t => le_sup_of_le_right (_root_.le_sSup ⟨t,l⟩)))
    (sup_le (_root_.sSup_le fun _ h => h.1) (_root_.sSup_le fun _ m => m.2))

theorem mixed_core : (mixedCore (Set.Iic Y)).val = ￢￢Y := by
  change (rareTestJoin (Set.Iic Y)).val ⊔
    (SupSet.sSup {x : Set.Iic Y | IsAtom x}).val = _
  rw [core_eq,atom_Iic_join]
  refine le_antisymm (sup_le (_root_.sSup_le fun _ h => rare_test_le f g b r h)
    (_root_.sSup_le fun _ h => (double_le_iff (atom_complemented f g h.1)).mpr h.2)) ?_
  rw [(basis_regions X).double]
  apply _root_.sSup_le
  rintro C ⟨c,l⟩
  have i := Conditioning.fitted_of_clopens g
  apply small_or_atom g b μ
  · intro K w _ z
    obtain ⟨q,p,d⟩ := null_gdelta_envelope μ ⟨K,z⟩
    have e : q.val ⊓ C ≤ ￢￢Y := inf_le_right.trans ((double_le_iff c).mpr l)
    have t := (Random.null_iff_rare μ i f (q.val ⊓ C)).mp
      (μ.nullPieces_lower inf_le_left q.property)
    have v := (relative_iff_gdelta i).mpr
      (show ∃ G, IsGDelta G ∧ q.val ⊓ C = Y ⊓ G from
        ⟨_,d.cut i c,(inf_eq_right.mpr (e.trans hnot_hnot_le)).symm⟩)
    exact le_sup_of_le_left ((le_inf (show K ≤ q.val from p) w).trans (_root_.le_sSup
      (show q.val ⊓ C ∈ rareTests Y from ⟨rareAt_of_le_double e t,v⟩)))
  exact fun P w t => le_sup_of_le_right (_root_.le_sSup ⟨t,w.trans l⟩)

theorem mixed_nulls (T : Set.Iic Y) :
    μ.outerSub T.val = 0 ↔ IsRare (T ⊓ mixedCore (Set.Iic Y)) := by
  rw [rareAt_iic,Random.null_iff_rare μ (Conditioning.fitted_of_clopens g) f]
  change IsRare T.val ↔ RareAt Y (T.val ⊓ (mixedCore (Set.Iic Y)).val)
  rw [mixed_core f g b r,rareAt_on_double (basis_regions X) T.property]

end SigmaValuation.RegularAvoidance
end
