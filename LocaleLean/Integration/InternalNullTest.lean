/-
Copyright (c) 2026 LocaleLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LocaleLean contributors
-/
import LocaleLean.Integration.RareTests

/-! # A test for ambient zero using only the lower interval

Form the join of the rare elements with a countable witness
property in the entire interval. Meet the element under test
with that join, then test rarity. This needs no quantification
over laws and is invariant under all interval isomorphisms.
-/

open Order
noncomputable section
namespace Order
variable {M N : Type*} [CompleteLattice M] [CompleteLattice N]

def rareTestJoin (M : Type*) [CompleteLattice M] : M :=
  sSup {x : M | IsRare x ∧ HasCountableMeetWitness x}

def rareTestZero (x : M) := IsRare (x ⊓ rareTestJoin M)

theorem rareTestJoin_map (e : M ≃o N) : e (rareTestJoin M) = rareTestJoin N := by
  refine le_antisymm ?_ (e.symm_apply_le.mp ?_)
  · apply e.le_symm_apply.mp
    exact sSup_le fun a h => e.le_symm_apply.mpr (le_sSup
      (show e a ∈ {x | IsRare x ∧ HasCountableMeetWitness x} from
        ⟨(IsRare.map_iff _ _).mpr h.1,h.2.map e⟩))
  apply e.symm.le_symm_apply.mp
  exact sSup_le fun a h => e.symm.le_symm_apply.mpr (le_sSup
    (show e.symm a ∈ {x | IsRare x ∧ HasCountableMeetWitness x} from
      ⟨(IsRare.map_iff _ _).mpr h.1,h.2.map e.symm⟩))

theorem rareTestZero_map (e : M ≃o N) (x : M) : rareTestZero (e x) ↔ rareTestZero x := by
  rw [rareTestZero,← rareTestJoin_map e,← e.map_inf,IsRare.map_iff]
  rfl

end Order
end

open Order SigmaCompleteLattice SigmaValuation SigmaSublocale LocaleLean.Integration
open scoped ENNReal
noncomputable section
namespace SigmaValuation.RegularAvoidance
variable {X : Type*} [SigmaFrame X] {μ : SigmaValuation X} [μ.IsFiniteValuation]
  (f : Random.IsFaithful μ) (g : ClopenGenerated X)
  (a : ∀ Y : SigmaSublocale X, ¬ IsAtom Y) (b : SigmaFrame.HasCountableBasis X)
local notation "L" => SigmaSublocale X
local notation "D" => (fun u : X => clearCongr (SigmaIdeal.principal u))


variable {Y : SigmaSublocale X}

theorem tests_iic (A : Set.Iic Y) : RelativeTests A.val Y ↔ HasCountableMeetWitness A := by
  have u : IntervalFamily (Set.Iic Y) ⊥ Y :=
    ⟨fun _ h => ⟨bot_le,h⟩,fun _ l m => le_trans l m⟩
  apply (u.basis (basis_regions X) isLindelof_sigmaSublocale_dual ?_).mem_iff
  exact fun _ => ⟨⊤,le_top,fun _ => ⊤,fun _ => ⟨_,isCompl_top_bot⟩,
    by rw [iInf_const,inf_top_eq]; rfl⟩

theorem core_eq (Y : L) :
    (rareTestJoin (Set.Iic Y)).val = SupSet.sSup (rareTests Y) := by
  rw [rareTestJoin,Set.Iic.coe_sSup]
  congr 1
  apply Set.ext
  intro A
  constructor
  · rintro ⟨x,⟨h,w⟩,rfl⟩
    exact ⟨(rareAt_iic x).mp h,(tests_iic x).mpr w⟩
  intro m
  let x : Set.Iic Y := ⟨A,m.2.le⟩
  exact ⟨x,⟨(rareAt_iic x).mpr m.1,(tests_iic x).mp m.2⟩,rfl⟩

variable (r : RegularMeet ℕ Y)
include f g a b r

theorem recover_double : (rareTestJoin (Set.Iic Y)).val = ￢￢Y :=
  (core_eq Y).trans (rareTest_join f g a b r)

theorem recover_nulls (A : Set.Iic Y) :
    μ.outerSub A.val = 0 ↔ rareTestZero A := by
  rw [rareTestZero,rareAt_iic]
  change _ ↔ RareAt Y (A.val ⊓ (rareTestJoin (Set.Iic Y)).val)
  rw [core_eq]
  exact null_below_iff f g a b r A.property

theorem recover_null : μ.outerSub Y = 0 ↔ rareTestJoin (Set.Iic Y) = ⊥ := by
  rw [Random.null_iff_rare μ (Conditioning.fitted_of_clopens g) f,rare_iff_double,
    ← recover_double f g a b r]
  exact ⟨fun h => Subtype.ext h,fun h => congrArg Subtype.val h⟩

end SigmaValuation.RegularAvoidance
end
