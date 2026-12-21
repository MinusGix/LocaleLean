/-
Copyright (c) 2026 LocaleLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LocaleLean contributors
-/
import LocaleLean.Integration.MarkedExtensions
import LocaleLean.Integration.LowerDuplication
import LocaleLean.Integration.RepeatedBoundary
import LocaleLean.Integration.BeyondGDelta

/-! # Equal priced intervals above and below two inequivalent null regions

A repeated boundary and its separation have the same abstract
sublocale orders above and below them. Upper prices agree and
all lower prices are zero. One is a binary regular intersection,
the other contains no nonempty countable regular intersection.
-/

open scoped ENNReal
open Order SigmaValuation SigmaSublocale LocaleLean.Integration
noncomputable section
namespace CantorSpace.NullPieces
open NoAlarm
local notation "X" => RandomOpens
local notation "L" => SigmaSublocale RandomOpens
local notation "μ" => randomValuation
local notation "p" => randomValuation.outerSub
namespace Separation
variable {R S T U V : SigmaSublocale RandomOpens}
open IntervalWitness UpperRecovery
local notation "P" => randomValuation.nullAbove
local notation "Q" => randomValuation.exactAbove
local notation "faith" => randomValuation_faithful
local notation "fit" => random_fitted
local notation "gen" => random_clopen_cover
local notation "basis" => random_basis
open Quotients FiniteLaw

theorem exists_boundary : ∃ R : L, ￢￢R = R ∧ R ⊓ ￢R ≠ ⊥ := by
  have d := (Random.null_iff_rare μ fit faith _).mp densest_null
  obtain ⟨W,h⟩ := Band.boundary_hits faithful basis d densest_nonempty
  refine ⟨_,Band.support_regular faithful universal W,fun z => h ?_⟩
  rw [Band.boundary,Band.support_compl faithful universal,z]
  exact disjoint_bot_right

theorem boundary_no_tests (r : ￢￢R = R) : (R ⊓ ￢R).NoGDeltaPart := by
  have a := boundary_no_exact (Band.ofRegion R)
  rwa [Band.boundary,Band.support_compl faithful universal,
    Band.support_region faithful universal,r] at a

/-- The two nonempty null regions have indistinguishable orders of
subregions and superregions, including all numerical prices. -/
structure Twins (B C : L) : Prop where
  left : B ≠ ⊥
  right : C ≠ ⊥
  zero : p B = 0
  zero' : p C = 0
  no_tests : B.NoGDeltaPart
  no_tests' : C.NoGDeltaPart
  binary : RegularMeet Bool B
  small : C ∈ withoutMeets ℕ L
  lower : ∃ e : Set.Iic B ≃o Set.Iic C, ∀ x, p (e x).val = p x.val
  upper : ∃ e : Set.Icc B ⊤ ≃o Set.Icc C ⊤, Priced e

theorem twins : ∃ B C, Twins B C := by
  obtain ⟨_,a,b⟩ := exists_boundary
  obtain ⟨R,r,n,⟨i⟩⟩ := repeat_boundary a b
  obtain ⟨u,e,f,k,m⟩ := sides r n
  have c := openSub_isCompl_closedSub u.elt
  let F := Separate.split e f
  let B := R ⊓ ￢R
  have h : Splits B F :=
    ⟨Separate.coframe e f c,Separate.split_le e f (sup_hnot_self R) c,price_split e f c k m,
      Separate.above_iff e f c,FiniteLaw.separated_boundary gen basis faithful e f c r rfl⟩
  have z := boundary_null R
  have w : p (F B) = 0 := (h.price _).trans z
  have g : F B ∈ withoutMeets Bool L := withoutMeets_countable h.small
  refine ⟨B,F B,n,fun t => n (h.injective (t.trans h.coframe.map_bot.symm)),z,w,
    boundary_no_tests r,no_exact_of_noBoundary basis fit
      (rare_of_withoutMeets g) (noBoundary_of_withoutMeets g),
    regularMeet_pair.mpr ⟨_,_,r,hnot_hnot_hnot _,rfl⟩,h.small,?_,
    h.upper le_rfl,h.upper_price le_rfl⟩
  let j := i.trans (Separate.below e f c (B := B) inf_le_left inf_le_right).symm
  exact ⟨j,fun x => (show p (j x).val = 0 from (μ).nullPieces_lower (j x).property w).trans
    (show p x.val = 0 from (μ).nullPieces_lower x.property z).symm⟩

namespace Twins
variable {B C : SigmaSublocale RandomOpens} (t : Twins B C)
include t

theorem no_transport (e : L ≃o L) : e B ≠ C := by
  intro h
  have k := t.binary.map e
  rw [h] at k
  exact t.right (t.small _ le_rfl k.sequence)

theorem same_null : Nonempty (P B ≃o ↥(P C)) :=
  ⟨(nullIso t.zero t.zero').symm t.upper.choose⟩

theorem same_exact : Nonempty (Q B ≃o ↥(Q C)) :=
  ⟨(exactIso t.zero t.zero').symm t.upper.choose⟩

theorem one_way (e : Set.Icc B ⊤ ≃o Set.Icc C ⊤) :
    e '' marked B ⊂ marked C := by
  have l := (marked_criterion t.zero' t.no_tests' e).mp
    (extension (withoutMeets_countable t.small) e)
  refine ⟨l,fun k => ?_⟩
  have s := (hitTests_regions random_basis).sound
  obtain ⟨g,v,_⟩ := (marked_iff_isomorphism e
    ((Random.null_iff_rare μ fit faith _).mp t.zero') (basis_regions X)
    countableMeets_bot s (basis_regions X) countableMeets_bot s
    ((Random.null_iff_rare μ fit faith _).mp t.zero)).mp (Set.Subset.antisymm l k)
  exact t.no_transport g (upper_mark e g v)

theorem no_back (e : Set.Icc C ⊤ ≃o Set.Icc B ⊤) :
    ¬ ∃ F, Lifts e F := by
  rintro ⟨F,h⟩
  have k := (lift_iff_image e ((Random.null_iff_rare μ fit faith _).mp t.zero)
    (basis_regions X) countableMeets_bot (hitTests_regions random_basis).sound).mp
      ⟨F,h,fun _ q => unique_map e ((Random.null_iff_rare μ fit faith _).mp t.zero)
        (basis_regions X) q h⟩
  exact (t.one_way e.symm).2 fun x l =>
    ⟨e x,k (Set.mem_image_of_mem e l),e.symm_apply_apply x⟩

theorem no_back_exact (i : Q C ≃o ↥(Q B)) : ¬ ∃ F, ExtendsExact i F := by
  rintro ⟨F,h⟩
  have y := (extends_exact t.zero' t.zero i).mp h
  exact t.no_back _ ⟨_,lifts_of_agreement _ y.1 y.2⟩

theorem no_back_null (i : P C ≃o ↥(P B)) : ¬ ∃ F, ExtendsNull i F := by
  rintro ⟨F,h⟩
  have y := (extends_null t.zero' t.zero i).mp h
  exact t.no_back _ ⟨_,lifts_of_agreement _ y.1 y.2⟩

end Twins

end Separation
end CantorSpace.NullPieces
end
