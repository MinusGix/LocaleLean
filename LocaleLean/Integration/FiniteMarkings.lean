/-
Copyright (c) 2026 LocaleLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LocaleLean contributors
-/
import LocaleLean.Integration.GeneratedDecisions
import LocaleLean.Integration.CoinUpperRecognition

/-! # Finite extensions of a marking

Adjoin any finite list of decisions to a marking on a fixed upper
interval of the coin. The Boolean algebra they generate with the old
marks is again a marking, with identical prices. Whether the base
contains a nonzero exact piece is unchanged.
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
open Quotients Order.Separate
variable {M : Type*} [Coframe M] (w : randomValuation.outerSub T = 0)
  (e : Set.Icc T ⊤ ≃o M)

include w in
theorem adjoin_one (c : Clopen M) :
    ∃ A, p A = 0 ∧ (T.NoGDeltaPart ↔ A.NoGDeltaPart) ∧ ∃ y : Set.Icc A ⊤ ≃o M,
      (∀ z, p (y.symm z).val = p (e.symm z).val) ∧
      Generates (insert c (decisions e)) (decisions y) := by
  by_cases m : c ∈ decisions e
  · exact ⟨_,w,Iff.rfl,e,fun _ => rfl,generates_of_mem e m⟩
  obtain ⟨R,r,l,v⟩ := regular_lift e ((Random.null_iff_rare μ fit faith _).mp w) c
  have n : R ⊓ ￢R ≠ ⊥ := fun h =>
    m ⟨⟨_,_,IsCompl.of_eq h (sup_hnot_self R)⟩,Clopen.ext v⟩
  obtain ⟨u,i,j,a,d⟩ := sides r n
  have k := openSub_isCompl_closedSub u.elt
  let F := Separate.split i j
  have s : Splits (R ⊓ ￢R) F :=
    ⟨Separate.coframe i j k,split_le i j (sup_hnot_self R) k,price_split i j k a d,
      above_iff i j k,FiniteLaw.separated_boundary gen basis faithful i j k r rfl⟩
  let y := (s.upper l).symm.trans e
  refine ⟨_,(s.price T).trans w,
    ⟨FiniteLaw.split_no_exact gen basis faithful i j r (hnot_hnot_hnot _) k,fun t =>
      (injective_iff t (s.lifts l)).mp s.injective⟩,y,fun z => s.upper_price l (e.symm z),?_⟩
  apply generates_split e i j k (basis_regions X) countableMeets_bot l y _ v
  intro x
  change e ((s.upper l).symm _) = e _
  rw [(s.lifts l).2,(s.upper l).symm_apply_apply]

include w in
theorem adjoin_finite {H : Set (Clopen M)} (fin : H.Finite) :
    ∃ A, p A = 0 ∧ (T.NoGDeltaPart ↔ A.NoGDeltaPart) ∧ ∃ y : Set.Icc A ⊤ ≃o M,
      (∀ z, p (y.symm z).val = p (e.symm z).val) ∧
      Generates (H ∪ decisions e) (decisions y) := by
  induction H,fin using Set.Finite.induction_on with
  | empty =>
    rw [Set.empty_union]
    exact ⟨_,w,Iff.rfl,e,fun _ => rfl,Set.Subset.rfl,cases_closed e,fun _ _ d => d⟩
  | @insert c H _ _ ih =>
    obtain ⟨A,k,d,y,j,m⟩ := ih
    obtain ⟨B,u,l,z,h,a⟩ := adjoin_one k y c
    rw [Set.insert_union]
    refine ⟨_,u,d.trans l,z,fun x => (h x).trans (j x),?_,a.2.1,?_⟩
    · exact (Set.insert_subset (Set.mem_insert _ _)
        (m.1.trans (Set.subset_insert _ _))).trans a.1
    intro D q t
    exact a.2.2 D q (Set.insert_subset (t (Set.mem_insert _ _))
      (m.2.2 D q ((Set.subset_insert _ _).trans t)))

end Separation
end CantorSpace.NullPieces
end
