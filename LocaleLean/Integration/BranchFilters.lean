/-
Copyright (c) 2026 LocaleLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LocaleLean contributors
-/
import LocaleLean.Integration.IndependentRows
import LocaleLean.SigmaSublocale.RowFilters

/-! # Continuum many one-generator extensions of the cofinite filter

For each branch delete all its initial segments. These deletions
give different proper, countably generated filters. Any two have
only the cofinite filter as common members.
-/

namespace LimitOpens.Branch
open Filter Independent
noncomputable section

open Classical in
def node (a : Index) (n : ℕ) :=
  Nat.pair n ((Denumerable.eqv (Finset ℕ)) ((Finset.range n).filter (· ∈ a)))

def path (a : Index) := Set.range (node a)

theorem infinite (a : Index) : (path a).Infinite :=
  Set.infinite_range_of_injective (fun _ _ e => (Nat.pair_eq_pair.mp e).1)

theorem overlap {a b : Index} (ne : a ≠ b) : (path a ∩ path b).Finite := by
  classical
  obtain ⟨k,h⟩ := not_forall.mp (mt Set.ext ne)
  apply (((Finset.range (k+1)).finite_toSet).image (node a)).subset
  rintro _ ⟨⟨n,rfl⟩,⟨m,e⟩⟩
  obtain ⟨rfl,g⟩ := Nat.pair_eq_pair.mp e
  refine ⟨_,Finset.mem_range.mpr (Nat.lt_succ_of_le (show m ≤ k from ?_)),rfl⟩
  by_contra! l
  apply h
  have t := (Denumerable.eqv (Finset ℕ)).injective g
  have d := (Finset.ext_iff.mp t k).symm
  simpa only [Finset.mem_filter,Finset.mem_range,l,true_and] using d

def branch (a : Index) := cofinite ⊓ 𝓟 (path a)ᶜ

theorem free (a : Index) : branch a ≤ cofinite := inf_le_left

theorem strict (a : Index) : branch a < cofinite := by
  refine lt_of_le_not_ge (free a) fun l => infinite a ?_
  have m := le_principal_iff.mp (l.trans (inf_le_right (a := (cofinite : Filter ℕ))))
  simpa only [compl_compl] using mem_cofinite.mp m

theorem pair {a b : Index} (ne : a ≠ b) : branch a ⊔ branch b = cofinite := by
  rw [branch,branch,← inf_sup_left,sup_principal,← Set.compl_inter]
  exact inf_eq_left.mpr (le_principal_iff.mpr (overlap ne).compl_mem_cofinite)

theorem injective : Function.Injective branch := by
  intro a b eq
  by_contra ne
  have e := pair ne
  rw [eq,sup_idem] at e
  exact (strict b).ne e

theorem counted : (cofinite : Filter ℕ).IsCountablyGenerated := by
  rw [Nat.cofinite_eq_atTop]
  exact Filter.atTop_basis.isCountablyGenerated

theorem basis (a : Index) : (branch a).IsCountablyGenerated := by
  have := counted
  rw [branch]
  infer_instance

end
end LimitOpens.Branch
