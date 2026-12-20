/-
Copyright (c) 2026 LocaleLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LocaleLean contributors
-/
import LocaleLean.Integration.PositiveCuts
import LocaleLean.SigmaSublocale.Lindelof

/-! # Countable presentations by implications

Every countable meet of complemented regions has a presentation by
a sequence of implications between opens. A candidate difference of
opens satisfies a constraint exactly when a lattice inequality holds.
-/

open Order
namespace SigmaSublocale
variable {X : Type*} [SigmaFrame X]

/-- The largest region on which u implies v. -/
def conditionRegion (u v : X) := closedSub u ⊔ openSub v

theorem condition_compl (u v : X) :
    IsCompl (conditionRegion u v) (openSub u ⊓ closedSub v) :=
  (closedSub_isCompl_openSub u).sup_inf (openSub_isCompl_closedSub v)

theorem slice_condition (a b u v : X) :
    openSub a ⊓ closedSub b ≤ conditionRegion u v ↔ a ⊓ u ≤ b ⊔ v := by
  rw [conditionRegion,sup_comm (closedSub u),
    (openSub_isCompl_closedSub u).le_sup_right_iff_inf_left_le,
    inf_right_comm,← openSub_inf,
    ← (closedSub_isCompl_openSub b).le_sup_right_iff_inf_left_le,
    sup_comm,← openSub_sup,openSub_le_openSub_iff]

theorem condition_meet_of_complemented {A : SigmaSublocale X} (h : IsComplemented A) :
    ∃ u v : ℕ → X, A = ⨅ i, conditionRegion (u i) (v i) := by
  obtain ⟨B,k⟩ := h
  let S := {Z | ∃ a b, A.rel a b ∧ Z = principalCongr a b}
  have le : InfSet.sInf S ≤ A := (eq_sInf_principalCongr A).ge
  have lind := Frame.IsLindelofElem.of_isCompl_of_isLindelof k.dual
    isLindelof_sigmaSublocale_dual
  obtain ⟨T,sub,ct,g⟩ := lind (show Set (SigmaSublocale X)ᵒᵈ from S) le
  let U : Set (SigmaSublocale X) := T
  have m : InfSet.sInf U = A := le_antisymm g
    ((eq_sInf_principalCongr A).le.trans (sInf_le_sInf (show U ⊆ S from sub)))
  rcases U.eq_empty_or_nonempty with e|e
  · refine ⟨fun _ => ⊥,fun _ => ⊥,?_⟩
    rw [← m,e]
    simp [conditionRegion]
  obtain ⟨f,eq⟩ := (show U.Countable from ct).exists_eq_range e
  have all (i) : f i ∈ S := sub (show f i ∈ U from eq.symm ▸ Set.mem_range_self i)
  choose a b _ p using all
  refine ⟨fun i => a i ⊔ b i,fun i => a i ⊓ b i,?_⟩
  rw [← m,eq,sInf_range]
  apply iInf_congr
  intro i
  rw [p i,principalCongr_eq_of_inf_sup,principalCongr_eq_closedSub_sup_openSub inf_le_sup]
  rfl

theorem countable_conditions {c : ℕ → SigmaSublocale X} (k : ∀ i, IsComplemented (c i)) :
    ∃ u v : ℕ → X, (⨅ i, c i) = ⨅ i, conditionRegion (u i) (v i) := by
  choose a b e using fun i => condition_meet_of_complemented (k i)
  let s : ℕ × ℕ → X := fun ij => a ij.1 ij.2
  let t : ℕ × ℕ → X := fun ij => b ij.1 ij.2
  refine ⟨s ∘ Nat.pairEquiv.symm,t ∘ Nat.pairEquiv.symm,?_⟩
  have r := Nat.pairEquiv.symm.iInf_comp (g := fun i => conditionRegion (s i) (t i))
  rw [iInf_prod] at r
  exact (iInf_congr e).trans r.symm

end SigmaSublocale
