/-
Copyright (c) 2026 LocaleLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LocaleLean contributors
-/
import LocaleLean.Integration.SigmaFiniteZeros

/-! # Extending by infinity off a countably closed lower set

On a coframe a σ-valuation can be retained on any lower set closed
under countable joins, with infinite price everywhere else. This
operation preserves cocontinuity on filtered sets with a finite member.
-/

open scoped ENNReal
open SigmaCompleteLattice
noncomputable section
namespace SigmaValuation

open Order
variable {L : Type*} [Order.Coframe L] {P : Set L} (ρ : SigmaValuation L)
variable (low : IsLowerSet P) (cl : CountablyClosed P)

include cl in
theorem closed_sup {x y : L} (hx : x ∈ P) (hy : y ∈ P) : x ⊔ y ∈ P := by
  rw [← sSup_pair]
  exact cl _ (Set.insert_subset hx (Set.singleton_subset_iff.mpr hy))
    ((Set.countable_singleton y).insert x)

open Classical in
def outsideInfinity (_low : IsLowerSet P) (_cl : CountablyClosed P) : SigmaValuation L where
  toFun x := if x ∈ P then ρ x else ∞
  map_bot' := by
    have b : (⊥ : L) ∈ P := by
      rw [← sSup_empty]; exact _cl ∅ (Set.empty_subset _) Set.countable_empty
    simp [b]
  monotone' := by
    intro x y e
    by_cases m : y ∈ P
    · simp only [m,_low e m,ite_true]
      exact ρ.mono e
    simp [m]
  modular' x y := by
    by_cases a : x ∈ P
    · by_cases b : y ∈ P
      · simp only [a,b,closed_sup _cl a b,_low inf_le_left a,ite_true]
        exact ρ.modular _ _
      have k : x ⊔ y ∉ P := fun p => b (_low le_sup_right p)
      simp [k,b]
    have k : x ⊔ y ∉ P := fun p => a (_low le_sup_left p)
    simp [k,a]
  σcontinuous' f m := by
    by_cases h : ∀ i, f i ∈ P
    · have k : σSup f ∈ P :=
        _cl _ (Set.range_subset_iff.mpr h) (Set.countable_range _)
      simp only [k,h,ite_true,ρ.σcontinuous m]
    obtain ⟨i,l⟩ := not_forall.mp h
    have t : σSup f ∉ P := fun b => l (_low (le_σSup _ _) b)
    rw [ite_eq_right t]
    exact top_unique (le_iSup_of_le i (ite_eq_right l).ge) |>.symm

theorem inside {x : L} (l : x ∈ P) : ρ.outsideInfinity low cl x = ρ x := by
  classical
  exact ite_eq_left l

theorem outside {x : L} (l : x ∉ P) : ρ.outsideInfinity low cl x = ∞ := by
  classical
  exact ite_eq_right l

theorem finite_inside {x : L} (f : ρ.outsideInfinity low cl x ≠ ∞) : x ∈ P :=
  Classical.byContradiction fun n => f (ρ.outside low cl n)

theorem outsideInfinity_cocontinuous (h : ρ.IsCocontinuousOnFinite) :
    (ρ.outsideInfinity low cl).IsCocontinuousOnFinite := by
  rintro S d ne ⟨C,c,fin⟩
  let ν := ρ.outsideInfinity low cl
  have m := ρ.finite_inside low cl fin.ne
  rw [ρ.inside low cl m] at fin
  refine le_antisymm (le_iInf₂ fun _ t => ν.mono (sInf_le t)) ?_
  have eq := h S d ne ⟨C,c,fin⟩
  unfold IsCocontinuousOn at eq
  rw [ρ.inside low cl (low (sInf_le c) m),eq]
  apply le_iInf₂
  intro x k
  obtain ⟨y,t,u,v⟩ := d C c x k
  exact iInf₂_le_of_le y t ((ρ.inside low cl (low u m)).le.trans (ρ.mono v))

end SigmaValuation
end
