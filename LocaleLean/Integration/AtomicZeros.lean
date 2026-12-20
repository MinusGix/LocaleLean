/-
Copyright (c) 2026 LocaleLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LocaleLean contributors
-/
import LocaleLean.Integration.AtomicContinuity

/-! # Possible zero sets in an atomic presentation

A set of atoms occurs as the zero points of a region law precisely if
it is closed under acquiring atoms in countable joins. One can always
realize this with a σ-finite law counting the other points.
-/

open scoped ENNReal
open SigmaCompleteLattice
noncomputable section
namespace SigmaValuation
namespace AtomicPresentation
variable {ι L : Type*} [Order.Coframe L] (p : AtomicPresentation ι L)
variable {s t : Set ι} {A B : L}

theorem hull_union (s t : Set ι) : p.hull (s ∪ t) = p.hull s ⊔ p.hull t := by
  apply le_antisymm
  · exact p.hull_le.mpr (Set.union_subset
      (p.subset.trans (p.points_mono le_sup_left)) (p.subset.trans (p.points_mono le_sup_right)))
  exact sup_le (p.hull_le.mpr (Set.subset_union_left.trans p.subset))
    (p.hull_le.mpr (Set.subset_union_right.trans p.subset))

theorem points_hull_finite (h : s.Finite) : p.points (p.hull s) = s := by
  have e : h.toFinset.sup p.pt = p.hull s := by
    refine le_antisymm (Finset.sup_le fun _ k => p.subset (h.mem_toFinset.mp k)) ?_
    exact p.hull_le.mpr fun _ k => Finset.le_sup (h.mem_toFinset.mpr k)
  rw [← e,p.points_finite,h.coe_toFinset]

/-- Relative to the closure on atoms induced by joins in the coframe. -/
def CountablyClosed (Z : Set ι) := ∀ s : Set ι, s.Countable → s ⊆ Z →
  p.points (p.hull s) ⊆ Z

theorem zeros_closed (ρ : SigmaValuation L) : p.CountablyClosed {i | ρ (p.pt i) = 0} := by
  intro s c l
  have e : ρ (p.hull s) = 0 := by
    rw [p.countable_sum ρ c,cost,tsum_eq_zero_iff]
    intro i
    by_cases m : i ∈ s
    · rw [Set.indicator_of_mem m]; exact l m
    rw [Set.indicator_of_notMem m]
  exact fun _ m => (p.zero_iff ρ _).mp e _ m

open Classical in
def countOutside (Z : Set ι) (i : ι) : ℝ≥0∞ := if i ∈ Z then 0 else 1

variable {p} {Z : Set ι}

theorem CountablyClosed.admissible (h : p.CountablyClosed Z) :
    p.Admissible (countOutside Z) := by
  classical
  intro s c fin i l miss
  have k : (s \ Z).Finite := by
    refine (ENNReal.finite_const_le_of_tsum_ne_top fin one_ne_zero).subset ?_
    intro j m
    change 1 ≤ s.indicator (countOutside Z) j
    rw [Set.indicator_of_mem m.1]
    simp [countOutside,m.2]
  have e : s = (s ∩ Z) ∪ (s \ Z) := (Set.inter_union_sdiff s Z).symm
  rw [e,p.hull_union,p.points_sup,p.points_hull_finite k] at l
  have m := h _ (c.mono Set.inter_subset_left) Set.inter_subset_right
    (l.resolve_right fun n => miss n.1)
  simp [countOutside,m]

theorem CountablyClosed.realize (h : p.CountablyClosed Z) :
    h.admissible.law.IsSigmaFiniteValuation ∧
    ∀ A, h.admissible.law A = 0 ↔ p.points A ⊆ Z := by
  classical
  constructor
  · obtain ⟨s,c,e⟩ := p.generates ⊤
    refine (p.sigmaFinite_iff _).mpr ⟨s,c,e,fun i _ => ?_⟩
    rw [h.admissible.at_pt,countOutside]
    split <;> simp
  intro A
  rw [p.zero_iff]
  simp only [h.admissible.at_pt,countOutside,ite_eq_left_iff,one_ne_zero,imp_false,not_not]
  exact ⟨fun l i => l i,fun l _ m => l m⟩

theorem possible_iff : (∃ ρ : SigmaValuation L, ∀ i, ρ (p.pt i) = 0 ↔ i ∈ Z) ↔
    p.CountablyClosed Z := by
  constructor
  · rintro ⟨ρ,h⟩
    have e : {i | ρ (p.pt i) = 0} = Z := Set.ext h
    rw [← e]; exact p.zeros_closed _
  intro h
  exact ⟨h.admissible.law,fun i => by rw [h.realize.2,p.points_pt,Set.singleton_subset_iff]⟩

theorem replace (p : AtomicPresentation ι L) (ρ : SigmaValuation L) :
    ∃ ν : SigmaValuation L, ν.IsSigmaFiniteValuation ∧ (∀ i, ν (p.pt i) ≤ 1) ∧
      ∀ A, ν A = 0 ↔ ρ A = 0 := by
  have h := p.zeros_closed ρ
  refine ⟨h.admissible.law,h.realize.1,fun i => ?_,fun A => ?_⟩
  · rw [h.admissible.at_pt,countOutside]
    split <;> simp
  rw [h.realize.2,p.zero_iff]
  exact ⟨fun l i m => l m,fun l i => l i⟩

end AtomicPresentation
end SigmaValuation
end
