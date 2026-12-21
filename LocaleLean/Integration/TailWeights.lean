/-
Copyright (c) 2026 LocaleLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LocaleLean contributors
-/
import LocaleLean.Integration.TailSpace
import LocaleLean.Integration.AtomicZeros

/-! # All region laws on the tail chain

The price of the limit point can be positive, even infinite, precisely
when the prices of the ordinary points are eventually bounded away
from zero. No finiteness assumption enters this classification.
-/

open scoped ENNReal
open SigmaValuation SigmaCompleteLattice
namespace TailOpens
noncomputable section
open SigmaSublocale (kernel openSub closedSub)

local instance : Countable (OnePoint ℕ) := inferInstanceAs (Countable (Option ℕ))

def atoms : AtomicPresentation (OnePoint ℕ) Region where
  pt := point
  atom := OnePoint.rec star_atom dot_atom
  inj := by
    intro i j
    induction i using OnePoint.rec <;> induction j using OnePoint.rec
    · exact fun _ => rfl
    · exact fun e => (star_miss _ e.le).elim
    · exact fun e => (dot_miss _ e.le).elim
    exact fun e => congrArg _ (dot_le_dot.mp e.le)
  generates A := by
    let s := {i | point i ≤ A}
    refine ⟨s,s.to_countable,le_antisymm (iSup_le fun i => iSup_le fun m => ?_)
      (point_le.mpr fun i l => le_iSup₂_of_le i (show i ∈ s from l) le_rfl)⟩
    exact m

abbrev endPt : OnePoint ℕ := OnePoint.infty

theorem ordinary_cover : atoms.hull (Set.range (fun i : ℕ => (i : OnePoint ℕ))) = ⊤ :=
  (atoms.hull_range _).trans cover

theorem not_complemented : ¬ IsComplemented star := by
  intro h
  obtain ⟨i,l⟩ := (atom_sigma star_atom h dot).mp (le_top.trans cover.ge)
  exact star_miss i l

variable (w : OnePoint ℕ → ℝ≥0∞)

def LowerBound := ∃ ε : ℝ≥0∞, 0 < ε ∧ ∃ n : ℕ, ∀ i : ℕ, n ≤ i → ε ≤ w i

theorem finite_support (h : LowerBound w) {s : Set (OnePoint ℕ)}
    (fin : AtomicPresentation.cost w s ≠ ∞) : s.Finite := by
  obtain ⟨ε,pos,n,l⟩ := h
  have k := ENNReal.finite_const_le_of_tsum_ne_top fin pos.ne'
  refine ((k.union ((Set.finite_Iio n).image (fun i : ℕ => (i : OnePoint ℕ)))).insert
    endPt).subset ?_
  intro x m
  induction x using OnePoint.rec with
  | infty => exact Set.mem_insert _ _
  | coe i =>
    apply Set.mem_insert_of_mem
    by_cases t : i < n
    · exact Or.inr ⟨i,t,rfl⟩
    left
    change ε ≤ s.indicator w i
    rw [Set.indicator_of_mem m]
    exact l i (le_of_not_gt t)

theorem small_sequence (h : ¬ LowerBound w) :
    ∃ s : Set (OnePoint ℕ), AtomicPresentation.cost w s ≠ ∞ ∧
      endPt ∉ s ∧ star ≤ atoms.hull s := by
  unfold LowerBound at h
  push Not at h
  choose u lo hi using fun n : ℕ =>
    h ((2⁻¹) ^ n) (pos_iff_ne_zero.mpr (pow_ne_zero _ (by simp))) n
  let v (n : ℕ) : OnePoint ℕ := u n
  refine ⟨Set.range v,?_,?_,?_⟩
  · rw [AtomicPresentation.cost,← tsum_subtype]
    refine ne_top_of_le_ne_top (b := (2 : ℝ≥0∞)) (by simp) ?_
    refine (tsum_le_tsum_comp_of_surjective (Set.rangeFactorization_surjective (f := v))
      (fun i : Set.range v => w i)).trans ?_
    rw [← ENNReal.tsum_geometric_two]
    exact tsum_le_tsum fun i => (hi i).le
  · rintro ⟨i,e⟩
    exact OnePoint.coe_ne_infty _ e
  by_contra miss
  obtain ⟨n,l⟩ := missing_iff.mp miss
  exact (not_lt_of_ge (lo n)) ((dot_initial (u n) n).mp (atoms.hull_le.mp l
    (Set.mem_range_self n : v n ∈ Set.range v)))

theorem admissible_iff : atoms.Admissible w ↔ w endPt = 0 ∨ LowerBound w := by
  constructor
  · intro a
    by_cases b : LowerBound w
    · exact Or.inr b
    obtain ⟨s,f,m,l⟩ := small_sequence w b
    exact Or.inl (a s s.to_countable f endPt l m)
  rintro (e|b)
  · apply atoms.admissible_of_complemented
    intro i
    induction i using OnePoint.rec with
    | infty => exact fun k => (k e).elim
    | coe i => exact fun _ => complemented i
  intro s _ f i l m
  rw [atoms.points_hull_finite (finite_support w b f)] at l
  exact (m l).elim

theorem prices_iff :
    (∃ ρ : SigmaValuation Region, ∀ i, ρ (point i) = w i) ↔ w endPt = 0 ∨ LowerBound w := by
  rw [← admissible_iff]
  refine ⟨?_,fun h => ⟨h.law,h.at_pt⟩⟩
  rintro ⟨ρ,e⟩
  rw [← funext e]
  exact atoms.admissible ρ

variable (ρ : SigmaValuation Region)

theorem stable_iff : ρ.StablySigmaContinuous ↔ ρ star = 0 := by
  rw [atoms.stable_iff]
  refine ⟨fun h => Classical.byContradiction fun b => not_complemented (h endPt b),?_⟩
  intro e i
  induction i using OnePoint.rec with
  | infty => exact fun k => (k e).elim
  | coe i => exact fun _ => complemented i

theorem sigmaFinite_iff : ρ.IsSigmaFiniteValuation ↔ ∀ i, ρ (dot i) ≠ ∞ := by
  rw [atoms.sigmaFinite_iff]
  constructor
  · rintro ⟨s,c,e,f⟩ i
    exact f i (atoms.necessary i ((atoms.detect_iff i).mpr (complemented i)) c
      (le_top.trans e.ge))
  exact fun h => ⟨_,Set.countable_range _,ordinary_cover,by rintro _ ⟨i,rfl⟩; exact h i⟩

theorem cocontinuous : ρ.IsCocontinuousOnFinite := atoms.cocontinuous ρ

end
end TailOpens
