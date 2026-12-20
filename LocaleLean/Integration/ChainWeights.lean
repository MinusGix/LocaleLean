/-
Copyright (c) 2026 LocaleLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LocaleLean contributors
-/
import LocaleLean.Integration.ChainCuts

/-! # A local price criterion on a chain of cuts

The value at a positive cut is unrestricted. The prices immediately
to its right must have a positive lower bound. For σ-finiteness, the
finite-price cuts must meet every nonempty right neighborhood.
-/

open scoped ENNReal
open SigmaValuation SigmaCompleteLattice
namespace ChainCuts
noncomputable section
open SigmaSublocale (kernel openSub)
variable {X : Type*} [SigmaFrame X] (total : ∀ a b : X, a ≤ b ∨ b ≤ a)

variable (basis : SigmaFrame.HasCountableBasis X)

def RightBound (w : Cut X → ℝ≥0∞) : Prop :=
  ∀ x, w x ≠ 0 → ∃ (b : X) (ε : ℝ≥0∞), x.val < b ∧ 0 < ε ∧
    ∀ y : Cut X, x.val < y.val → y.val < b → ε ≤ w y

theorem local_iff (w : Cut X → ℝ≥0∞) :
    (presentation total basis).Admissible w ↔ RightBound w := by
  classical
  let p := presentation total basis
  constructor
  · intro a x pos
    by_contra! bad
    obtain ⟨b,h⟩ := basis
    let u (n) := if x.val < b n then b n else ⊤
    have l (n) : x.val < u n := by
      unfold u
      split
      · assumption
      exact lt_top_iff_ne_top.mpr x.property
    choose v lo hi small using fun n : ℕ => bad (u n) ((2⁻¹) ^ n) (l n)
      (pos_iff_ne_zero.mpr (pow_ne_zero _ (by simp)))
    have fin : AtomicPresentation.cost w (Set.range v) ≠ ∞ := by
      rw [AtomicPresentation.cost,← tsum_subtype]
      refine ne_top_of_le_ne_top (b := (2 : ℝ≥0∞)) (by simp) ?_
      refine (tsum_le_tsum_comp_of_surjective (Set.rangeFactorization_surjective (f := v))
        (fun i : Set.range v => w i)).trans ?_
      rw [← ENNReal.tsum_geometric_two]
      exact tsum_le_tsum fun i => (small i).le
    refine pos (a _ (Set.countable_range v) fin x ((closure total x _).mpr ?_) ?_)
    · intro z k
      obtain ⟨n,t,r⟩ : ∃ n, x.val < b n ∧ b n ≤ z := by
        by_contra none
        refine k.not_ge (h _ _ fun n q => ?_)
        by_contra t
        exact none ⟨n,lt_of_le_not_ge ((total (b n) x.val).resolve_left t) t,q⟩
      exact ⟨v n,Set.mem_range_self _,(lo n).le,
        (hi n).trans_le (by simpa only [u,ite_eq_left t] using r)⟩
    rintro ⟨i,e⟩
    exact (lo i).ne (congrArg Subtype.val e.symm)
  intro b s _ f x l m
  by_contra bad
  obtain ⟨z,ε,k,t,g⟩ := b x bad
  let r := {y ∈ s | x.val ≤ y.val ∧ y.val < z}
  have sub : r ⊆ s := fun _ h => h.1
  have fin : r.Finite := by
    refine (ENNReal.finite_const_le_of_tsum_ne_top f t.ne').subset ?_
    intro y h
    change ε ≤ s.indicator w y
    rw [Set.indicator_of_mem h.1]
    exact g y (lt_of_le_of_ne h.2.1 fun e => m ((Subtype.ext e : x = y).symm ▸ h.1)) h.2.2
  have le : x ∈ p.points (p.hull r) := by
    apply (closure total x r).mpr
    intro u h
    have lt : x.val < z ⊓ u := by
      rcases total z u with q|q
      · rwa [inf_eq_left.mpr q]
      rwa [inf_eq_right.mpr q]
    obtain ⟨y,n,d,o⟩ := (closure total x s).mp l _ lt
    exact ⟨y,⟨n,d,o.trans_le inf_le_left⟩,d,o.trans_le inf_le_right⟩
  rw [p.points_hull_finite fin] at le
  exact m (sub le)

include basis in
theorem weight_iff (w : Cut X → ℝ≥0∞) :
    (∃ ρ : SigmaValuation (SigmaSublocale X), ∀ x, ρ (atom total x) = w x) ↔ RightBound w := by
  rw [← local_iff total basis]
  refine ⟨?_,fun h => ⟨h.law,h.at_pt⟩⟩
  rintro ⟨ρ,e⟩
  rw [← funext e]
  exact (presentation total basis).admissible ρ

variable (ρ : SigmaValuation (SigmaSublocale X))
include basis

theorem sigmaFinite_iff : ρ.IsSigmaFiniteValuation ↔
    ∀ (x : Cut X) (b : X), x.val < b →
      ∃ y : Cut X, x.val ≤ y.val ∧ y.val < b ∧ ρ (atom total y) ≠ ∞ := by
  rw [(presentation total basis).sigmaFinite_iff]
  constructor
  · rintro ⟨s,_,e,f⟩ x b l
    obtain ⟨y,m,h,k⟩ := (closure total x s).mp (le_top.trans e.ge) b l
    exact ⟨y,h,k,f y m⟩
  intro h
  let s := {x | ρ (atom total x) ≠ ∞}
  obtain ⟨u,k,c,e⟩ := reduce total basis s
  refine ⟨u,c,e.trans (top_unique (spatial total basis.principalIdeals ?_)),fun _ m => k m⟩
  intro x _
  apply (closure total x s).mpr
  intro b l
  obtain ⟨y,r,t,m⟩ := h x b l
  exact ⟨y,m,r,t⟩

theorem null_iff (A : SigmaSublocale X) :
    ρ A = 0 ↔ ∀ x, atom total x ≤ A → ρ (atom total x) = 0 :=
  (presentation total basis).zero_iff ρ A

end
end ChainCuts
