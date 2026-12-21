/-
Copyright (c) 2026 LocaleLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LocaleLean contributors
-/
import LocaleLean.Integration.ComplementedSelection
import LocaleLean.Integration.Clopen
import LocaleLean.Congruence.CountableCover
import LocaleLean.Integration.CountableCoverElements

/-! # Countably many tests for containing a nonempty piece

Every nonempty region contains a nonempty D with the following property.
Containing D is equivalent to meeting each of a sequence of complemented
regions. In a countably based presentation, take for D the least dense
part of a closed sublocale. No fittedness assumption is needed.
-/

open LocaleLean.Integration

namespace Order
variable {L : Type*} [Coframe L]

/-- The pieces with countably testable containment detect nonemptiness. -/
def CountableHitTests (L : Type*) [Coframe L] : Prop :=
  ∀ A : L, A ≠ ⊥ → ∃ D ≤ A, D ≠ ⊥ ∧ ∃ W : ℕ → Clopen L,
    ∀ Y : L, D ≤ Y ↔ ∀ i, ¬ Disjoint Y (W i).elt

open SigmaSublocale in
/-- Testing containment by countably many hits is equivalent to
admitting countable subcovers, for a nonzero region. -/
theorem countable_hits_iff {X : Type*} [SigmaFrame X] {K : SigmaSublocale X}
    (basis : SigmaFrame.HasCountableBasis X) (n : K ≠ ⊥) :
    HasCountableSubcover K ↔ ∃ W : ℕ → Clopen (SigmaSublocale X),
      ∀ Y : SigmaSublocale X, K ≤ Y ↔ ∀ i, ¬ Disjoint Y (W i).elt := by
  classical
  constructor
  · intro cover
    obtain ⟨v,e⟩ := clear_sequence cover basis
    obtain ⟨b,test⟩ := basis
    let U (j i : ℕ) : Clopen (SigmaSublocale X) :=
      if b i ≤ v j then ⊤ else ⟨_,_,(principalCongr_isCompl
        (show v j ≤ v j ⊔ b i from le_sup_left)).symm⟩
    refine ⟨fun m => U m.unpair.1 m.unpair.2,fun Y => ⟨?_,?_⟩⟩
    · intro l m d
      let j := m.unpair.1
      let i := m.unpair.2
      change Disjoint Y (U j i).elt at d
      by_cases a : b i ≤ v j
      · rw [show U j i = ⊤ from ite_eq_left a, Clopen.coe_top, disjoint_top] at d
        exact n (bot_unique (l.trans d.le))
      have q := (U j i).isCompl'.le_right_iff.mpr d
      rw [show U j i = _ from ite_eq_right a] at q
      exact a ((clear_principal_le_iff _ _).mp
        ((_root_.le_iSup (fun k => clearCongr (SigmaIdeal.principal (v k))) j).trans
          (e.ge.trans l)) _ (le_principalCongr_iff.mp q))
    intro g
    rw [e]
    apply _root_.iSup_le
    intro j
    apply (clear_principal_le_iff _ _).mpr
    intro a r
    apply test
    intro i w
    by_contra q
    have z := g (Nat.pair j i)
    simp only [Nat.unpair_pair] at z
    apply z
    apply (U j i).isCompl'.le_right_iff.mp
    rw [show U j i = _ from ite_eq_right q]
    apply le_principalCongr_iff.mpr
    have k := Y.inf_congr r (Y.refl (v j ⊔ b i))
    rw [inf_eq_left.mpr le_sup_left, inf_eq_right.mpr (sup_le_sup_left w _)] at k
    exact k
  rintro ⟨W,q⟩ S h
  have pick (i) : ∃ x ∈ S, ¬ Disjoint x (W i).elt := by
    by_contra! l
    exact (q _).mp h i ((W i).isCompl'.le_right_iff.mp
      (_root_.sSup_le fun x m => (W i).isCompl'.le_right_iff.mpr (l x m)))
  choose f a d using pick
  refine ⟨Set.range f,Set.range_subset_iff.mpr a,Set.countable_range _,(q _).mpr ?_⟩
  exact fun i u => d i (u.mono_left (_root_.le_sSup (Set.mem_range_self i)))

open SigmaSublocale in
theorem hitTests_regions {X : Type*} [SigmaFrame X]
    (basis : SigmaFrame.HasCountableBasis X) :
    CountableHitTests (SigmaSublocale X) := by
  classical
  intro A n
  obtain ⟨u,l,h⟩ : ∃ u, clearCongr (SigmaIdeal.principal u) ≤ A ∧
      clearCongr (SigmaIdeal.principal u) ≠ ⊥ := by
    by_contra k
    exact n (bot_unique (le_of_clear_principal_le basis fun v t =>
      le_of_eq (Classical.byContradiction fun r => k ⟨v,t,r⟩)))
  exact ⟨_,l,h,(countable_hits_iff basis h).mp (clear_principal_countable basis u)⟩

/-- One subset of indices simultaneously splits countably many infinite rows. -/
theorem split_infinite_rows (R : ℕ → ℕ → Prop)
    (h : ∀ i n, ∃ j ≥ n, R i j) :
    ∃ S : Set ℕ, ∀ i, (∃ j ∈ S, R i j) ∧ ∃ j ∉ S, R i j := by
  choose f ge hit using h
  let k : ℕ → ℕ := Nat.rec (f 0 0) (fun n a => f ((n+1)/2) (a+1))
  have m : StrictMono k := strictMono_nat_of_lt_succ fun n => ge ((n+1)/2) (k n+1)
  have t : ∀ n, R (n/2) (k n) := by
    rintro (_ | n)
    · exact hit 0 0
    exact hit ((n+1)/2) (k n+1)
  refine ⟨Set.range (fun n => k (2*n)),fun i =>
    ⟨⟨_,Set.mem_range_self i,?_⟩,⟨k (2*i+1),?_,?_⟩⟩⟩
  · simpa only [show 2*i/2 = i by omega] using t (2*i)
  · rintro ⟨j,e⟩
    have z : 2*j = 2*i+1 := m.injective e
    omega
  simpa only [show (2*i+1)/2 = i by omega] using t (2*i+1)

end Order
