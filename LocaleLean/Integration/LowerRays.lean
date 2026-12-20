/-
Copyright (c) 2026 LocaleLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LocaleLean contributors
-/
import LocaleLean.Integration.AtomicLaws
import LocaleLean.SigmaSublocale.PointAtoms

/-! # A faithful probability with no extension to the region lattice

Lower rays form a densely ordered chain. Countably many points
separate its opens, yet no atom is complemented. Thus every finite
σ-valuation on its region lattice vanishes, even though the opens
support a faithful probability. This addresses the proposed Boolean
extension in Section 7 of Simpson, Measure, Randomness and Sublocales.
-/

open SigmaCompleteLattice SigmaValuation
open scoped ENNReal

namespace SigmaSublocale
variable {X : Type*} [SigmaFrame X] (total : ∀ a b : X, a ≤ b ∨ b ≤ a)

/-- Cut strictly above a threshold. -/
def cutPoint (total : ∀ a b : X, a ≤ b ∨ b ≤ a) (x : X) (hx : x ≠ ⊤) : Point X where
  toFun a := ¬ a ≤ x
  map_bot' := propext ⟨fun h => h bot_le,False.elim⟩
  map_top' := propext ⟨fun _ => trivial,fun _ le => hx (top_unique le)⟩
  map_inf' a b := by
    apply propext
    refine ⟨fun h => ⟨fun e => h (inf_le_left.trans e),fun e => h (inf_le_right.trans e)⟩,?_⟩
    intro h e
    rcases total a b with le|le
    · exact h.1 ((le_inf le_rfl le).trans e)
    exact h.2 ((le_inf le le_rfl).trans e)
  map_σSup' f := by
    apply propext
    rw [Point.σSup_prop_iff]
    exact ⟨fun h => by_contra fun bad => h (σSup_le _ _ fun i =>
      Classical.byContradiction fun ne => bad ⟨i,ne⟩),
      fun ⟨i,ne⟩ le => ne ((le_σSup _ i).trans le)⟩

variable [Nontrivial X] [DenselyOrdered X] (basis : SigmaFrame.HasCountableBasis X)
include total basis

theorem countable_atoms_of_dense_chain :
    ∃ p : ℕ → SigmaSublocale X, (∀ i, IsAtom (p i)) ∧ σSup p = ⊤ := by
  classical
  obtain ⟨b,h⟩ := basis
  let t (i) := if b i = ⊤ then ⊥ else b i
  have small (i) : t i ≠ ⊤ := by
    unfold t
    split
    · exact bot_ne_top
    assumption
  let p (i) := SigmaSublocale.kernel (cutPoint total (t i) (small i))
  refine ⟨p,fun i => Point.kernel_atom _,top_unique ?_⟩
  have step {x y : X} (e : (σSup p).rel x y) : x ≤ y := by
    by_contra bad
    obtain ⟨c,lo,hi⟩ := exists_between (lt_of_le_not_ge ((total x y).resolve_left bad) bad)
    obtain ⟨i,l,n⟩ : ∃ i, b i ≤ c ∧ ¬ b i ≤ y := by
      by_contra! miss
      exact lo.not_ge (h c y miss)
    have mid := (total (b i) y).resolve_left n
    have eq : t i = b i := ite_eq_right (l.trans_lt hi).ne_top
    have v : (¬ x ≤ t i) = (¬ y ≤ t i) := le_σSup p i _ _ e
    rw [eq] at v
    exact (v.mp (l.trans_lt hi).not_ge) mid
  exact fun _ _ e => le_antisymm (step e) (step ((σSup p).symm e))

theorem stable_zero_of_dense_chain (ν : SigmaValuation (SigmaSublocale X))
    (stable : ν.StablySigmaContinuous) (Z : SigmaSublocale X) : ν Z = 0 := by
  obtain ⟨_,atoms,cov⟩ := countable_atoms_of_dense_chain total basis
  exact stable.zero_of_no_complemented_atoms atoms cov no_complemented_atom Z

theorem no_extension_of_dense_chain (μ : SigmaValuation X) [μ.IsFiniteValuation]
    (pos : μ ⊤ ≠ 0) : ¬ ∃ ν : SigmaValuation (SigmaSublocale X), ν.onOpens = μ := by
  rintro ⟨ν,eq⟩
  have top : ν ⊤ = μ ⊤ := (onOpens_top ν).symm.trans (congrArg (· ⊤) eq)
  have : ν.IsFiniteValuation := ⟨top.trans_ne (μ.measure_ne_top _)⟩
  exact pos (top.symm.trans
    (stable_zero_of_dense_chain total basis ν ν.stablySigmaContinuous_of_finite ⊤))

end SigmaSublocale

namespace LowerRays
noncomputable section
private abbrev I := ↥(Set.Iic (1 : ℝ≥0∞))

/-- The end point u names the ray [0,u) of the half-open unit interval. -/
def Opens := I

instance : CompleteLattice Opens := inferInstanceAs (CompleteLattice I)
instance : LinearOrder Opens := inferInstanceAs (LinearOrder I)
instance : DenselyOrdered Opens := inferInstanceAs (DenselyOrdered I)
instance : Nontrivial Opens :=
  ⟨⊥,⊤,fun e => zero_ne_one (congrArg (fun a : I => a.val) e)⟩

instance : SigmaFrame Opens where
  inf_σSup_le x f := by
    change x ⊓ (⨆ i, f i) ≤ ⨆ i, x ⊓ f i
    by_contra! lt
    have gt := lt_of_lt_of_le lt inf_le_left
    apply (lt_of_lt_of_le lt inf_le_right).not_ge
    apply iSup_le
    intro i
    rcases le_total x (f i) with l|l
    · exact False.elim (gt.not_ge ((le_inf le_rfl l).trans (le_iSup (fun i => x ⊓ f i) i)))
    exact (le_inf l le_rfl).trans (le_iSup (fun i => x ⊓ f i) i)

theorem basis : SigmaFrame.HasCountableBasis Opens := by
  refine ⟨TopologicalSpace.denseSeq I,fun a u h => ?_⟩
  by_contra! bad
  have dense : Dense (Set.range (TopologicalSpace.denseSeq I)) :=
    TopologicalSpace.denseRange_denseSeq I
  obtain ⟨_,⟨i,rfl⟩,lo,hi⟩ := dense.exists_between (show (u : I) < (a : I) from bad)
  exact lo.not_ge (h i hi.le)

def length : SigmaValuation Opens where
  toFun u := (u : I).val
  map_bot' := rfl
  monotone' := fun _ _ le => le
  modular' a b := by
    rcases le_total a b with l|l
    · rw [sup_eq_right.mpr l,inf_eq_left.mpr l,add_comm]
    rw [sup_eq_left.mpr l,inf_eq_right.mpr l]
  σcontinuous' f _ := Set.Iic.coe_iSup f

instance : length.IsProbabilityValuation := ⟨rfl⟩

theorem strict : Random.IsFaithful length := fun _ _ _ e => Subtype.ext e

theorem no_extension : ¬ ∃ ν : SigmaValuation (SigmaSublocale Opens), ν.onOpens = length :=
  SigmaSublocale.no_extension_of_dense_chain le_total basis length one_ne_zero

theorem not_fitted : ¬ SigmaSublocale.IsFitted Opens :=
  fun fit => no_extension ⟨length.outerSubValuation fit,
    SigmaValuation.ext fun u => length.outerSub_openSub u⟩

end
end LowerRays
