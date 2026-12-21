/-
Copyright (c) 2026 LocaleLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LocaleLean contributors
-/
import LocaleLean.Integration.RareAntichain
import LocaleLean.Integration.BinaryOverlaps
import LocaleLean.Integration.RegularKernel

/-! # Coding arbitrary sets of reals inside a single boundary -/

open Order
noncomputable section
namespace Order
variable {L : Type*} [Coframe L] {B : L}

/-- Regular regions with nonzero boundaries inside B. Each boundary
can be separated from the join of all the others. -/
structure BoundaryFamily (B : L) where
  event : Set ℕ → L
  regular : ∀ i, ￢￢(event i) = event i
  inside : ∀ i, event i ⊓ ￢(event i) ≤ B
  separate : ∀ i, ∃ U : L, ¬ event i ⊓ ￢(event i) ≤ U ∧
    ∀ j, j ≠ i → event j ⊓ ￢(event j) ≤ U

namespace BoundaryFamily
variable (f : BoundaryFamily B)

def part (S : Set (Set ℕ)) : L := ⨆ i : S, f.event i.val ⊓ ￢(f.event i.val)

theorem below (S) : f.part S ≤ B := iSup_le fun i => f.inside i.val

theorem read (S) (i) : f.event i ⊓ ￢(f.event i) ≤ f.part S ↔ i ∈ S := by
  constructor
  · intro k
    by_contra h
    obtain ⟨U,n,l⟩ := f.separate i
    exact n (k.trans (iSup_le fun j => l j.val fun e => h (e ▸ j.property)))
  · intro h
    exact le_iSup (fun j : S => f.event j.val ⊓ ￢(f.event j.val)) ⟨i,h⟩

theorem part_le (S T) : f.part S ≤ f.part T ↔ S ⊆ T :=
  ⟨fun k i h => (f.read _ i).mp (((f.read _ _).mpr h).trans k),
    fun k => iSup_le fun i => (f.read _ _).mpr (k i.property)⟩

def parts : Set (Set ℕ) ↪o L := OrderEmbedding.ofMapLEIff f.part f.part_le

end BoundaryFamily
end Order

open SigmaSublocale LocaleLean.Integration
namespace SigmaValuation.RegularAvoidance
variable {X : Type*} [SigmaFrame X]

/-- No valuation or atomlessness assumption. -/
theorem boundaryFamily (g : ClopenGenerated X) (b : SigmaFrame.HasCountableBasis X)
    {R : SigmaSublocale X} (r : ￢￢R = R) (n : R ⊓ ￢R ≠ ⊥) :
    Nonempty (BoundaryFamily (R ⊓ ￢R)) := by
  let Y := R ⊓ ￢R
  have p : RegularMeet Bool Y := regularMeet_pair.mpr ⟨_,_,r,hnot_hnot_hnot _,rfl⟩
  obtain ⟨V,k,l⟩ := antichain g b p.sequence (rare_boundary R) n
  let C (s : Set ℕ) := closedSub (V s)
  have c (s) : IsComplemented (C s) := ⟨_,closedSub_isCompl_openSub _⟩
  have o (s) : ￢￢(R ⊓ C s) = R ⊓ C s := regular_cut r (c s)
  have e (s) : R ⊓ C s ⊓ ￢(R ⊓ C s) = Y ⊓ C s := by
    have d := boundary_on_cut r (hnot_hnot_hnot R) (rare_boundary R) (c s)
      (by rw [sup_hnot_self]; exact le_top)
    rw [o,inf_comm (￢_)] at d
    exact d.symm
  refine ⟨fun s => R ⊓ C s,o,fun i => (e i).le.trans inf_le_left,fun i => ?_⟩
  refine ⟨openSub (V i),fun z => ?_,fun j d => ?_⟩
  · exact k i (disjoint_self.mp
      ((openSub_isCompl_closedSub _).disjoint.mono ((e i).ge.trans z) inf_le_right))
  · rw [e]
    apply (openSub_isCompl_closedSub _).le_left_iff.mpr
    have w := (disjoint_iff.mp (l d))
    change (Y ⊓ C j) ⊓ (Y ⊓ C i) = ⊥ at w
    rw [inf_inf_inf_comm,inf_idem,← inf_assoc] at w
    exact disjoint_iff.mpr w

end SigmaValuation.RegularAvoidance
end
