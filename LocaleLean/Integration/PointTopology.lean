/-
Copyright (c) 2026 LocaleLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LocaleLean contributors
-/
import LocaleLean.Integration.ExtremeProbabilities
import Mathlib.Topology.Bases

/-! # The topology on extreme probabilities

On points, use membership in complemented regions as a basis. This
topology is Hausdorff. Its closed sets are exactly the traces of all
regions, even without enough points to recover every region. Both
the point set and the basis can be read from marked probabilities.
-/

open SigmaValuation SigmaValuation.FiniteLaw Order LocaleLean.Integration
open SigmaSublocale (openSub)
noncomputable section
namespace Point
variable {X Y Z : Type*} [SigmaFrame X] [SigmaFrame Y] [SigmaFrame Z]
  {A B : SigmaSublocale X} {x y : Point X}

def trace (A : SigmaSublocale X) : Set (Point X) := {p | SigmaSublocale.kernel p ≤ A}

theorem trace_mem : x ∈ trace A ↔ SigmaSublocale.kernel x ≤ A := Iff.rfl

theorem trace_mono : Monotone (trace (X := X)) := fun _ _ l _ h =>
  le_trans h l

theorem trace_bot : trace (⊥ : SigmaSublocale X) = ∅ :=
  Set.eq_empty_of_forall_notMem fun p l => p.kernel_ne_bot (bot_unique l)

theorem trace_top : trace (⊤ : SigmaSublocale X) = Set.univ :=
  Set.eq_univ_of_forall fun _ => trace_mem.mpr le_top

theorem trace_sup (A B : SigmaSublocale X) : trace (A ⊔ B) = trace A ∪ trace B :=
  Set.ext fun p => atom_or p.kernel_atom

theorem trace_meet (S : Set (SigmaSublocale X)) :
    trace (sInf S) = ⋂₀ (trace '' S) := by
  ext p
  simp only [trace_mem,le_sInf_iff,Set.mem_sInter,Set.forall_mem_image]

theorem trace_compl (k : IsCompl A B) : trace B = (trace A)ᶜ := by
  have u := trace_sup A B
  rw [k.sup_eq_top,trace_top] at u
  refine Set.ext fun p => ⟨fun l a => p.kernel_ne_bot (bot_unique (k.disjoint a l)),?_⟩
  exact fun n => (Set.mem_union _ _ _ |>.mp (u.le (Set.mem_univ p))).resolve_left n

theorem trace_point (p : Point X) : trace (SigmaSublocale.kernel p) = {p} := by
  refine Set.ext fun q => ⟨fun l => atomEquiv.injective (Subtype.ext ?_),?_⟩
  · exact (p.kernel_atom.le_iff.mp l).resolve_left q.kernel_ne_bot
  exact fun e => (congrArg (fun q : Point X => SigmaSublocale.kernel q) (show q = p from e)).le

theorem trace_family (S : Set (Set (Point X))) (h : S ⊆ Set.range trace) :
    ⋂₀ S ∈ Set.range trace := by
  refine ⟨sInf (trace ⁻¹' S),?_⟩
  rw [trace_meet,Set.image_preimage_eq_of_subset h]

/-- The topology given by Boolean combinations of observations.
Use it locally, separately from the original observable logic. -/
@[instance_reducible] def patch (X : Type*) [SigmaFrame X] : TopologicalSpace (Point X) :=
  TopologicalSpace.ofClosed (Set.range trace) ⟨_,trace_bot⟩ trace_family
    (by rintro _ ⟨A,rfl⟩ _ ⟨B,rfl⟩; exact ⟨_,trace_sup A B⟩)

attribute [local instance] patch

theorem patch_closed {S : Set (Point X)} :
    IsClosed S ↔ ∃ A : SigmaSublocale X, trace A = S := by
  rw [← isOpen_compl_iff]
  change Sᶜᶜ ∈ Set.range trace ↔ _
  rw [compl_compl]
  rfl

theorem closed_trace (A : SigmaSublocale X) : IsClosed (trace A) :=
  patch_closed.mpr ⟨_,rfl⟩

theorem clopen_trace (a : IsComplemented A) : IsClopen (trace A) := by
  obtain ⟨B,k⟩ := a
  exact ⟨closed_trace _,isClosed_compl_iff.mp ((trace_compl k) ▸ closed_trace B)⟩

theorem disjoint_patch (n : ¬x ∈ trace A) :
    ∃ D : SigmaSublocale X, IsComplemented D ∧ x ∈ trace D ∧ trace D ⊆ (trace A)ᶜ := by
  by_contra k
  apply n
  change SigmaSublocale.kernel x ≤ A
  apply basis_regions X
  rintro C ⟨D,j⟩ b
  by_contra l
  exact k ⟨D,⟨_,j.symm⟩,(trace_compl j).ge l,
    (trace_compl j).le.trans (Set.compl_subset_compl.mpr (trace_mono b))⟩

theorem basis (X : Type*) [SigmaFrame X] :
    TopologicalSpace.IsTopologicalBasis
      {S : Set (Point X) | ∃ A, IsComplemented A ∧ trace A = S} := by
  refine TopologicalSpace.isTopologicalBasis_of_isOpen_of_nhds ?_ ?_
  · rintro _ ⟨A,k,rfl⟩
    exact (clopen_trace k).isOpen
  intro x S m o
  obtain ⟨A,e⟩ := patch_closed.mp o.isClosed_compl
  obtain ⟨D,k,r,s⟩ := disjoint_patch (x := x) (A := A) (by rw [e]; exact fun t => t m)
  exact ⟨_,⟨_,k,rfl⟩,r,by simpa only [e,compl_compl] using s⟩

theorem hausdorff (X : Type*) [SigmaFrame X] : T2Space (Point X) := by
  constructor
  intro x y n
  obtain ⟨D,⟨C,k⟩,r,s⟩ := disjoint_patch (A := SigmaSublocale.kernel y) (x := x) (by
    rw [trace_point]; exact n)
  refine ⟨_,_,(clopen_trace ⟨C,k⟩).isOpen,(clopen_trace ⟨D,k.symm⟩).isOpen,r,?_,?_⟩
  · rw [trace_compl k]
    exact fun t => s t (show y ∈ trace (SigmaSublocale.kernel y) from trace_mem.mpr le_rfl)
  rw [trace_compl k]
  exact disjoint_compl_right

/-- Restrict the marked faces to the extreme probabilities. -/
theorem marked_traces (S : Set (Point X)) :
    (∃ A, IsComplemented A ∧ trace A = S) ↔
      ∃ W ∈ ProbabilityLaw.markedFaces X, ProbabilityLaw.atPoint ⁻¹' W = S := by
  constructor
  · rintro ⟨A,⟨B,k⟩,rfl⟩
    exact ⟨_,Set.mem_range_self (⟨A,B,k⟩ : Clopen _),
      Set.ext fun x => ProbabilityLaw.point_mem x A⟩
  rintro ⟨_,⟨a,rfl⟩,rfl⟩
  exact ⟨a.elt,⟨_,a.isCompl'⟩,Set.ext fun x => (ProbabilityLaw.point_mem x _).symm⟩

end Point
end
