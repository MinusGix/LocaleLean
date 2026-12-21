/-
Copyright (c) 2026 LocaleLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LocaleLean contributors
-/
import LocaleLean.Integration.PointTopology

/-! # When the extreme probabilities suffice

The closed-set construction is exact iff every nonempty region
contains a point. It suffices to test this on the order of regions,
since atoms and points agree, without assumptions on the base.
-/

open SigmaValuation SigmaValuation.FiniteLaw Order LocaleLean.Integration
open SigmaSublocale (openSub)
noncomputable section
namespace Point
variable {X Y Z : Type*} [SigmaFrame X] [SigmaFrame Y] [SigmaFrame Z]
  {A B : SigmaSublocale X} {x y : Point X}
attribute [local instance] patch

theorem atomic_iff :
    IsAtomic (SigmaSublocale X) ↔ ∀ A : SigmaSublocale X, A ≠ ⊥ → (trace A).Nonempty := by
  rw [isAtomic_iff]
  refine ⟨fun h A n => ?_,fun k A => or_iff_not_imp_left.mpr fun n => ?_⟩
  · obtain ⟨D,a,l⟩ := (h A).resolve_left n
    exact ⟨ofAtom a,trace_mem.mpr ((kernel_ofAtom a).le.trans l)⟩
  obtain ⟨x,t⟩ := k A n
  exact ⟨_,x.kernel_atom,t⟩

theorem trace_order (a : IsAtomic (SigmaSublocale X)) : trace A ⊆ trace B ↔ A ≤ B := by
  refine ⟨fun l => basis_regions X _ _ ?_,fun h => trace_mono h⟩
  rintro C ⟨D,k⟩ b
  apply k.le_left_iff.mpr
  apply disjoint_iff.mpr
  by_contra n
  obtain ⟨x,r⟩ := atomic_iff.mp a _ n
  obtain ⟨u,v⟩ := le_inf_iff.mp (trace_mem.mp r)
  exact x.kernel_ne_bot (bot_unique (k.disjoint
    ((trace_mem.mp (l (trace_mem.mpr u))).trans b) v))

theorem atomic_recovery :
    IsAtomic (SigmaSublocale X) ↔ Function.Injective (trace (X := X)) := by
  refine ⟨fun h _ _ e => le_antisymm ((trace_order h).mp e.le) ((trace_order h).mp e.ge),
    fun k => atomic_iff.mpr fun A n => Set.nonempty_iff_ne_empty.mpr ?_⟩
  exact fun e => n (k (e.trans trace_bot.symm))

theorem atomic_detects (a : IsAtomic (SigmaSublocale X)) : Band.Detects X := by
  intro A n
  obtain ⟨P,h,l⟩ := (a.eq_bot_or_exists_atom_le A).resolve_left n
  obtain ⟨μ,t,k⟩ := carries_iff_carrier.mp (Band.atom_carries h)
  exact carries_iff_carrier.mpr ⟨μ,t,k.trans l⟩

theorem generated (a : IsAtomic (SigmaSublocale X)) (A : SigmaSublocale X) :
    (⨆ p ∈ trace A, SigmaSublocale.kernel p) = A :=
  le_antisymm (iSup_le fun _ => iSup_le fun m => trace_mem.mp m)
    ((trace_order a).mp fun p m => trace_mem.mpr (le_iSup₂_of_le p m le_rfl))

def recover (a : IsAtomic (SigmaSublocale X)) :
    SigmaSublocale X ≃o {S : Set (Point X) // IsClosed S} :=
  OrderIso.ofSurjective (f := {
    toFun A := ⟨trace A,closed_trace _⟩
    inj' := fun _ _ e => atomic_recovery.mp a (congrArg Subtype.val e)
    map_rel_iff' := trace_order a }) (fun S => by
      obtain ⟨A,e⟩ := patch_closed.mp S.property
      exact ⟨A,Subtype.ext e⟩)

theorem complemented_iff (a : IsAtomic (SigmaSublocale X)) :
    IsComplemented A ↔ IsClopen (trace A) := by
  refine ⟨clopen_trace,fun k => ?_⟩
  obtain ⟨B,e⟩ := patch_closed.mp k.isOpen.isClosed_compl
  refine ⟨B,IsCompl.of_eq (atomic_recovery.mp a ?_) (atomic_recovery.mp a ?_)⟩
  · rw [trace_bot,show trace (A ⊓ B) = trace A ∩ trace B from
      Set.ext fun _ => by simp only [trace_mem,Set.mem_inter_iff,le_inf_iff],e,Set.inter_compl_self]
  rw [trace_sup,e,trace_top,Set.union_compl_self]

theorem all_marks (a : IsAtomic (SigmaSublocale X)) (S : Set (Point X)) :
    IsClopen S ↔
      ∃ W ∈ ProbabilityLaw.markedFaces X, ProbabilityLaw.atPoint ⁻¹' W = S := by
  rw [← marked_traces]
  constructor
  · intro k
    obtain ⟨A,e⟩ := patch_closed.mp k.isClosed
    exact ⟨A,(complemented_iff a).mpr (e.symm ▸ k),e⟩
  rintro ⟨A,k,rfl⟩
  exact clopen_trace k

end Point
end
