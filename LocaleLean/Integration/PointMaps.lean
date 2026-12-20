/-
Copyright (c) 2026 LocaleLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LocaleLean contributors
-/
import LocaleLean.Integration.PointRecovery
import LocaleLean.Integration.CarrierTransport

/-! # Maps from an atomic region lattice

Every coframe map acts continuously on the point spaces equipped
with their patch topologies. If every nonempty region on the input
side contains a point, continuous maps account for all such maps
and determine them uniquely.
-/

open SigmaValuation SigmaValuation.FiniteLaw Order LocaleLean.Integration
open SigmaSublocale (openSub)
noncomputable section
namespace Point
variable {X Y Z : Type*} [SigmaFrame X] [SigmaFrame Y] [SigmaFrame Z]
  {A B : SigmaSublocale X} {x y : Point X}
attribute [local instance] patch
open ProbabilityLaw
variable {f : Point X → Point Y} {G H : SigmaSublocale Y → SigmaSublocale X}

theorem carries_image (k : IsCoframeMap G) (x : Point X) (A : SigmaSublocale Y) :
    ((pointLaw x).transport k).carrier ≤ A ↔ SigmaSublocale.kernel x ≤ G A := by
  rw [carrier_transport,point_carrier]

theorem point_image_atom (k : IsCoframeMap G) (x : Point X) :
    IsAtom ((pointLaw x).transport k).carrier := by
  refine ⟨fun e => x.kernel_ne_bot (bot_unique ?_),fun D l => ?_⟩
  · exact ((carries_image k x _).mp e.le).trans k.map_bot.le
  by_contra n
  apply l.not_ge
  apply basis_regions Y
  rintro C ⟨E,t⟩ b
  have i := k.isCompl t
  rcases (atom_or x.kernel_atom).mp (le_top.trans i.sup_eq_top.ge) with m | m
  · exact (carries_image k x _).mpr m
  exact (n (bot_unique (t.disjoint b (l.le.trans ((carries_image k x _).mpr m))))).elim

def action (k : IsCoframeMap G) (x : Point X) : Point Y := ofAtom (point_image_atom k x)

theorem acts_on_dirac (k : IsCoframeMap G) (x : Point X) :
    ProbabilityLaw.transport k (ProbabilityLaw.atPoint x) =
      ProbabilityLaw.atPoint (action k x) :=
  (carries_point_iff _).mp (kernel_ofAtom (point_image_atom k x)).ge

theorem trace_map (k : IsCoframeMap G) (A : SigmaSublocale Y) :
    trace (G A) = action k ⁻¹' trace A := by
  ext x
  rw [Set.mem_preimage,trace_mem,trace_mem,action,kernel_ofAtom,carries_image]

theorem action_continuous (k : IsCoframeMap G) : Continuous (action k) := by
  apply continuous_iff_isClosed.mpr
  intro S m
  obtain ⟨A,rfl⟩ := patch_closed.mp m
  rw [← trace_map]
  exact closed_trace _

theorem action_unique (k : IsCoframeMap G)
    (h : ∀ A : SigmaSublocale Y, trace (G A) = f ⁻¹' trace A) : action k = f := by
  funext x
  have l : x ∈ action k ⁻¹' trace (SigmaSublocale.kernel (f x)) := by
    rw [← trace_map,h,Set.mem_preimage,trace_point]
    exact Set.mem_singleton _
  rw [Set.mem_preimage,trace_point] at l
  exact l

theorem action_comp (k : IsCoframeMap G) {J : SigmaSublocale Z → SigmaSublocale Y}
    (t : IsCoframeMap J) : action (t.comp k) = action t ∘ action k := by
  apply action_unique
  intro A
  rw [Function.comp_apply,trace_map k,trace_map t]
  rfl

variable (a : IsAtomic (SigmaSublocale X))
include a

theorem action_inj (k : IsCoframeMap G) (l : IsCoframeMap H)
    (e : action k = action l) : G = H := by
  funext A
  apply atomic_recovery.mp a
  rw [trace_map k,trace_map l,e]

theorem lift (c : Continuous f) :
    ∃ G : SigmaSublocale Y → SigmaSublocale X, ∃ k : IsCoframeMap G, action k = f := by
  choose G r using fun A : SigmaSublocale Y => patch_closed.mp ((closed_trace A).preimage c)
  have k : IsCoframeMap G := by
    constructor
    · apply atomic_recovery.mp a
      rw [r,trace_bot,trace_bot,Set.preimage_empty]
    · intro A B
      apply atomic_recovery.mp a
      rw [r,trace_sup,trace_sup,r,r,Set.preimage_union]
    intro S
    apply atomic_recovery.mp a
    rw [r,trace_meet,trace_meet]
    ext x
    simp only [Set.mem_preimage,Set.mem_sInter,Set.forall_mem_image,r]
  exact ⟨G,k,action_unique k r⟩

theorem continuous_iff :
    Continuous f ↔ ∃! G : SigmaSublocale Y → SigmaSublocale X,
      ∃ k : IsCoframeMap G, action k = f := by
  constructor
  · intro c
    obtain ⟨G,k,e⟩ := lift a c
    exact ⟨G,⟨k,e⟩,by rintro H ⟨l,h⟩; exact action_inj a l k (h.trans e.symm)⟩
  rintro ⟨G,⟨k,rfl⟩,_⟩
  exact action_continuous k

end Point
end
