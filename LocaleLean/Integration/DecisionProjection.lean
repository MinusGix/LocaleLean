/-
Copyright (c) 2026 LocaleLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LocaleLean contributors
-/
import LocaleLean.Integration.DecisionKernel

/-! # Realizing a Boolean marking by an upper interval

The projection is forced on the whole lattice by the marked complemented
elements. Its kernel is principal, which suffices for an upper interval.
-/

open Order LocaleLean.Integration
noncomputable section
namespace Order
variable {L M : Type*} [Coframe L] [Coframe M] {A B : L} {F : L → M}
variable {D E : Set (Clopen M)} {g : BoundedLatticeHom (Clopen L) (Clopen M)}
  (i : Function.Injective g) (p : DecisionBasis (Set.range g))
variable (b : ComplementedBasis L) (a : CountableMeetsAt (⊥ : L))
  (s : PartitionSound L) (t : PartitionSound M)

namespace IsCoframeMap
variable (m : IsCoframeMap F)

include m b in
theorem upper_of_kernel (k : ∀ x, F x = ⊥ ↔ x ≤ A) :
    IntervalComparison A ⊤ F := by
  intro x y
  rw [inf_top_eq]
  refine ⟨fun l => ?_,fun l => (m.mono l).trans ?_⟩
  · rw [← avoidAll_avoided b y,avoidAll,sup_iInf_eq]
    apply le_iInf
    intro c
    apply c.val.isCompl'.le_sup_right_iff_inf_left_le.mpr
    apply (k _).mp
    rw [m.map_inf]
    exact ((m.isCompl c.val.isCompl').symm.disjoint.mono_left
      (l.trans (m.mono c.property))).eq_bot
  rw [m.map_sup,(k A).mpr le_rfl,bot_sup_eq]

end IsCoframeMap

namespace DecisionBasis

include i p b a t in
theorem coframe : IsCoframeMap (onCoframe g) :=
  ((p.partitions i).covers t).coframe b a

include p in
theorem onto (m : IsCoframeMap (onCoframe g)) : Function.Surjective (onCoframe g) := by
  intro y
  let S := {c : Clopen L | y ≤ (g c).compl}
  refine ⟨avoidAll S,le_antisymm ((p.test _ _).mpr ?_) ?_⟩
  · intro c _ _ h
    exact (onCoframe_mono g (le_avoidAll.mp (le_refl (avoidAll S)) c h)).trans
      (onCoframe_compl g c).le
  rw [avoidAll,m.map_iInf]
  apply le_iInf
  intro c
  rw [onCoframe_compl]
  exact c.property

include i b in
theorem top (x : L) (e : onCoframe g x = ⊤) : x = ⊤ := by
  apply top_unique
  apply b
  rintro u ⟨v,k⟩ l
  have z : (⊤ : Clopen M) ≤ g ⟨u,v,k⟩ :=
    e.ge.trans ((onCoframe_mono g l).trans (onCoframe_elt g ⟨u,v,k⟩).le)
  rw [← map_top g,reflects i] at z
  exact z

include i p b a s t

theorem comparison : IntervalComparison (base g) ⊤ (onCoframe g) :=
  (p.coframe i b a t).upper_of_kernel b (p.kill i s)

theorem rare : IsRare (base g) := by
  intro x l
  apply ge_of_eq
  apply top i b
  apply top_unique
  rw [← (p.coframe i b a t).map_top,p.comparison i b a s t,inf_top_eq]
  exact l

def realize : Set.Icc (base g) ⊤ ≃o M :=
  (p.comparison i b a s t).iso le_top (p.onto (p.coframe i b a t))

theorem equation (x : L) :
    realize i p b a s t (intervalProjection le_top x) = onCoframe g x :=
  (p.comparison i b a s t).fixed le_top x

theorem marking (c : Clopen L) :
    realize i p b a s t (intervalProjection le_top c.elt) = (g c).elt :=
  (equation i p b a s t _).trans (onCoframe_elt g c)

end DecisionBasis

end Order
end
