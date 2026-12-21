/-
Copyright (c) 2026 LocaleLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LocaleLean contributors
-/
import LocaleLean.Integration.ComplementLifting

/-! # Recover the source and projection from the quotient order

When top and the nonempty regular overlaps survive, the quotient's
complemented order presents the original lattice. Intersecting the
complementary constraints in the quotient gives the original map.
-/

open LocaleLean.Integration
noncomputable section
namespace Order
variable {L M : Type*} [Coframe L] [Coframe M] {F : L → M}
open IsCoframeMap

namespace IsCoframeMap
variable (m : IsCoframeMap F) (o : Function.Surjective F) (t : support F = ⊤)

variable (r : ReflectsBoundaries F) (b : ComplementedBasis L)
  (a : CountableMeetsAt (⊥ : L)) (s : PartitionSound L)

def decisions (m : IsCoframeMap F) (o : Function.Surjective F) (t : support F = ⊤)
    (r : ReflectsBoundaries F) : Clopen L ≃o ComplementedOrder M :=
  (m.clopenIso o t r).trans (ComplementedOrder.clopen M)

def recoverSource : L ≃o PartitionCompletion M :=
  (PartitionIdeal.recover b a s).trans (PartitionIdeal.congr (m.decisions o t r)).dual

theorem recoverSource_mem (x : L) (c : Clopen L) :
    m.decisions o t r c ∈ (OrderDual.ofDual (m.recoverSource o t r b a s x)).val ↔
      x ≤ c.compl := by
  let e := m.decisions o t r
  change e.symm (e c) ∈ avoided x ↔ _
  rw [e.symm_apply_apply]
  rfl

theorem evaluate_source (x : L) :
    PartitionCompletion.evaluate (m.recoverSource o t r b a s x) = F x := by
  apply le_antisymm
  · have q : F (avoidAll (avoided x)) = F x := congrArg F (avoidAll_avoided b x)
    refine le_trans ?_ q.le
    rw [avoidAll,m.map_iInf]
    exact le_iInf fun c => sInf_le ⟨_,(m.recoverSource_mem o t r b a s x c.val).mpr c.property,
      m.isCompl c.val.isCompl'⟩
  apply le_sInf
  rintro y ⟨z,h,k⟩
  obtain ⟨c,rfl⟩ := (m.decisions o t r).surjective z
  have e : F c.compl = y := (m.isCompl c.isCompl').right_unique k
  exact (m.mono ((m.recoverSource_mem o t r b a s x c).mp h)).trans e.le

end IsCoframeMap

namespace IsCoframeMap
variable {K : Type*} [CompleteLattice K] {G : L → K}
  (g : IsCoframeMap G) (q : Function.Surjective G) (h : support G = ⊤)
  (d : ReflectsBoundaries G)
  (b : ComplementedBasis L) (a : CountableMeetsAt (⊥ : L)) (s : PartitionSound L)

/-- The proposed output type uses only the complete order of K. -/
def reconstruct (g : IsCoframeMap G) (q : Function.Surjective G) (h : support G = ⊤)
    (d : ReflectsBoundaries G) (b : ComplementedBasis L) (a : CountableMeetsAt (⊥ : L))
    (s : PartitionSound L) : L ≃o PartitionCompletion K :=
  letI := g.quotientCoframe q
  g.recoverSource q h d b a s

theorem evaluate_reconstruct (x : L) :
    PartitionCompletion.evaluate (g.reconstruct q h d b a s x) = G x := by
  let := g.quotientCoframe q
  exact g.evaluate_source q h d b a s x

end IsCoframeMap
end Order
end
