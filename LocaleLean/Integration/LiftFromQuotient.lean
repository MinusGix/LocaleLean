/-
Copyright (c) 2026 LocaleLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LocaleLean contributors
-/
import LocaleLean.Integration.RecoverUpper

/-! # Isomorphisms over a common quotient

If both projections reflect top and preserve nonempty regular
overlaps, there is a unique lift from the quotient order. If the
quotient itself passes the countable meets test then the projection
is an isomorphism.
-/

open LocaleLean.Integration
noncomputable section
namespace Order
open IsCoframeMap
variable {L M K : Type*} [Coframe L] [Coframe M] [CompleteLattice K]
  {F : L → K} {G : M → K} (m : IsCoframeMap F) (o : Function.Surjective F)
  (t : support F = ⊤) (r : ReflectsBoundaries F)
  (b : ComplementedBasis L) (a : CountableMeetsAt (⊥ : L)) (s : PartitionSound L)

namespace IsCoframeMap
include m o t r b s in
theorem injective_of_small (k : CountableMeetsAt (⊥ : K)) : Function.Injective F := by
  let := m.quotientCoframe o
  let e := m.clopenIso o t r
  let z := onCoframe (isoBoolean e.symm)
  have j : IsCoframeMap z :=
    ((PreservesPartitions.iso e.symm).covers s).coframe (m.quotientBasis o b) k
  have l := clopen_ext b (m.comp j) (of_iso (OrderIso.refl L)) (fun c => by
    change onCoframe (isoBoolean e.symm) (e c).elt = c.elt
    rw [onCoframe_elt]
    exact congrArg Clopen.elt (e.symm_apply_apply c))
  exact Function.LeftInverse.injective (show Function.LeftInverse z F from
    fun x => congrFun l x)

variable (n : IsCoframeMap G) (p : Function.Surjective G)
  (u : support G = ⊤) (v : ReflectsBoundaries G)
  (d : ComplementedBasis M) (h : CountableMeetsAt (⊥ : M)) (w : PartitionSound M)

include m o t r b a s n p u v d h w in
theorem unique_above : ∃! f : L ≃o M, ∀ x, G (f x) = F x := by
  let := m.quotientCoframe o
  let i := m.clopenIso o t r
  let j := n.clopenIso p u v
  let e := i.trans j.symm
  let f := complementedIso b a d h s w e
  have z (c : Clopen L) : f c.elt = (e c).elt :=
    complementedIso_elt b a d h s w e c
  have q : G ∘ f = F := clopen_ext b ((of_iso f).comp n) m (fun c => by
    rw [Function.comp_apply,z]
    exact congrArg Clopen.elt (j.apply_symm_apply (i c)))
  refine ⟨f,fun x => congrFun q x,fun g y => ?_⟩
  apply OrderIso.ext
  apply clopen_ext b (of_iso g) (of_iso f)
  intro c
  have k : j ((of_iso g).clopens c) = j ((of_iso f).clopens c) :=
    Clopen.ext ((y c.elt).trans (congrFun q c.elt).symm)
  exact congrArg Clopen.elt (j.injective k)

end IsCoframeMap
end Order
end
