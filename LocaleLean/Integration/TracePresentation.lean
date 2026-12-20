/-
Copyright (c) 2026 LocaleLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LocaleLean contributors
-/
import LocaleLean.SigmaSublocale.Reconstruction

/-! # Isomorphisms of orders presented by bounded-join traces

No completeness assumption on the external types is needed.
An isomorphism of the representing pieces extends uniquely to
the represented orders. The converse requires that every ambient
isomorphism respects the two distinguished subsets.
-/

open Order
noncomputable section
namespace Order
variable {K L P Q : Type*} [PartialOrder K] [PartialOrder L] [PartialOrder P] [PartialOrder Q]

structure TracePresentation (K P : Type*) [PartialOrder K] [PartialOrder P] where
  part : P ↪o K
  ideals : K ≃o BoundedJoinIdeal P
  mem : ∀ x p, p ∈ (ideals x).val ↔ part p ≤ x

namespace TracePresentation
variable (b : TracePresentation K P) (c : TracePresentation L Q)

def extend (e : P ≃o Q) : K ≃o L :=
  b.ideals.trans ((BoundedJoinIdeal.congr e).trans c.ideals.symm)

theorem extend_mem (e : P ≃o Q) (x : K) (q : Q) :
    q ∈ (c.ideals (b.extend c e x)).val ↔ b.part (e.symm q) ≤ x := by
  rw [extend,OrderIso.trans_apply,OrderIso.trans_apply,c.ideals.apply_symm_apply]
  exact b.mem _ _

theorem extend_part (e : P ≃o Q) (p : P) : b.extend c e (b.part p) = c.part (e p) := by
  apply c.ideals.injective
  refine Subtype.ext (Set.ext fun q => ?_)
  rw [b.extend_mem,c.mem,b.part.le_iff_le,c.part.le_iff_le]
  exact e.symm_apply_le

theorem extend_unique (e : P ≃o Q) (f : K ≃o L) (h : ∀ p, f (b.part p) = c.part (e p)) :
    f = b.extend c e := by
  apply OrderIso.ext
  funext x
  apply c.ideals.injective
  refine Subtype.ext (Set.ext fun q => ?_)
  rw [b.extend_mem,c.mem,← f.le_iff_le (x := b.part (e.symm q)),h,e.apply_symm_apply]

def Respects (f : K ≃o L) := ∀ x, x ∈ Set.range b.part ↔ f x ∈ Set.range c.part

def restrict (f : K ≃o L) (h : b.Respects c f) : P ≃o Q := by
  choose g k using fun p => (h _).mp (Set.mem_range_self p)
  have a (p r) : g p ≤ g r ↔ p ≤ r := by
    rw [← c.part.le_iff_le,k,k,f.le_iff_le,b.part.le_iff_le]
  apply OrderIso.ofSurjective (OrderEmbedding.ofMapLEIff g a)
  intro q
  obtain ⟨x,m⟩ := f.surjective (c.part q)
  obtain ⟨p,rfl⟩ := (h x).mpr (m.symm ▸ Set.mem_range_self q)
  exact ⟨p,c.part.injective ((k p).trans m)⟩

theorem restrict_part (f : K ≃o L) (h : b.Respects c f) (p : P) :
    c.part (b.restrict c f h p) = f (b.part p) :=
  ((h _).mp (Set.mem_range_self p)).choose_spec

def isoEquiv (r : ∀ f, b.Respects c f) : (P ≃o Q) ≃ (K ≃o L) where
  toFun := b.extend c
  invFun f := b.restrict c f (r f)
  left_inv e := by
    apply OrderIso.ext
    funext p
    apply c.part.injective
    rw [restrict_part,extend_part]
  right_inv f := (b.extend_unique c _ f (fun p => (b.restrict_part c f _ p).symm)).symm

end TracePresentation
end Order
end
