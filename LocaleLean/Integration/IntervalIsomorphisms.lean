/-
Copyright (c) 2026 LocaleLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LocaleLean contributors
-/
import LocaleLean.Integration.IntervalZeros
import LocaleLean.Integration.TracePresentation

/-! # The same isomorphisms at all three orders

Preservation of the zero increments holds under faithfulness, fittedness
and finiteness. When the two full lattices are presented by null traces,
this yields a bijection of the isomorphisms between arbitrary intervals
with those between the corresponding two orders of relative nulls.
-/

open Order SigmaSublocale
noncomputable section
namespace SigmaValuation
variable {X Y : Type*} [SigmaFrame X] [SigmaFrame Y] {A B : SigmaSublocale X}
  {C D : SigmaSublocale Y} (μ : SigmaValuation X) (ν : SigmaValuation Y)

def relativeTrace (l : A ≤ B)
    (e : SigmaSublocale X ≃o BoundedJoinIdeal μ.nullPieces)
    (r : ∀ z x, x ∈ (e z).val ↔ x.val ≤ z) :
    TracePresentation (Set.Icc A B) (μ.samePrice A B) where
  part := OrderEmbedding.ofMapLEIff (fun z => ⟨_,z.property.1⟩) fun _ _ => Iff.rfl
  ideals := μ.samePriceIdeals l e r
  mem := μ.mem_samePriceIdeals l e r

theorem relativeTrace_range (l : A ≤ B)
    (e : SigmaSublocale X ≃o BoundedJoinIdeal μ.nullPieces)
    (r : ∀ z x, x ∈ (e z).val ↔ x.val ≤ z) (x : Set.Icc A B) :
    x ∈ Set.range (μ.relativeTrace l e r).part ↔ x.val ∈ μ.samePrice A B := by
  refine ⟨?_,fun a => ⟨⟨_,a⟩,rfl⟩⟩
  rintro ⟨p,rfl⟩
  exact p.property

variable [μ.IsFiniteValuation] [ν.IsFiniteValuation]
  (x : IsFitted X) (y : IsFitted Y) (f : Random.IsFaithful μ) (g : Random.IsFaithful ν)

include x y f g in
theorem samePrice_map (s : Set.Icc A B ≃o Set.Icc C D) (z : Set.Icc A B) :
    z.val ∈ μ.samePrice A B ↔ (s z).val ∈ ν.samePrice C D := by
  have : Fact (C ≤ D) := ⟨(s z).property.1.trans (s z).property.2⟩
  exact (μ.samePrice_commonNull s x f z).trans
    (ν.samePrice_commonNull (OrderIso.refl _) y g (s z)).symm

variable (l : A ≤ B) (k : C ≤ D)
  (e : SigmaSublocale X ≃o BoundedJoinIdeal μ.nullPieces)
  (r : ∀ z a, a ∈ (e z).val ↔ a.val ≤ z)
  (i : SigmaSublocale Y ≃o BoundedJoinIdeal ν.nullPieces)
  (t : ∀ z a, a ∈ (i z).val ↔ a.val ≤ z)

def relativeIsoEquiv :
    (μ.samePrice A B ≃o ↥(ν.samePrice C D)) ≃ (Set.Icc A B ≃o Set.Icc C D) :=
  (μ.relativeTrace l e r).isoEquiv (ν.relativeTrace k i t) (by
    intro s z
    rw [relativeTrace_range,relativeTrace_range]
    exact μ.samePrice_map ν x y f g s z)

def relativeExactIsoEquiv :
    (μ.relativeExact A B ≃o ↥(ν.relativeExact C D)) ≃ (Set.Icc A B ≃o Set.Icc C D) :=
  ((μ.samePrice_basis A B).isoEquiv (ν.samePrice_basis C D)).trans
    (μ.relativeIsoEquiv ν x y f g l k e r i t)

theorem relativeIsoEquiv_apply (s : μ.samePrice A B ≃o ↥(ν.samePrice C D))
    (p : μ.samePrice A B) :
    (μ.relativeIsoEquiv ν x y f g l k e r i t s ⟨_,p.property.1⟩).val = (s p).val :=
  congrArg Subtype.val ((μ.relativeTrace l e r).extend_part (ν.relativeTrace k i t) s p)

theorem relativeExactIsoEquiv_apply (s : μ.relativeExact A B ≃o ↥(ν.relativeExact C D))
    (q : μ.relativeExact A B) :
    (μ.relativeExactIsoEquiv ν x y f g l k e r i t s ⟨_,q.val.property.1⟩).val =
      (s q).val.val := by
  let p := (μ.samePrice_basis A B).extend (ν.samePrice_basis C D) s
  exact (μ.relativeIsoEquiv_apply ν x y f g l k e r i t p q.val).trans
    (congrArg Subtype.val ((μ.samePrice_basis A B).extend_apply (ν.samePrice_basis C D) s q))

end SigmaValuation
end
