/-
Copyright (c) 2026 LocaleLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LocaleLean contributors
-/
import LocaleLean.Integration.LiftFromQuotient

/-! # Rigidity for upper intervals

The isomorphisms of the two upper intervals correspond precisely
to isomorphisms of the ambient lattices carrying one mark to the other.
-/

open LocaleLean.Integration
noncomputable section
namespace Order.IntervalWitness
variable {L M : Type*} [Coframe L] [Coframe M] {A : L} {B : M}
  (r : IsRare A) (k : NoBoundary A) (b : ComplementedBasis L)
  (a : CountableMeetsAt (⊥ : L)) (s : PartitionSound L)
  (u : IsRare B) (v : NoBoundary B) (d : ComplementedBasis M)
  (h : CountableMeetsAt (⊥ : M)) (w : PartitionSound M)

def restrictUpper (f : {e : L ≃o M // e A = B}) : Set.Icc A ⊤ ≃o Set.Icc B ⊤ :=
  (f.val.Icc A ⊤).trans (Set.orderIsoOfEq _ _ (by rw [f.property,f.val.map_top]))

theorem restrictUpper_apply (f : {e : L ≃o M // e A = B}) (z : Set.Icc A ⊤) :
    (restrictUpper f z).val = f.val z.val := rfl

variable (e : Set.Icc A ⊤ ≃o Set.Icc B ⊤)

theorem upper_mark (f : L ≃o M) (j : ∀ x : Set.Icc A ⊤, f x.val = (e x).val) :
    f A = B := by
  apply le_antisymm
  · obtain ⟨x,t⟩ := e.surjective ⟨B,le_rfl,le_top⟩
    exact (f.monotone x.property.1).trans ((j x).le.trans (congrArg Subtype.val t).le)
  exact (e (⟨A,le_rfl,le_top⟩ : Set.Icc A ⊤)).property.1.trans (j _).ge

theorem upper_fixed (f : L ≃o M) :
    (∀ x, intervalProjection (le_top (a := B)) (f x) =
      e (intervalProjection (le_top (a := A)) x)) ↔
    ∀ x : Set.Icc A ⊤, f x.val = (e x).val := by
  let g := OrderIso.refl (Set.Icc B ⊤)
  have : Fact (B ≤ ⊤) := ⟨le_top⟩
  constructor
  · intro j
    have iff (x) : f x ≤ B ↔ x ≤ A :=
      (upper_kill g _).symm.trans (by
        change intervalProjection le_top (f x) = ⊥ ↔ _
        rw [j]
        exact upper_kill e _)
    have l : B ≤ f A := by
      apply f.symm_apply_le.mp
      exact (iff _).mp (f.apply_symm_apply B).le
    intro x
    have y := j x.val
    rw [intervalProjection_fixed] at y
    let t : Set.Icc B ⊤ := ⟨f x.val,l.trans (f.monotone x.property.1),le_top⟩
    have a : intervalProjection (le_top (a := B)) (f x.val) = t :=
      intervalProjection_fixed le_top t
    exact congrArg Subtype.val (a.symm.trans y)
  intro j x
  apply Subtype.ext
  rw [← j]
  change B ⊔ f x ⊓ ⊤ = f (A ⊔ x ⊓ ⊤)
  rw [inf_top_eq,inf_top_eq,f.map_sup,upper_mark e f j]

include r k b a s u v d h w in
theorem unique_extension : ∃! f : L ≃o M, ∀ x : Set.Icc A ⊤, f x.val = (e x).val := by
  have : Fact (B ≤ ⊤) := ⟨le_top⟩
  let j := OrderIso.refl (Set.Icc B ⊤)
  exact (existsUnique_congr (upper_fixed e)).mp
    ((coframe le_top e).unique_above (onto le_top e) (upper_support e r)
      (upper_boundaries e k) b a s (coframe le_top j) (onto le_top j) (upper_support j u)
      (upper_boundaries j v) d h w)

def extension : (Set.Icc A ⊤ ≃o Set.Icc B ⊤) ≃ {f : L ≃o M // f A = B} where
  toFun e := ⟨(unique_extension r k b a s u v d h w e).choose,
    upper_mark e _ (unique_extension r k b a s u v d h w e).choose_spec.1⟩
  invFun f := restrictUpper f
  left_inv e := by
    apply OrderIso.ext
    funext z
    exact Subtype.ext ((unique_extension r k b a s u v d h w e).choose_spec.1 z)
  right_inv f := Subtype.ext
    (((unique_extension r k b a s u v d h w (restrictUpper f)).choose_spec.2 f.val
      (fun _ => rfl)).symm)

theorem extension_apply (x : Set.Icc A ⊤) :
    (extension r k b a s u v d h w e).val x.val = (e x).val :=
  (unique_extension r k b a s u v d h w e).choose_spec.1 x

end Order.IntervalWitness
end
