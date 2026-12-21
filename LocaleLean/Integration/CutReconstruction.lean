/-
Copyright (c) 2026 LocaleLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LocaleLean contributors
-/
import LocaleLean.Integration.CutBasis

/-! # Recovering a coframe from the bare order of local cuts -/

open Order LocaleLean.Integration
noncomputable section
namespace Order
variable {L M : Type*} [Coframe L] [Coframe M]
namespace CutBasis
variable (B : CutBasis L) (C : CutBasis M) (s : PartitionSound L) (t : PartitionSound M)

def trace (x : L) : PartitionIdeal B.Cuts := by
  refine ⟨{c | x ≤ (B.val c).compl},?_,le_top,?_⟩
  · intro c d e q
    exact avoided_lower x (B.val_le.mpr e) q
  intro f a k m
  exact (s (B.partition.mpr k) x).mpr m

def region (I : PartitionIdeal B.Cuts) := ⨅ c : I.val, (B.val c.val).compl

theorem le_region (I : PartitionIdeal B.Cuts) (x : L) :
    x ≤ B.region I ↔ ∀ c ∈ I.val, x ≤ (B.val c).compl :=
  ⟨fun l c h => l.trans (iInf_le _ (⟨c,h⟩ : I.val)),fun l => le_iInf fun c => l _ c.property⟩

theorem region_trace (x : L) : B.region (B.trace s x) = x := by
  refine le_antisymm (B.test _ _ ?_) ((B.le_region _ _).mpr fun _ k => k)
  exact fun c d h => (B.le_region _ _).mp le_rfl (⟨c,d⟩ : B.Cuts) h

open PartitionSum

theorem region_le (I : PartitionIdeal B.Cuts) (a : B.Cuts) :
    B.region I ≤ (B.val a).compl ↔ a ∈ I.val := by
  refine ⟨fun h => ?_,(B.le_region _ _).mp le_rfl _⟩
  have : Nonempty I.val := ⟨⟨_,I.property.2.1⟩⟩
  obtain ⟨z,k⟩ := select_refine (fun c : I.val => B.val c.val) (B.small _ (B.member a)) h
  let u (n : ℕ) := B.val (z n).val
  let f : ℕ → B.Cuts := fun n => ⟨refineSeq u (B.val a) n,
    B.lower (refine_le _ _ _) (B.member (z n).val)⟩
  exact I.property.2.2 f a (B.partition.mp (k.partition (refine_pair _ _)))
    (fun n => I.property.1 (B.val_le.mp (refine_le u (B.val a) n)) (z n).property)

theorem trace_region (I : PartitionIdeal B.Cuts) : B.trace s (B.region I) = I :=
  Subtype.ext (Set.ext (B.region_le I))

def recover : L ≃o (PartitionIdeal B.Cuts)ᵒᵈ where
  toFun x := OrderDual.toDual (B.trace s x)
  invFun I := B.region (OrderDual.ofDual I)
  left_inv := B.region_trace s
  right_inv I := congrArg OrderDual.toDual (B.trace_region s (OrderDual.ofDual I))
  map_rel_iff' := by
    intro x y
    change (B.trace s y).val ⊆ (B.trace s x).val ↔ x ≤ y
    refine ⟨fun h => B.test _ _ ?_,fun l c z => l.trans z⟩
    intro c m l
    exact h (a := (⟨c,m⟩ : B.Cuts)) l

end CutBasis
end Order
end
