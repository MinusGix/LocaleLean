/-
Copyright (c) 2026 LocaleLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LocaleLean contributors
-/
import LocaleLean.Integration.ManyDecisionOrders
import LocaleLean.Integration.BoundaryTwins

/-! # Maximally many upper orders even below a fixed nonzero boundary -/

open Order
noncomputable section
namespace Order.ComplementedOrder
variable {M N : Type*} [CompleteLattice M] [CompleteLattice N]

def congr (e : M ≃o N) : ComplementedOrder M ≃o ComplementedOrder N where
  toFun a := ⟨e a.val,by obtain ⟨_,c⟩ := a.property; exact ⟨_,e.isCompl_iff.mp c⟩⟩
  invFun a := ⟨e.symm a.val,by obtain ⟨_,c⟩ := a.property; exact ⟨_,e.symm.isCompl_iff.mp c⟩⟩
  left_inv a := Subtype.ext (e.symm_apply_apply a.val)
  right_inv a := Subtype.ext (e.apply_symm_apply a.val)
  map_rel_iff' := e.le_iff_le

end Order.ComplementedOrder
end

open scoped ENNReal
open Order SigmaValuation SigmaSublocale LocaleLean.Integration
noncomputable section
namespace CantorSpace.NullPieces
open NoAlarm
local notation "X" => RandomOpens
local notation "L" => SigmaSublocale RandomOpens
local notation "μ" => randomValuation
local notation "p" => randomValuation.outerSub
namespace Separation
variable {R S T U V : SigmaSublocale RandomOpens}
open IntervalWitness UpperRecovery
local notation "P" => randomValuation.nullAbove
local notation "Q" => randomValuation.exactAbove
local notation "faith" => randomValuation_faithful
local notation "fit" => random_fitted
local notation "gen" => random_clopen_cover
local notation "basis" => random_basis
open Quotients
namespace Spectra

local notation "RealCode" => Set ℕ
local notation "Tags" => Set (Set ℕ)
local notation "C" => (fun A : L => ComplementedOrder (Set.Icc A ⊤))

/-- Simultaneous distinctions, including the exterior complemented orders
and the orders of exact supersets without the ambient null poset. -/
structure Different (S T : L) : Prop where
  choices : ¬ Nonempty (C S ≃o C T)
  upper : ¬ Nonempty (Set.Icc S ⊤ ≃o Set.Icc T ⊤)
  nulls : ¬ Nonempty (P S ≃o ↥(P T))
  exacts : ¬ Nonempty (Q S ≃o ↥(Q T))
  exterior : ¬ Nonempty (↥(avoided S) ≃o ↥(avoided T))

theorem different (m : S.NoGDeltaPart) (n : T.NoGDeltaPart)
    (d : ¬ Nonempty (C S ≃o C T)) : Different S T := by
  have a : ¬ Nonempty (Set.Icc S ⊤ ≃o Set.Icc T ⊤) :=
    fun ⟨e⟩ => d ⟨ComplementedOrder.congr e⟩
  have v := m.null faith fit
  have w := n.null faith fit
  have x : ¬ Nonempty (Q S ≃o ↥(Q T)) := fun ⟨e⟩ => a ⟨exactIso v w e⟩
  exact ⟨d,a,fun ⟨e⟩ => a ⟨nullIso v w e⟩,x,fun ⟨e⟩ => x ⟨(outsideExact m n).symm e⟩⟩

structure Examples (B : L) (W : Tags → L) : Prop where
  below : ∀ i, W i ≤ B
  nonempty : ∀ i, W i ≠ ⊥
  zero : ∀ i, p (W i) = 0
  noTests : ∀ i, (W i).NoGDeltaPart
  noCopy : ∀ i, ¬ Nonempty (ComplementedOrder L ≃o C (W i))
  noBinary : ∀ i, ¬ ∃ A ∈ withoutMeets Bool L, Nonempty (Set.Icc A ⊤ ≃o Set.Icc (W i) ⊤)
  distinct : ∀ i j, i ≠ j → Different (W i) (W j)

theorem examples (r : ￢￢R = R) (n : R ⊓ ￢R ≠ ⊥) :
    ∃ W, Examples (R ⊓ ￢R) W := by
  obtain ⟨W,h,k⟩ := below_boundary r n
  have m (i) := (boundary_no_tests r).mono (h i).1
  have a (i) : ¬ ∃ A ∈ withoutMeets Bool L, Nonempty (Set.Icc A ⊤ ≃o Set.Icc (W i) ⊤) :=
    fun v => (h i).2 ((interval_recognition le_top (OrderIso.refl _)).mp v)
  refine ⟨W,fun i => (h i).1,fun i e => ?_,fun i => (m i).null faith fit,m,
    fun i => (h i).2,a,fun i j d => different (m i) (m j) (k _ _ d)⟩
  exact a i ⟨_,e.symm ▸ withoutMeets_bot Bool _,⟨OrderIso.refl _⟩⟩

theorem exists_examples : ∃ R W, ￢￢R = R ∧ Examples (R ⊓ ￢R) W := by
  obtain ⟨R,r,n⟩ := exists_boundary
  obtain ⟨W,h⟩ := examples r n
  exact ⟨_,_,r,h⟩

end Spectra
end Separation
end CantorSpace.NullPieces
end
