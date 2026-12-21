/-
Copyright (c) 2026 LocaleLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LocaleLean contributors
-/
import LocaleLean.Integration.ExtensionCriterion

/-! # Which isomorphisms of upper intervals are restrictions?

Mark in an upper interval the projections of ambient complemented
elements. An isomorphism that preserves the marks in both directions
extends uniquely to an ambient isomorphism. One-way preservation
gives the coframe extension test for bases with no exact subpart.
-/

open Order LocaleLean.Integration
noncomputable section
namespace Order.IntervalWitness
variable {L M : Type*} [Coframe L] [Coframe M] {A : L} {B : M}
  (e : Set.Icc A ⊤ ≃o Set.Icc B ⊤)
  (r : IsRare B) (k : NoBoundary B) (b : ComplementedBasis L)
  (a : CountableMeetsAt (⊥ : L)) (s : PartitionSound M)

include r b a s in
theorem lift_iff_image :
    (∃! F, Lifts e F) ↔ e '' marked A ⊆ marked B :=
  (lift_iff_marked e r b a s).trans Set.mapsTo_iff_image_subset

variable (d : ComplementedBasis M) (j : CountableMeetsAt (⊥ : M)) (w : PartitionSound L)
  (v : IsRare A)

include v r b a s d j w in
theorem marked_iff_isomorphism :
    e '' marked A = marked B ↔ ∃! f : L ≃o M, ∀ x : Set.Icc A ⊤, f x.val = (e x).val := by
  constructor
  · intro t
    have h : e.symm '' marked B = marked A := by rw [← t,Set.image_image]; simp
    obtain ⟨F,p,_⟩ := (lift_iff_image e r b a s).mpr t.le
    obtain ⟨G,q,_⟩ := (lift_iff_image e.symm v d j w).mpr h.le
    have k : Function.LeftInverse F G := q.left_inverse (e := e.symm) p r d
    let f : L ≃o M :=
      { toFun := F
        invFun := G
        left_inv := p.left_inverse q v b
        right_inv := k
        map_rel_iff' := by
          intro x y
          refine ⟨fun l => ?_,fun l => p.1.mono l⟩
          have i : G (F x) ≤ G (F y) := q.1.mono l
          rwa [p.left_inverse q v b _,p.left_inverse q v b _] at i }
    refine ⟨f,(upper_fixed e f).mp p.2,fun g m => ?_⟩
    exact OrderIso.ext (unique_map e r b (lifts_of_agreement e (IsCoframeMap.of_iso g) m) p)
  rintro ⟨f,t,_⟩
  have k := (upper_fixed e f).mpr t
  ext y
  constructor
  · rintro ⟨_,⟨c,rfl⟩,rfl⟩
    exact ⟨(IsCoframeMap.of_iso f).clopens c,k c.elt⟩
  rintro ⟨c,rfl⟩
  refine ⟨_,Set.mem_range_self ((IsCoframeMap.of_iso f.symm).clopens c),?_⟩
  exact (k (f.symm c.elt)).symm.trans
    (congrArg (intervalProjection le_top) (f.apply_symm_apply c.elt))

end Order.IntervalWitness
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

theorem marked_criterion (v : p T = 0) (h : T.NoGDeltaPart) (e : Set.Icc U ⊤ ≃o Set.Icc T ⊤) :
    (∃! F, Extends e F) ↔ e '' marked U ⊆ marked T :=
  (existsUnique_congr fun _ => extension_iff h e).trans (lift_iff_image e
    ((Random.null_iff_rare μ fit faith _).mp v) (basis_regions X) countableMeets_bot
    (hitTests_regions basis).sound)

theorem marked_exact (z : p U = 0) (v : p T = 0) (h : T.NoGDeltaPart)
    (i : Q U ≃o ↥(Q T)) :
    (∃! F, ExtendsExact i F) ↔ (exactIso z v i) '' marked U ⊆ marked T :=
  (existsUnique_congr fun _ => extends_exact z v i).trans (marked_criterion v h _)

theorem marked_null (z : p U = 0) (v : p T = 0) (h : T.NoGDeltaPart)
    (i : P U ≃o ↥(P T)) :
    (∃! F, ExtendsNull i F) ↔ (nullIso z v i) '' marked U ⊆ marked T :=
  (existsUnique_congr fun _ => extends_null z v i).trans (marked_criterion v h _)

theorem proj_price (z : p U = 0) (x : L) :
    p (intervalProjection (le_top (a := U)) x).val = p x := by
  simp only [intervalProjection,inf_top_eq]
  exact le_antisymm (((μ).outerSub_sup_le_add U x).trans (by rw [z,zero_add]))
    ((μ).outerSub_mono le_sup_right)

theorem preserves_price {F : L → L} (z : p U = 0) (v : p T = 0)
    {e : Set.Icc U ⊤ ≃o Set.Icc T ⊤} (h : Lifts e F) :
    (∀ x, p (F x) = p x) ↔ Priced e := by
  constructor
  · intro k x
    have l := h.2 x.val
    rw [intervalProjection_fixed] at l
    rw [← l,proj_price v,k]
  intro k x
  exact (proj_price v _).symm.trans
    ((congrArg (fun t : Set.Icc T ⊤ => p t.val) (h.2 x)).trans
      ((k _).trans (proj_price z _)))

end Separation
end CantorSpace.NullPieces
end
