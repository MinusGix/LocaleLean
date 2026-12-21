/-
Copyright (c) 2026 LocaleLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LocaleLean contributors
-/
import LocaleLean.Integration.CountableCofinality

/-! # An intrinsic witness for maximal coinitial type

Countably directed orders achieving the upper Tukey bound admit an
indexed family such that each individual test refines at most countably
many of its members. Disjoint cuts give such a family geometrically.
-/

open Cardinal
universe u
noncomputable section
namespace Order
variable {P : Type u} [PartialOrder P] {ι : Type u} {κ : Cardinal.{u}}

theorem CountableLowerBounds.witnesses (h : CountableLowerBounds P) :
    Nonempty (TukeyPair (CountableSubsets ι) Pᵒᵈ) ↔
      ∃ f : ι → P, ∀ x : P, {i | x ≤ f i}.Countable := by
  constructor
  · rintro ⟨q⟩
    let t (i : ι) : CountableSubsets ι := ⟨_,Set.countable_singleton i⟩
    refine ⟨fun i => (q.forward (t i)).ofDual,fun x =>
      (q.backward (OrderDual.toDual x)).property.mono fun i l => ?_⟩
    exact q.bounds (t i) (OrderDual.toDual x) l (Set.mem_singleton i)
  rintro ⟨f,w⟩
  choose x p using fun s : CountableSubsets ι => h _ (s.property.image f)
  exact ⟨⟨fun s => OrderDual.toDual (x s),fun y => ⟨_,w y.ofDual⟩,fun s y k i m =>
    show y.ofDual ≤ f i from le_trans k (p s (Set.mem_image_of_mem _ m))⟩⟩

end Order
end

open Order Cardinal SigmaSublocale
noncomputable section
namespace Order.CutFamily
variable {X : Type u} [SigmaFrame X] {Y Z : SigmaSublocale X} {ι : Type u}
  (f : CutFamily Y ι)
local notation "L" => SigmaSublocale X
variable (fit : IsFitted X) {μ : SigmaValuation X} (z : μ.outerSub Z = 0)
local notation "Q" => (Set.Elem (SigmaValuation.exactAbove μ Z))ᵒᵈ
local notation "W" => CountableSubsets ι

include fit z

theorem lower_type (l : f.rest ≤ Z) (m : ∀ i, ¬ f.piece i ≤ Z) :
    Nonempty (TukeyPair W Q) := by
  obtain ⟨x,e,d⟩ := (μ.exactBasis fit).above ⟨Z,z⟩
  have a (i : ι) : ∃ u, Z ≤ openSub u ∧ ¬ f.piece i ≤ openSub u := by
    by_contra! h
    exact m i (fit _ _ h)
  choose u h k using a
  let t (i : ι) : μ.exactAbove Z :=
    ⟨⟨⟨x.val ⊓ openSub (u i),μ.nullPieces_lower inf_le_left x.property⟩,
      IsGDelta.cut fit e ⟨_,openSub_isCompl_closedSub _⟩⟩,le_inf d (h i)⟩
  refine (μ.exact_lower fit z).witnesses.mpr ⟨t,?_⟩
  intro q
  apply (f.countable_missed q.val.property (l.trans q.property)).mono
  intro i b p
  exact k i (p.trans ((show q.val.val.val ≤ x.val ⊓ openSub (u i) from b).trans inf_le_right))

theorem max_cofinality (l : f.rest ≤ Z) (m : ∀ i, ¬ f.piece i ≤ Z)
    (a : ℵ₀ ≤ #ι) (c : MeetBound (#ι) Z) :
    Order.cof Q = Order.cof W :=
  le_antisymm (μ.exact_upper_type fit z a c).some.cof_le
    (f.lower_type fit z l m).some.cof_le

end Order.CutFamily
end
