/-
Copyright (c) 2026 LocaleLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LocaleLean contributors
-/
import LocaleLean.Integration.MaximalCuts
import LocaleLean.Integration.RelativeRarity

/-! # The order of internally rare parts above a residual part

If the disjoint relative cuts join to the top of their interval,
rarity is coordinatewise on the product. This holds even though the
ambient intersection operation need not distribute over this join.
-/

open Order LocaleLean.Integration
noncomputable section
namespace Order
variable {L M : Type*} [Coframe L] [Coframe M] {A B : L} {F : L → M}
variable {ι τ : Type*} {Y : L}
namespace CutFamily
variable (f : CutFamily Y ι)
variable (b : ComplementedBasis L) (r : RareAt Y f.rest)
local notation "I" => Set.Icc (CutFamily.rest f) Y

include b r in
theorem rare_coordinates (x : L) :
    RareAt Y x ↔ ∀ i, RareAt (f.piece i) (x ⊓ (f.test i).elt) := by
  refine ⟨fun t i => (t.cut b ⟨_,(f.test i).isCompl'⟩).down inf_le_left,?_⟩
  intro t v h
  rw [← f.cover_iff.mp r]
  apply iSup_le
  intro i
  apply t i
  exact (inf_le_inf_right (f.test i).elt h).trans (by
    rw [inf_sup_right]
    exact sup_le_sup le_rfl inf_le_left)

def rareProduct (b : ComplementedBasis L) (r : RareAt Y f.rest) :
    {x : I // RareAt Y x.val} ≃o (∀ i, ↥(rareParts (f.piece i))) := by
  let z (x : {x : I // RareAt Y x.val}) (i : ι) : rareParts (f.piece i) :=
    ⟨_,(f.project x.val i).property,(f.rare_coordinates b r _).mp x.property i⟩
  let e : {x : I // RareAt Y x.val} ↪o (∀ i, ↥(rareParts (f.piece i))) :=
    OrderEmbedding.ofMapLEIff z fun x y => f.compare x.val y.val
  apply OrderIso.ofSurjective e
  intro v
  let u (i) : Set.Iic (f.piece i) := ⟨_,(v i).property.1⟩
  have k (i) : (f.project (f.assemble u) i).val = (v i).val :=
    congrArg Subtype.val (congrFun (f.select u) i)
  have h : RareAt Y (f.assemble u).val := by
    apply (f.rare_coordinates b r _).mpr
    intro i
    exact (v i).property.2.down (k i).le
  exact ⟨⟨_,h⟩,funext fun i => Subtype.ext (k i)⟩

/-- Choosing either zero or a fixed nonzero part independently. -/
def choices (v : ∀ i, ↥(rareParts (f.piece i))) (n : ∀ i, (v i).val ≠ ⊥) :
    Set ι ↪o (∀ i, ↥(rareParts (f.piece i))) := by
  classical
  let z (i) : rareParts (f.piece i) := ⟨_,rareParts_bot _⟩
  let F (s : Set ι) (i : ι) := if i ∈ s then v i else z i
  apply OrderEmbedding.ofMapLEIff F
  intro s t
  refine ⟨fun h i p => ?_,fun l i => ?_⟩
  · by_contra m
    have a := h i
    rw [show F s i = v i from ite_eq_left p,show F t i = z i from ite_eq_right m] at a
    exact n i (bot_unique a)
  by_cases p : i ∈ s
  · simp only [F,ite_eq_left p,ite_eq_left (l p),le_refl]
  rw [show F s i = z i from ite_eq_right p]
  exact (bot_le : (⊥ : L) ≤ (F t i).val)

end CutFamily
end Order
end
