/-
Copyright (c) 2026 LocaleLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LocaleLean contributors
-/
import LocaleLean.Integration.IncrementLaw

/-! # Which zero-increment orders are themselves null orders?

If the ordinary price is modular on the interval, relative countability
of the bottom is necessary and sufficient. The presentation may be taken
fitted when the original one is fitted. Its law prices every region by
the numerical increment, even for an unbounded original law.
-/

open Order SigmaCompleteLattice SigmaSublocale
open scoped ENNReal
noncomputable section
namespace SigmaValuation
universe u
variable {X : Type u} {Y : Type*} [SigmaFrame X] [SigmaFrame Y] {μ : SigmaValuation X}
  {A B : SigmaSublocale X} {b : X →σ Y}
local notation "L" => SigmaSublocale X
local notation "K" => SigmaSublocale Y

/-- Restrict any interval isomorphism that identifies the zero increments. -/
def restrictSamePrice {ν : SigmaValuation Y} (e : Set.Icc A B ≃o K)
    (p : ∀ x, ν.outerSub (e x) = 0 ↔ μ.outerSub x.val = μ.outerSub A) :
    μ.samePrice A B ≃o ↥ν.nullPieces := by
  let g : μ.samePrice A B → ν.nullPieces :=
    fun z => ⟨e ⟨_,z.property.1⟩,(p _).mpr z.property.2⟩
  have k (x y) : g x ≤ g y ↔ x ≤ y := e.le_iff_le
  apply OrderIso.ofSurjective (OrderEmbedding.ofMapLEIff g k)
  intro t
  obtain ⟨x,h⟩ := e.surjective t.val
  exact ⟨⟨_,x.property,(p x).mp (h.symm ▸ t.property : ν.outerSub (e x) = 0)⟩,
    Subtype.ext h⟩

def ModularInterval.nulls (h : μ.ModularInterval A B) (l : A ≤ B)
    (k : IntervalComparison A B (pullback b)) (o : Function.Surjective (pullback b)) :
    μ.samePrice A B ≃o ↥(h.law l k o).nullPieces := by
  apply restrictSamePrice (k.iso l o)
  intro x
  rw [k.iso_apply,h.law_price,tsub_eq_zero_iff_le]
  exact ⟨fun m => le_antisymm m (μ.outerSub_mono x.property.1),Eq.le⟩

theorem ModularInterval.nulls_apply (h : μ.ModularInterval A B) (l : A ≤ B)
    (k : IntervalComparison A B (pullback b)) (o : Function.Surjective (pullback b))
    (z : μ.samePrice A B) :
    (h.nulls l k o z).val = pullback b z.val := rfl

theorem nulls_representable (h : μ.ModularInterval A B) :
    (∃ (Y : Type u) (_ : SigmaFrame Y) (ν : SigmaValuation Y),
      Nonempty (μ.samePrice A B ≃o ↥ν.nullPieces)) ↔ RelativeTests A B := by
  constructor
  · rintro ⟨_,_,_,⟨e⟩⟩
    exact μ.samePrice_nulls_necessary e
  intro t
  obtain ⟨Y,_,b,k,o⟩ := interval_presentation t
  exact ⟨_,_,_,⟨h.nulls t.le k o⟩⟩

theorem nulls_representable_fitted (μ : SigmaValuation X) (f : IsFitted X) :
    (∃ (Y : Type u) (_ : SigmaFrame Y) (ν : SigmaValuation Y),
      IsFitted Y ∧ Nonempty (μ.samePrice A B ≃o ↥ν.nullPieces)) ↔
      ∃ G, IsGDelta G ∧ A = B ⊓ G := by
  rw [← relative_iff_gdelta f]
  constructor
  · rintro ⟨_,_,_,_,⟨e⟩⟩
    exact μ.samePrice_nulls_necessary e
  intro t
  obtain ⟨Y,_,b,k,o,g,_,_⟩ := interval_logic t
  have h := (μ.approximate_of_fitted f).interval A B
  exact ⟨_,_,_,g f,⟨h.nulls t.le k o⟩⟩

theorem exact_representable_fitted (μ : SigmaValuation X) (f : IsFitted X) :
    (∃ (Y : Type u) (_ : SigmaFrame Y) (ν : SigmaValuation Y),
      IsFitted Y ∧ Nonempty (μ.relativeExact A B ≃o ↥ν.exactPieces)) ↔
      ∃ G, IsGDelta G ∧ A = B ⊓ G := by
  rw [← μ.nulls_representable_fitted f]
  constructor
  · rintro ⟨Y,i,ν,g,⟨e⟩⟩
    exact ⟨Y,i,ν,g,⟨(μ.samePrice_basis A B).extend (ν.exactBasis g) e⟩⟩
  rintro ⟨Y,i,ν,g,⟨e⟩⟩
  exact ⟨Y,i,ν,g,⟨(μ.samePrice_basis A B).restrict (ν.exactBasis g) e⟩⟩

end SigmaValuation
end
