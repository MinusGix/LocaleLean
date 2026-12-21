/-
Copyright (c) 2026 LocaleLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LocaleLean contributors
-/
import LocaleLean.Integration.MaximalTestSize

/-! # All infinite test sizes below an exact null region

The examples have an exact surviving part. At the continuum the same
test size and coinitial type also occur without any nonzero exact part.
-/

open Cardinal Order SigmaCompleteLattice SigmaValuation SigmaSublocale LocaleLean.Integration
noncomputable section
namespace SigmaValuation.RegularAvoidance
variable {X : Type} [SigmaFrame X]
  (g : ClopenGenerated X) (b : SigmaFrame.HasCountableBasis X)
  {Y K : SigmaSublocale X} {A : SigmaSublocale X}
local notation "L" => SigmaSublocale X
variable {ι : Type} {μ : SigmaValuation X} [μ.IsFiniteValuation] (m : Random.IsFaithful μ)
  (y : Y.IsGDelta) (z : μ.outerSub Y = 0) (n : Y ≠ ⊥)

theorem omit_one (k : #ι ≤ 𝔠) :
    ∃ e : ι ↪ Set ℕ, ∀ i, (∅ : Set ℕ) ≠ e i := by
  have w := mk_compl_of_infinite {(∅ : Set ℕ)} (by
    rw [mk_singleton]
    exact one_lt_aleph0.trans_le (aleph0_le_mk _))
  obtain ⟨e⟩ := (Cardinal.le_def _ _).mp (k.trans_eq (w.trans mk_set_nat).symm)
  exact ⟨e.trans (Function.Embedding.subtype _),fun i a => (e i).property a.symm⟩

include g b m y z n

theorem realize_size [Nonempty ι] (k : #ι ≤ 𝔠) :
    ∃ f : CutFamily Y ι,
      ⊥ < f.rest ∧ f.rest < Y ∧ μ.outerSub f.rest = 0 ∧ ¬ f.rest.NoGDeltaPart ∧
      (∀ κ : Cardinal, ℵ₀ ≤ κ → (IntervalBound κ f.rest Y ↔ #ι ≤ κ)) ∧
      (∀ κ : Cardinal, ℵ₀ ≤ κ → (OpenTests κ f.rest ↔ #ι ≤ κ)) ∧
      (∀ κ : Cardinal, ℵ₀ ≤ κ → (SigmaGenBound κ ↥(μ.exactAbove f.rest) ↔ #ι ≤ κ)) ∧
      Order.cof (↥(μ.exactAbove f.rest))ᵒᵈ = Order.cof (CountableSubsets ι) := by
  have fit := Conditioning.fitted_of_clopens g
  have r := (Random.null_iff_rare μ fit m Y).mp z
  obtain ⟨c,_,_,_,_,_⟩ := above g b (of_exact y) r n bot_le (rareParts_bot Y).2
  obtain ⟨e,u⟩ := omit_one k
  let f := c.reindex e
  have l : c.piece ∅ ≤ f.rest :=
    le_inf inf_le_left (_root_.le_iInf fun i => c.pieces _ _ (u i))
  have v := μ.nullPieces_lower f.rest_le z
  exact ⟨f,(bot_lt_iff_ne_bot.mpr (c.nonzero ∅)).trans_le l,f.strict,v,
    fun h => c.nonzero ∅ (h _ l (y.cut fit ⟨_,(c.test ∅).isCompl'⟩)),
    fun _ => f.interval_bound,fun _ a => (open_iff a fit).trans (f.absolute_bound y a),
    fun _ a => (μ.exact_above_size fit v a).trans (f.absolute_bound y a),
    f.coinitiality fit y z⟩

theorem exact_free (l : K ≤ Y) (d : K.NoGDeltaPart) :
    ∃ F : Set (Set ℕ) ↪o L, ∀ S, K < F S ∧ F S < Y ∧ FullSize μ (F S) Y := by
  have r := (Random.null_iff_rare μ (Conditioning.fitted_of_clopens g) m Y).mp z
  have t := (exact_ideal g b y r l).mpr d
  obtain ⟨c,F,j,_,_,h⟩ := largest_above g b (of_exact y) r z n l t
  let W := F.trans (OrderEmbedding.subtype _)
  refine ⟨W.trans (OrderEmbedding.subtype _),fun S =>
    ⟨j.trans_le (F S).val.property.1,lt_of_le_not_ge (F S).val.property.2 ?_,h S⟩⟩
  exact fun k => n ((h S).noExact Y k y)

theorem strict_gap [Nonempty ι] (k : #ι ≤ 𝔠) (a : ℵ₀ < #ι) (d : (#ι).ord.cof ≤ ℵ₀) :
    ∃ A : L, ⊥ < A ∧ A < Y ∧ μ.outerSub A = 0 ∧
      (∀ κ : Cardinal, ℵ₀ ≤ κ → (SigmaGenBound κ ↥(μ.exactAbove A) ↔ #ι ≤ κ)) ∧
      #ι < Order.cof (↥(μ.exactAbove A))ᵒᵈ := by
  obtain ⟨f,l,u,o,_,_,_,w,v⟩ := realize_size g b m y z n k
  exact ⟨_,l,u,o,w,(CountableSubsets.strict a d).trans_eq v.symm⟩


end SigmaValuation.RegularAvoidance
end
