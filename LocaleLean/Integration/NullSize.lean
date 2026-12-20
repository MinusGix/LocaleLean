/-
Copyright (c) 2026 LocaleLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LocaleLean contributors
-/
import LocaleLean.Integration.BlockCodes
import LocaleLean.Integration.ClopenThinning
import LocaleLean.Measure.LawTransport

/-! # Size and internal diversity of the non-isolable null regions

The exact null pieces have the size of the continuum. Below one dense
null region with no nonzero Gδ part, the order already contains a copy
of the powerset of the reals. The smallest dense sublocale also has no
nonzero Gδ part but cannot have as many sublocales.
-/

open scoped ENNReal
namespace CantorSpace.NullPieces.BlockCodes
open SigmaSublocale SigmaCompleteLattice LocaleLean.Integration NoAlarm Filter
noncomputable section
local notation "X" => RandomOpens
local notation "L" => SigmaSublocale X
local notation "μ" => randomValuation
local notation "D" => (densestSub : L)

theorem event_complemented (n : ℕ) : IsComplemented (event n) :=
  ⟨_, ((cylinder (slot n) (fun _ => true)).map randomMap).isCompl'⟩

theorem arbitrarily_cheap (n : ℕ) (ε : ℝ) (pos : 0 < ε) :
    ∃ j ≥ n, (μ (event (Nat.pair 0 j))).toReal < ε := by
  have cheap := ENNReal.tendsto_atTop_zero_of_tsum_ne_top
    (f := fun i => μ (event i)) (by rw [total]; simp)
  obtain ⟨k, bound⟩ := eventually_atTop.1 (cheap.eventually_lt_const (ENNReal.ofReal_pos.mpr pos))
  refine ⟨max n k, le_max_left _ _, ENNReal.toReal_lt_of_lt_ofReal ?_⟩
  exact bound _ ((le_max_right n k).trans (Nat.right_le_pair 0 _))

/-- The common upper region itself contains no nonempty Gδ. -/
theorem universal_no_gdelta {Y : L} (sub : Y ≤ universal) (g : IsGDelta Y) : Y = ⊥ := by
  by_contra ne
  obtain ⟨v,h,miss⟩ := SigmaValuation.Thinning.avoidance μ randomValuation_faithful
    (fun j => event (Nat.pair 0 j)) (fun _ => event_complemented _) arbitrarily_cheap
    random_basis ne g
  exact miss (sub.trans (universal_le h))

/-- The order of dense null regions with no nonempty exact part. -/
def Regions : Set L :=
  {Y | IsDense Y ∧ (μ).outerSub Y = 0 ∧ ∀ Z ≤ Y, IsGDelta Z → Z = ⊥}

def denseEmbedding : Set (Set ℕ) ↪o ↥Regions :=
  OrderEmbedding.ofMapLEIff (fun A => ⟨encode A, encode_dense A, encode_null A,
    fun _ le => universal_no_gdelta (le.trans (encode_le A))⟩) encode_le_iff

/-- A countable basis codes all opens by subsets of the naturals. -/
theorem open_codes : Nonempty (X ↪ Set ℕ) := by
  obtain ⟨b, h⟩ := random_basis
  refine ⟨⟨fun x => {i | b i ≤ x}, ?_⟩⟩
  intro u v eq
  exact le_antisymm (h _ _ fun i => (Set.ext_iff.mp eq i).mp)
    (h _ _ fun i => (Set.ext_iff.mp eq i).mpr)

/-- Fittedness codes any region by a set of open codes. -/
theorem region_codes : Nonempty (L ↪ Set (Set ℕ)) := by
  obtain ⟨f⟩ := open_codes
  refine ⟨⟨fun Y => f '' {u | Y ≤ openSub u}, ?_⟩⟩
  intro Y Z eq
  have h := Set.image_injective.mpr f.injective eq
  exact (isFitted_eq_iff random_fitted _ _).mpr (Set.ext_iff.mp h)

theorem exact_codes : Nonempty (↥(randomValuation.exactPieces) ↪ Set ℕ) := by
  obtain ⟨f⟩ := open_codes
  have g : ∀ Z : randomValuation.exactPieces, Z.val.val.IsGDelta := fun Z => Z.property
  unfold IsGDelta at g
  choose U eq using g
  let code (Z : randomValuation.exactPieces) := {n : ℕ | n.unpair.2 ∈ f (U Z n.unpair.1)}
  refine ⟨⟨code, fun A B h => ?_⟩⟩
  have same : U A = U B := by
    funext i
    apply f.injective
    ext j
    simpa only [code, Set.mem_ofPred_eq, Nat.unpair_pair] using Set.ext_iff.mp h (Nat.pair i j)
  apply Subtype.ext
  apply Subtype.ext
  rw [eq A, eq B, same]

/-- The exact upper tests can read each bit separately. -/
theorem exact_lower : Nonempty (Set ℕ ↪ ↥(randomValuation.exactPieces)) := by
  obtain ⟨G, cov, g⟩ := null_gdelta_envelope μ (⟨universal, universal_null⟩ : Piece)
  let f (s : Set ℕ) : randomValuation.exactPieces :=
    ⟨⟨G.val ⊓ openSub (alarmFor (chosen s)), (μ).nullPieces_lower inf_le_left G.property⟩,
      (gdelta_iff_dual_lindelof random_fitted _).mpr (g.dual_lindelof.sup
        (Frame.IsLindelofElem.of_isCompl_of_isLindelof (openSub_isCompl_closedSub _).dual
          isLindelof_sigmaSublocale_dual))⟩
  refine ⟨⟨f, fun s t h => ?_⟩⟩
  by_contra diff
  have le : core (chosen s) ≤ (f t).val.val :=
    le_inf ((below_universal _ (reserved s)).trans cov) (core_separated diff)
  rw [← h] at le
  exact core_not_le _ (le.trans inf_le_right)

/-- Exactly continuum many exact exceptions. -/
theorem exact_size : Nonempty (↥(randomValuation.exactPieces) ≃ Set ℕ) := by
  obtain ⟨upper⟩ := exact_codes
  obtain ⟨lower⟩ := exact_lower
  exact Function.Embedding.antisymm upper lower

/-- Even this restricted class of null phenomena has size 2^continuum. -/
theorem regions_size : Nonempty (↥Regions ≃ Set (Set ℕ)) := by
  obtain ⟨upper⟩ := region_codes
  exact Function.Embedding.antisymm
    ⟨fun Z => upper Z.val, fun _ _ h => Subtype.ext (upper.injective h)⟩ denseEmbedding.toEmbedding

theorem null_size : Nonempty (Piece ≃ Set (Set ℕ)) := by
  obtain ⟨upper⟩ := region_codes
  exact Function.Embedding.antisymm
    ⟨fun Z => upper Z.val, fun _ _ h => Subtype.ext (upper.injective h)⟩
    ⟨fun A => ⟨encode A, encode_null A⟩, fun _ _ h =>
      embedding.injective (Subtype.ext (congrArg (Subtype.val : Piece → L) h))⟩

theorem universal_size : Nonempty (Set.Iic universal ≃ Set (Set ℕ)) := by
  obtain ⟨upper⟩ := region_codes
  exact Function.Embedding.antisymm
    ⟨fun Z => upper Z.val, fun _ _ h => Subtype.ext (upper.injective h)⟩ embedding.toEmbedding

/-- Every part of the smallest dense region is the restriction of an open. -/
theorem smallest_codes : Nonempty (Set.Iic D ↪ Set ℕ) := by
  obtain ⟨f⟩ := open_codes
  have rep (Z : Set.Iic D) : ∃ u, Z.val = D ⊓ openSub u := by
    obtain ⟨u,eq⟩ := open_on_clear random_basis.principalIdeals
      (show Z.val ≤ core ∅ from Z.property.trans core_empty.ge)
    exact ⟨u, eq.trans (congrArg (· ⊓ openSub u) core_empty)⟩
  choose u eq using rep
  refine ⟨⟨fun Z => f (u Z), fun A B h => Subtype.ext ?_⟩⟩
  rw [eq A, eq B, f.injective h]

theorem different_intervals : ¬ Nonempty (Set.Iic universal ≃o Set.Iic D) := by
  rintro ⟨e⟩
  obtain ⟨f⟩ := smallest_codes
  exact Function.cantor_injective _ (f.injective.comp (e.injective.comp embedding.injective))

/-- Two dense null regions with no nonempty Gδ subpiece can differ
even as abstract σ-locales. -/
theorem different_logics : ¬ Nonempty (universal.Quotient ≃o (D).Quotient) := by
  rintro ⟨e⟩
  exact different_intervals ⟨(comapOrderIso universal).symm.trans
    (e.sublocales.trans (comapOrderIso D))⟩

end
end CantorSpace.NullPieces.BlockCodes
