/-
Copyright (c) 2026 LocaleLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LocaleLean contributors
-/
import LocaleLean.Integration.BandPrices

/-! # Pulling back bands along maps of probabilities

Every midpoint-preserving map pulls faces back to faces, preserving
all intersections. Lifting fair splittings gives both the complement
formula and exact equality of prices.
-/

open scoped ENNReal
open SigmaValuation SigmaCompleteLattice NullMixtures
noncomputable section

namespace ProbabilityLaw
open FiniteLaw
variable {X Y Z : Type*} [SigmaFrame X] [SigmaFrame Y] [SigmaFrame Z]
  {F : ProbabilityLaw X → ProbabilityLaw Y} {p q : ProbabilityLaw X}
  {U V : Band X} {h : CompleteLatticeHom (Band Y) (Band X)}

theorem band_ext (e : ∀ p : ProbabilityLaw X, p.onBands U = p.onBands V) : U = V := by
  apply (faceIso X).injective
  apply Subtype.ext
  ext p
  change p ∈ (face U).val ↔ p ∈ (face V).val
  rw [← onBands_one,← onBands_one,e]

theorem face_ext (e : ∀ p, p ∈ (face U).val ↔ p ∈ (face V).val) : U = V :=
  (faceIso X).injective (Subtype.ext (Set.ext e))

theorem mem_face_sInf {S : Set (Band X)} :
    p ∈ (face (sInf S)).val ↔ ∀ U ∈ S, p ∈ (face U).val := by
  simp only [mem_face,← Band.single_le,le_sInf_iff]

variable (a : ∀ p q, F (mix p q) = mix (F p) (F q))

def preBand (a : ∀ p q, F (mix p q) = mix (F p) (F q)) (U : Band Y) : Band X :=
  (faceIso X).symm ⟨F ⁻¹' (face U).val,(face U).property.pre a⟩

theorem face_pre (U : Band Y) : (face (preBand a U)).val = F ⁻¹' (face U).val :=
  congrArg Subtype.val ((faceIso X).apply_symm_apply _)

theorem mem_pre (U : Band Y) (p : ProbabilityLaw X) :
    p ∈ (face (preBand a U)).val ↔ F p ∈ (face U).val := Set.ext_iff.mp (face_pre a U) p

theorem pre_sInf (S : Set (Band Y)) : preBand a (sInf S) = sInf (preBand a '' S) := by
  apply face_ext
  intro p
  simp only [mem_pre,mem_face_sInf,Set.forall_mem_image]

theorem pre_iInf {ι : Sort*} (f : ι → Band Y) :
    preBand a (⨅ i, f i) = ⨅ i, preBand a (f i) := by
  rw [← sInf_range,pre_sInf,← Set.range_comp]
  rfl

theorem pre_value (l : Lifts mix mix F) (p : ProbabilityLaw X) (U : Band Y) :
    (F p).onBands U = p.onBands (preBand a Uᶜ)ᶜ := by
  apply (ENNReal.toReal_eq_toReal_iff' ((F p).onBands.val.measure_ne_top _)
    (p.onBands.val.measure_ne_top _)).mp
  rw [← value_band,← value_band,compl_compl,face_pre,l.value_eq a]

theorem pre_compl (l : Lifts mix mix F) (U : Band Y) :
    preBand a Uᶜ = (preBand a U)ᶜ := by
  apply compl_injective
  rw [compl_compl]
  apply face_ext
  intro p
  rw [mem_pre,← onBands_one,← onBands_one,pre_value a l]

theorem pre_price (l : Lifts mix mix F) (p : ProbabilityLaw X) (U : Band Y) :
    (F p).onBands U = p.onBands (preBand a U) := by
  rw [pre_value a l,pre_compl a l,compl_compl]

def pullBands (a : ∀ p q, F (mix p q) = mix (F p) (F q)) (l : Lifts mix mix F) :
    CompleteLatticeHom (Band Y) (Band X) where
  toFun := preBand a
  map_sInf' := pre_sInf a
  map_sSup' S := by
    apply compl_injective
    rw [← pre_compl a l,compl_sSup,pre_iInf,compl_sSup,iInf_image]
    apply iInf_congr
    intro U
    rw [pre_iInf]
    exact iInf_congr fun _ => pre_compl a l _

theorem pulls (l : Lifts mix mix F) (p : ProbabilityLaw X) (U : Band Y) :
    (F p).onBands U = p.onBands (pullBands a l U) := pre_price a l p U

theorem unique_pull (l : Lifts mix mix F) (k : ∀ p U, (F p).onBands U = p.onBands (h U)) :
    h = pullBands a l :=
  CompleteLatticeHom.ext fun U => band_ext fun p => (k p U).symm.trans (pulls a l _ _)

end ProbabilityLaw
end
