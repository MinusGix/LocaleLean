/-
Copyright (c) 2026 LocaleLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LocaleLean contributors
-/
import LocaleLean.Integration.CoframeBands

/-! # When does a midpoint map lift every fair split?

A face pulls back by inverse image. Pullback always commutes with meets.
It suffices to test preservation of orthogonal complements on any family
generating the target bands by arbitrary joins and complementation.
-/

open scoped ENNReal
open SigmaValuation SigmaCompleteLattice NullMixtures
noncomputable section

open LocaleLean.Integration Order
namespace ProbabilityLaw
open FiniteLaw
variable {X Y Z : Type*} [SigmaFrame X] [SigmaFrame Y] [SigmaFrame Z]
  {F : ProbabilityLaw X → ProbabilityLaw Y} {p q : ProbabilityLaw X}
  {U V : Band X} {h : CompleteLatticeHom (Band Y) (Band X)}
variable {G H : SigmaSublocale Y → SigmaSublocale X} {μ : FiniteLaw X}

variable (a : ∀ p q, F (mix p q) = mix (F p) (F q))

theorem pre_mono : Monotone (preBand a) := by
  intro S T h
  apply face_le.mp
  intro p m
  exact (mem_pre a _ _).mpr (face_le.mpr h ((mem_pre a _ _).mp m))

theorem pre_bot : preBand a ⊥ = ⊥ := by
  apply face_ext
  intro p
  rw [mem_pre,← onBands_one,← onBands_one]
  simp

theorem pre_disjoint (U : Band Y) : Disjoint (preBand a U) (preBand a Uᶜ) := by
  have t := pre_sInf a {U,Uᶜ}
  rw [sInf_pair,inf_compl_eq_bot,pre_bot,Set.image_insert_eq,Set.image_singleton,sInf_pair] at t
  exact disjoint_iff.mpr t.symm

/-- Intertwining the complement on observations suffices for all bands. -/
theorem pre_neg_of_obs
    (h : ∀ y, preBand a (Band.observations Y y)ᶜ = (preBand a (Band.observations Y y))ᶜ)
    (U : Band Y) : preBand a Uᶜ = (preBand a U)ᶜ := by
  refine Band.generate_complete (fun V => preBand a Vᶜ = (preBand a V)ᶜ) h ?_ ?_ U
  · intro V e
    rw [compl_compl,e,compl_compl]
  intro S k
  refine le_antisymm (le_compl_iff_disjoint_left.mpr (pre_disjoint a _)) ?_
  rw [compl_sSup,pre_iInf]
  refine le_iInf fun V => ?_
  rw [pre_iInf]
  exact le_iInf fun m => (compl_le_compl_iff_le.mpr (pre_mono a (le_sSup m))).trans (k V m).ge

/-- The upper price bound for a general midpoint-preserving map. -/
theorem pre_price_bound (p : ProbabilityLaw X) (U : Band Y) :
    ((F p).onBands U).toReal ≤ (p.onBands (preBand a Uᶜ)ᶜ).toReal := by
  rw [← value_band (preBand a Uᶜ)ᶜ,compl_compl,face_pre]
  have s : Score mix (F ⁻¹' (face Uᶜ).val) (fun q => ((F q).onBands U).toReal) := by
    refine ⟨fun q => (price_score U).range (F q).onBands,?_,?_⟩
    · intro q t
      rw [(onBands_zero _ _).mpr t,ENNReal.toReal_zero]
    intro q r
    rw [a,onBands_mix]
    exact (price_score U).affine _ _
  exact s.price_le p

theorem real_band_compl (p : ProbabilityLaw X) (U : Band X) :
    (p.onBands U).toReal + (p.onBands Uᶜ).toReal = 1 := by
  rw [← ENNReal.toReal_add (p.onBands.val.measure_ne_top _) (p.onBands.val.measure_ne_top _)]
  have t : p.onBands U + p.onBands Uᶜ = 1 := by
    rw [p.onBands.val.modular,sup_compl_eq_top,inf_compl_eq_bot]
    simp
  rw [t,ENNReal.toReal_one]

theorem pre_price_of_neg {U : Band Y} (h : preBand a Uᶜ = (preBand a U)ᶜ)
    (p : ProbabilityLaw X) : (F p).onBands U = p.onBands (preBand a U) := by
  have s := pre_price_bound a p U
  have t := pre_price_bound a p Uᶜ
  rw [h,compl_compl] at s
  rw [compl_compl] at t
  apply (ENNReal.toReal_eq_toReal_iff' ((F p).onBands.val.measure_ne_top _)
    (p.onBands.val.measure_ne_top _)).mp
  linarith only [s,t,real_band_compl (F p) U,real_band_compl p (preBand a U)]

def preHom (t : ∀ U, preBand a Uᶜ = (preBand a U)ᶜ) :
    CompleteLatticeHom (Band Y) (Band X) where
  toFun := preBand a
  map_sInf' := pre_sInf a
  map_sSup' S := by
    apply compl_injective
    rw [← t,compl_sSup,pre_iInf,compl_sSup,iInf_image]
    exact iInf_congr fun U => by rw [pre_iInf]; exact iInf_congr fun _ => t U

theorem lifts_iff_obs :
    Lifts mix mix F ↔
      ∀ y, preBand a (Band.observations Y y)ᶜ = (preBand a (Band.observations Y y))ᶜ := by
  refine ⟨fun l y => pre_compl a l _,fun h => ?_⟩
  have k := pre_neg_of_obs a h
  have e : F = pushBands (preHom a k) :=
    eq_pushBands.mpr fun p U => pre_price_of_neg a (k U) p
  exact e.symm ▸ pushBands_lift _

include a in
/-- A characterization entirely in terms of the two midpoint operations. -/
theorem lifts_iff_orth :
    Lifts mix mix F ↔ ∀ W, CountableFace mix W →
      F ⁻¹' orth mix W = orth mix (F ⁻¹' W) := by
  constructor
  · intro l W k
    obtain ⟨U,e⟩ := (faceIso Y).surjective ⟨W,k⟩
    have r : (face U).val = W := congrArg Subtype.val e
    rw [← r,← face_compl,← face_pre a,← face_pre a,← face_compl,pre_compl a l]
  intro h
  apply (lifts_iff_obs a).mpr
  intro y
  apply face_ext
  intro p
  rw [face_compl,face_pre,face_pre,face_compl,h _ (face _).property]

end ProbabilityLaw
end
