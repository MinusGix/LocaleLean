/-
Copyright (c) 2026 LocaleLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LocaleLean contributors
-/
import LocaleLean.Integration.ConditionalTower

/-! # When does a refinement preserve the underlying event algebra?

For fitted source and target the old tests determine dominated laws
exactly when Boolean extension is onto. Equivalently they determine all
signed classes, or pullback is onto L¹. No faithfulness is assumed.
-/

open scoped LocaleIntegral ENNReal
namespace LocaleLean.Integration.Conditioning
open SigmaValuation LowerFunction SignedLayer
open SigmaSublocale (IsFitted)
noncomputable section
universe u
variable {X Y : Type u} [SigmaFrame X] [SigmaFrame Y]
  {μ : SigmaValuation X} [IsFiniteValuation μ] {ν : SigmaValuation Y} [IsFiniteValuation ν]
  (fit : IsFitted X) (fy : IsFitted Y) {b : X →σ Y}

include fy in
private theorem density_of_bound (a : SigmaValuation Y) (ha : ∀ V, a V ≤ ν V) :
    ∃ x : L¹ₗ ν, ∀ V, x.integralOn V = (a V).toReal := by
  let : IsFiniteValuation a := ⟨ne_top_of_le_ne_top (ν.measure_ne_top _) (ha _)⟩
  apply ((density_iff_null ν a fy).mpr _).exists
  intro Z zero
  have le : a.outerSub Z ≤ ν.outerSub Z :=
    iInf_mono fun V => iInf_mono fun _ => ha V
  exact le_zero_iff.mp (le.trans_eq zero)

include fy in
theorem DeterminesClasses.determining (d : DeterminesClasses b ν) : Determining b ν := by
  intro a z ha hz agree
  obtain ⟨x, hx⟩ := density_of_bound fy a ha
  obtain ⟨y, hy⟩ := density_of_bound fy z hz
  have eq := d x y fun U => by rw [hx, hy, agree]
  apply SigmaValuation.ext
  intro V
  apply (ENNReal.toReal_eq_toReal_iff' (ne_top_of_le_ne_top (ν.measure_ne_top _) (ha V))
    (ne_top_of_le_ne_top (ν.measure_ne_top _) (hz V))).mp
  rw [← hx, ← hy, eq]

variable (b) (hm : ∀ U, ν (b U) = μ U)

theorem extend_injective : Function.Injective (extend fit fy b hm) :=
  measured_injective (faithful μ fit) _ (extend_mass fit fy b hm)

/-- Conditional probabilities recover every Boolean event exactly.
Apply determination on the target hull to two bounded lower functions. -/
theorem recover_event (d : Determining b ν) (E : Hull ν fy) :
    ((Kernel.law fit ((embed ν fy).comp b)
      (fun U => (mass_embed ν fy _).trans (hm U))).val E).pullback (extend fit fy b hm)
      = 𝟙ₒ E := by
  let K := Kernel.law fit ((embed ν fy).comp b) (fun U => (mass_embed ν fy _).trans (hm U))
  have bound : K.val E ≤ 1 := (K.mono le_top).trans K.full.le
  apply (d.comp (hull_determining fy) (mass_embed ν fy)).unique (faithful ν fy)
  · rw [← pullback_one (extend fit fy b hm)]
    exact fun q => (extend fit fy b hm).monotone (bound q)
  · exact indicator_le_indicator_iff.mpr (show E ≤ ⊤ from le_top)
  intro U
  change (LowerFunction.pullback (extend fit fy b hm) (K.val E) •ₗ mass ν fy) (embed ν fy (b U)) =
    (𝟙ₒ E •ₗ mass ν fy) (embed ν fy (b U))
  rw [layerValuation_indicator, restrict_apply, ← extend_embed fit fy b hm,
    layerValuation_pullback _ _ _ (extend_mass fit fy b hm), extend_embed]
  exact Kernel.calibrate fit ((embed ν fy).comp b)
    (fun T => (mass_embed ν fy _).trans (hm T)) E U

theorem extend_bijective (d : Determining b ν) : Function.Bijective (extend fit fy b hm) := by
  refine ⟨extend_injective fit fy b hm, fun E => ?_⟩
  have e := congrArg (fun f : 𝓛₊ _ => f.above 0) (recover_event fit fy b hm d E)
  simp only [pullback_above, indicator_above_zero] at e
  exact ⟨_, e⟩

include fit fy hm in
theorem determines_of_onto (onto : Function.Surjective (extend fit fy b hm)) :
    DeterminesClasses b ν := by
  let j := embed ν fy
  let p := pullClass fy j (mass_embed ν fy)
  let k := expect (fitted_boolean (hull_boolean fit)) (extend fit fy b hm) (extend_mass fit fy b hm)
  have eval (x : L¹ₗ ν) (V : Y) : (p x).integralOn (j V) = x.integralOn V :=
    (expect_on fy j (mass_embed ν fy) (p x) V).symm.trans
      (congrArg (fun t : L¹ₗ ν => t.integralOn V) (expect_pull fy j (mass_embed ν fy) x))
  have test (x : L¹ₗ ν) (U : X) :
      (k (p x)).integralOn (embed μ fit U) = x.integralOn (b U) := by
    unfold k
    rw [expect_on, extend_embed]
    exact eval x _
  intro x y e
  have eq := hull_classes fit (k (p x)) (k (p y)) fun U => by rw [test, test, e]
  apply pullClass_injective fy j (mass_embed ν fy)
  apply SignedLayer.ext
  intro A
  obtain ⟨W, rfl⟩ := onto A
  exact (expect_on _ _ (extend_mass fit fy b hm) (p x) W).symm.trans
    ((congrArg (fun t : L¹ₗ _ => t.integralOn W) eq).trans
      (expect_on _ _ (extend_mass fit fy b hm) (p y) W))

include fit fy hm in
theorem determining_iff_classes : Determining b ν ↔ DeterminesClasses b ν :=
  ⟨fun d => determines_of_onto fit fy b hm (extend_bijective fit fy b hm d).2,
    DeterminesClasses.determining fy⟩

theorem determining_iff_extend :
    Determining b ν ↔ Function.Bijective (extend fit fy b hm) :=
  ⟨extend_bijective fit fy b hm,
    fun e => (determines_of_onto fit fy b hm e.2).determining fy⟩

include fy in
theorem determining_iff_pull :
    Determining b ν ↔ Function.Surjective (pullClass fit b hm) :=
  (determining_iff_classes fit fy b hm).trans (determines_iff_onto fit b hm)

end
end LocaleLean.Integration.Conditioning
