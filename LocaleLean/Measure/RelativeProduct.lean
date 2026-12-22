/-
Copyright (c) 2026 LocaleLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LocaleLean contributors
-/
import Mathlib.Dynamics.Ergodic.MeasurePreserving
import Mathlib.Probability.Kernel.CompProdEqIff
import Mathlib.Probability.Kernel.CondDistrib

/-! # The relatively independent product

Let `p : X → V` and `q : Y → V` have the same law. Choose a point of `V` by that law, and then
a point of `X` over it and a point of `Y` over it, independently. The result is a measure on
`X × Y` with the given marginals (`fst_relProd`, `snd_relProd`) for which `p` and `q` are equal
almost surely (`relProd_apart`). If two maps of `X` and `Y` lie over an invertible map of `V`
almost surely, then their product preserves it (`measurePreserving_relProd`).

The space `V` can be any measurable space.
-/

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal

namespace Joinings
noncomputable section
variable {X Y V : Type*} [MeasurableSpace X] [StandardBorelSpace X] [Nonempty X]
  [MeasurableSpace Y] [StandardBorelSpace Y] [Nonempty Y] [MeasurableSpace V]
  {m : Measure X} [IsProbabilityMeasure m] {n : Measure Y} [IsProbabilityMeasure n]
  {p : X → V} {q : Y → V}

/-- The law of a point of `X` given its image. -/
def over (m : Measure X) [IsProbabilityMeasure m] (p : X → V) : Kernel V X := condDistrib id p m

instance : IsMarkovKernel (over m p) := by unfold over; infer_instance

theorem over_apply (mp : Measurable p) {S : Set V} (mS : MeasurableSet S) {A : Set X}
    (mA : MeasurableSet A) : ∫⁻ v in S, over m p v A ∂m.map p = m (p ⁻¹' S ∩ A) := by
  rw [← Measure.compProd_apply_prod mS mA, over,
    compProd_map_condDistrib mp.aemeasurable aemeasurable_id,
    Measure.map_apply (mp.prodMk measurable_id) (mS.prod mA)]
  rfl

/-- The point lies over its image. -/
theorem over_apart (mp : Measurable p) {S : Set V} (mS : MeasurableSet S) :
    ∀ᵐ v ∂m.map p, v ∈ S → over m p v (p ⁻¹' Sᶜ) = 0 := by
  rw [← ae_restrict_iff' mS]
  refine (lintegral_eq_zero_iff ((over m p).measurable_coe (mp mS.compl))).mp ?_
  rw [over_apply mp mS (mp mS.compl), ← preimage_inter, inter_compl_self, preimage_empty,
    measure_empty]

omit [StandardBorelSpace X] [Nonempty X] [IsProbabilityMeasure m] in
theorem measurePreserving_base (mp : Measurable p) {T : X → X} (pT : MeasurePreserving T m m)
    (R : V ≃ᵐ V) (com : ∀ᵐ x ∂m, p (T x) = R (p x)) :
    MeasurePreserving R (m.map p) (m.map p) := by
  refine ⟨R.measurable, ?_⟩
  rw [Measure.map_map R.measurable mp,
    Measure.map_congr (show R ∘ p =ᵐ[m] p ∘ T from com.mono fun x hx => hx.symm),
    ← Measure.map_map mp pT.measurable, pT.map_eq]

/-- The conditional laws follow a map that lies over an invertible map. -/
theorem over_step (mp : Measurable p) {T : X → X} (pT : MeasurePreserving T m m) (R : V ≃ᵐ V)
    (com : ∀ᵐ x ∂m, p (T x) = R (p x)) :
    ∀ᵐ v ∂m.map p, over m p (R v) = (over m p v).map T := by
  let κ : Kernel V X := (over m p).comap R R.measurable
  let l : Kernel V X := (over m p).map T
  have ml : IsMarkovKernel l := Kernel.IsMarkovKernel.map _ pT.measurable
  have e : m.map p ⊗ₘ κ = m.map p ⊗ₘ l := by
    have fin := Measure.isFiniteMeasure_map m p
    refine Measure.ext_prod fun {S A} mS mA => ?_
    rw [Measure.compProd_apply_prod mS mA, Measure.compProd_apply_prod mS mA]
    have pR := measurePreserving_base mp pT R com
    have h1 : ∫⁻ v in S, κ v A ∂m.map p = m (p ⁻¹' (R.symm ⁻¹' S) ∩ A) := by
      rw [← over_apply mp (R.symm.measurable mS) mA,
        ← pR.setLIntegral_comp_preimage (R.symm.measurable mS)
          ((over m p).measurable_coe mA)]
      have : R ⁻¹' (R.symm ⁻¹' S) = S := by ext v; simp
      rw [this]; rfl
    have h2 : ∫⁻ v in S, l v A ∂m.map p = m (p ⁻¹' S ∩ T ⁻¹' A) := by
      rw [← over_apply mp mS (pT.measurable mA)]
      exact lintegral_congr fun v => Kernel.map_apply' _ pT.measurable _ mA
    rw [h1, h2, ← pT.measure_preimage
      ((mp (R.symm.measurable mS)).inter mA).nullMeasurableSet]
    refine measure_congr (com.mono fun x hx => ?_)
    change (R.symm (p (T x)) ∈ S ∧ T x ∈ A) ↔ (p x ∈ S ∧ T x ∈ A)
    rw [hx, R.symm_apply_apply]
  have fin := Measure.isFiniteMeasure_map m p
  filter_upwards [Kernel.ae_eq_of_compProd_eq e] with v hv
  exact hv.trans (Kernel.map_apply _ pT.measurable v)

/-- The relatively independent product. -/
def relProd (m : Measure X) [IsProbabilityMeasure m] (n : Measure Y) [IsProbabilityMeasure n]
    (p : X → V) (q : Y → V) : Measure (X × Y) :=
  (m.map p).bind (over m p ×ₖ over n q)

theorem relProd_apply {A : Set X} (mA : MeasurableSet A) {B : Set Y} (mB : MeasurableSet B) :
    relProd m n p q (A ×ˢ B) = ∫⁻ v, over m p v A * over n q v B ∂m.map p := by
  rw [relProd, Measure.bind_apply (mA.prod mB) (Kernel.aemeasurable _)]
  exact lintegral_congr fun v => by rw [Kernel.prod_apply, Measure.prod_prod]

theorem fst_relProd (mp : Measurable p) {A : Set X} (mA : MeasurableSet A) :
    relProd m n p q (A ×ˢ univ) = m A := by
  rw [relProd_apply mA .univ]
  simp only [measure_univ, mul_one]
  rw [← setLIntegral_univ, over_apply mp .univ mA, preimage_univ, univ_inter]

theorem snd_relProd (mq : Measurable q) (same : m.map p = n.map q) {B : Set Y}
    (mB : MeasurableSet B) : relProd m n p q (univ ×ˢ B) = n B := by
  rw [relProd_apply .univ mB, same]
  simp only [measure_univ, one_mul]
  rw [← setLIntegral_univ, over_apply mq .univ mB, preimage_univ, univ_inter]

theorem isProbabilityMeasure_relProd (mp : Measurable p) :
    IsProbabilityMeasure (relProd m n p q) :=
  ⟨by rw [← univ_prod_univ, fst_relProd mp .univ, measure_univ]⟩

/-- **The two images are equal almost surely.** -/
theorem relProd_apart (mp : Measurable p) (mq : Measurable q) (same : m.map p = n.map q)
    {S : Set V} (mS : MeasurableSet S) :
    relProd m n p q ((p ⁻¹' S) ×ˢ (q ⁻¹' Sᶜ)) = 0 := by
  rw [relProd_apply (mp mS) (mq mS.compl)]
  refine lintegral_eq_zero_of_ae_eq_zero ?_
  have h1 := over_apart (m := m) mp mS.compl
  have h2 := over_apart (m := n) mq mS
  rw [← same] at h2
  filter_upwards [h1, h2] with v k1 k2
  by_cases hv : v ∈ S
  · change _ * over n q v (q ⁻¹' Sᶜ) = 0
    rw [k2 hv, mul_zero]
  · have := k1 hv
    rw [compl_compl] at this
    change over m p v (p ⁻¹' S) * _ = 0
    rw [this, zero_mul]

theorem relProd_apart' (mp : Measurable p) (mq : Measurable q) (same : m.map p = n.map q)
    {S : Set V} (mS : MeasurableSet S) :
    relProd m n p q ((p ⁻¹' Sᶜ) ×ˢ (q ⁻¹' S)) = 0 := by
  simpa only [compl_compl] using relProd_apart mp mq same mS.compl

/-- **The product of two maps over an invertible map preserves the relative product.** -/
theorem measurePreserving_relProd (mp : Measurable p) (mq : Measurable q)
    (same : m.map p = n.map q) {T : X → X} (pT : MeasurePreserving T m m) {U : Y → Y}
    (pU : MeasurePreserving U n n) (R : V ≃ᵐ V) (com : ∀ᵐ x ∂m, p (T x) = R (p x))
    (com' : ∀ᵐ y ∂n, q (U y) = R (q y)) :
    MeasurePreserving (Prod.map T U) (relProd m n p q) (relProd m n p q) := by
  have prob := isProbabilityMeasure_relProd (m := m) (n := n) (q := q) mp
  have mTU := pT.measurable.prodMap pU.measurable
  refine ⟨mTU, ?_⟩
  have fin := Measure.isFiniteMeasure_map (relProd m n p q) (Prod.map T U)
  refine Measure.ext_prod fun {A B} mA mB => ?_
  have pR := measurePreserving_base mp pT R com
  rw [Measure.map_apply mTU (mA.prod mB)]
  change relProd m n p q ((T ⁻¹' A) ×ˢ (U ⁻¹' B)) = _
  have e := pR.lintegral_comp (f := fun v => over m p v A * over n q v B)
    (((over m p).measurable_coe mA).mul ((over n q).measurable_coe mB))
  rw [relProd_apply (pT.measurable mA) (pU.measurable mB), relProd_apply mA mB, ← e]
  have h1 := over_step mp pT R com
  have h2 := over_step mq pU R com'
  rw [← same] at h2
  refine lintegral_congr_ae ?_
  filter_upwards [h1, h2] with v k1 k2
  rw [k1, k2, Measure.map_apply pT.measurable mA, Measure.map_apply pU.measurable mB]

end
end Joinings
