/-
Copyright (c) 2026 LocaleLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LocaleLean contributors
-/
import LocaleLean.Measure.GeneralChain
import Mathlib.Dynamics.Ergodic.Extreme
import Mathlib.MeasureTheory.Group.Prod
import Mathlib.Probability.Kernel.CompProdEqIff

/-! # Joinings with a rotation

Let `T` preserve a probability measure `m`, and let `c` be an element of a compact group with
Haar measure `h`. If the product of `T` with the rotation by `c` is ergodic for `m.prod h`,
then `m.prod h` is the only invariant measure with first marginal `m` (`eq_prod_of_fst`).

Sliding an invariant measure along the group gives further invariant measures, and their
average is `m.prod h`. An ergodic measure is not a proper average of invariant measures, so
almost all the slid measures are equal to it.

A shift of independent samples has an ergodic product with every ergodic map
(`ergodic_tail_prod`). This is the zero-one law for a chain that takes the same step whatever
the sample.
-/

open MeasureTheory ProbabilityTheory Set Function Filter
open scoped ENNReal

namespace Joinings
section Rotation
variable {X G : Type*} [MeasurableSpace X] [MeasurableSpace.CountablyGenerated X]
  [AddCommGroup G] [MeasurableSpace G] [MeasurableSpace.CountablyGenerated G] [MeasurableAdd₂ G]
  {m : Measure X} [IsProbabilityMeasure m] {h : Measure G} [h.IsAddLeftInvariant]
  [IsProbabilityMeasure h]

/-- Slide the second coordinate. -/
def slide (z : G × (X × G)) : X × G := (z.2.1, z.1 + z.2.2)

omit [MeasurableSpace.CountablyGenerated X] [MeasurableSpace.CountablyGenerated G] in
theorem measurable_slide : Measurable (slide (X := X) (G := G)) :=
  (measurable_fst.comp measurable_snd).prodMk
    (measurable_fst.add (measurable_snd.comp measurable_snd))

omit [MeasurableSpace.CountablyGenerated X] [MeasurableSpace.CountablyGenerated G]
  [IsProbabilityMeasure m] in
/-- The average of the slid measures is the product. -/
theorem map_slide {ρ : Measure (X × G)} [IsFiniteMeasure ρ] (fst : ρ.map Prod.fst = m) :
    (h.prod ρ).map slide = m.prod h := by
  have : IsFiniteMeasure m := fst ▸ Measure.isFiniteMeasure_map _ _
  refine (Measure.prod_eq fun s t ms mt => ?_).symm
  rw [Measure.map_apply measurable_slide (ms.prod mt),
    Measure.prod_apply_symm (measurable_slide (ms.prod mt)), ← fst,
    Measure.map_apply measurable_fst ms, mul_comm, ← setLIntegral_const,
    ← lintegral_indicator (measurable_fst ms)]
  refine lintegral_congr fun p => ?_
  by_cases hp : p.1 ∈ s
  · rw [indicator_of_mem (show p ∈ Prod.fst ⁻¹' s from hp), ← measure_preimage_add h p.2 t]
    congr 1
    ext u
    refine (and_iff_right hp).trans ?_
    change u + p.2 ∈ t ↔ _
    rw [mem_preimage, add_comm]
  · rw [indicator_of_notMem (show p ∉ Prod.fst ⁻¹' s from hp)]
    refine measure_mono_null (t := ∅) (fun u hu => (hp hu.1).elim) measure_empty

/-- **An ergodic product with a rotation has no other joining.** -/
theorem eq_prod_of_fst {T : X → X} {c : G}
    (erg : Ergodic (Prod.map T (c + ·)) (m.prod h)) {ρ : Measure (X × G)} [IsFiniteMeasure ρ]
    (fst : ρ.map Prod.fst = m) (inv : MeasurePreserving (Prod.map T (c + ·)) ρ ρ) :
    ρ = m.prod h := by
  have one : ρ univ = 1 := by
    rw [← measure_univ (μ := m), ← fst, Measure.map_apply measurable_fst .univ, preimage_univ]
  -- averages over any set of slides are multiples of the product
  have part (A : Set G) : ((h.restrict A).prod ρ).map slide = h A • m.prod h := by
    have ac : ((h.restrict A).prod ρ).map slide ≪ m.prod h := by
      rw [← map_slide (h := h) fst]
      exact ((Measure.absolutelyContinuous_of_le Measure.restrict_le_self).prod
        Measure.AbsolutelyContinuous.rfl).map measurable_slide
    have pres : MeasurePreserving (Prod.map T (c + ·)) (((h.restrict A).prod ρ).map slide)
        (((h.restrict A).prod ρ).map slide) := by
      refine ⟨inv.measurable, ?_⟩
      rw [Measure.map_map inv.measurable measurable_slide]
      have e : Prod.map T (c + ·) ∘ slide = slide ∘ Prod.map id (Prod.map T (c + ·)) := by
        funext z
        exact Prod.ext rfl (add_left_comm _ _ _)
      rw [e, ← Measure.map_map measurable_slide (measurable_id.prodMap inv.measurable),
        ((MeasurePreserving.id (h.restrict A)).prod inv).map_eq]
    have fin : IsFiniteMeasure (((h.restrict A).prod ρ).map slide) :=
      Measure.isFiniteMeasure_map _ _
    obtain ⟨k, hk⟩ := erg.eq_smul_of_absolutelyContinuous pres ac
    have mass := congrArg (fun μ : Measure (X × G) => μ univ) hk
    simp only [Measure.map_apply measurable_slide .univ, preimage_univ, _root_.smul_apply,
      measure_univ, smul_eq_mul, mul_one] at mass
    rw [← univ_prod_univ, Measure.prod_prod, one, mul_one, Measure.restrict_apply_univ] at mass
    rw [hk, mass]
  -- so almost every slide of `ρ` is the product
  let κ : Kernel G (X × G) := (Kernel.id ×ₖ Kernel.const G ρ).map slide
  have hκ (t : G) : κ t = ρ.map fun p => slide (t, p) := by
    rw [Kernel.map_apply _ measurable_slide, Kernel.prod_apply, Kernel.id_apply,
      Kernel.const_apply, Measure.dirac_prod,
      Measure.map_map measurable_slide measurable_prodMk_left]
    rfl
  have eq : h ⊗ₘ κ = h ⊗ₘ Kernel.const G (m.prod h) := by
    rw [Measure.compProd_const]
    refine (Measure.prod_eq fun A E mA mE => ?_).symm
    rw [Measure.compProd_apply_prod mA mE]
    have k := congrArg (fun μ : Measure (X × G) => μ E) (part A)
    simp only [Measure.map_apply measurable_slide mE, _root_.smul_apply, smul_eq_mul] at k
    rw [Measure.prod_apply (measurable_slide mE)] at k
    rw [← k]
    refine lintegral_congr fun t => ?_
    rw [hκ]
    have ms : Measurable fun p : X × G => slide (t, p) :=
      measurable_slide.comp measurable_prodMk_left
    exact Measure.map_apply ms mE
  obtain ⟨t, ht⟩ := (Kernel.ae_eq_of_compProd_eq eq).exists
  rw [hκ, Kernel.const_apply] at ht
  -- slide back
  have ms (t : G) : Measurable fun p : X × G => slide (t, p) :=
    measurable_slide.comp measurable_prodMk_left
  have back := congrArg (Measure.map fun p : X × G => slide (-t, p)) ht
  rw [Measure.map_map (ms _) (ms _)] at back
  have e : (fun p : X × G => slide (-t, p)) ∘ (fun p => slide (t, p)) = id := by
    funext p
    exact Prod.ext rfl (neg_add_cancel_left _ _)
  rw [e, Measure.map_id] at back
  rw [back]
  exact ((MeasurePreserving.id m).prod (measurePreserving_add_left h (-t))).map_eq

end Rotation

section Shift
open MarkovChain
variable {α Y : Type*} [MeasurableSpace α] (m : Measure α) [IsProbabilityMeasure m]
  [MeasurableSpace Y] {π : Measure Y} [IsProbabilityMeasure π] {R : Y → Y}

theorem measurePreserving_tail : MeasurePreserving (tail (α := α)) (samples m) (samples m) := by
  refine ⟨measurable_tail, ?_⟩
  conv_lhs => rw [← map_cons m]
  rw [Measure.map_map measurable_tail measurable_cons]
  exact measurePreserving_snd.map_eq

/-- The shift of independent samples is ergodic. -/
theorem ergodic_tail : Ergodic (tail (α := α)) (samples m) :=
  BernoulliShift.ergodic_reindex m Nat.succ_injective fun i j k e => by
    have e : Nat.succ^[j] i = Nat.succ^[k] i := e
    rw [Nat.succ_iterate, Nat.succ_iterate] at e
    exact Nat.add_left_cancel e

/-- **The shift of independent samples has an ergodic product with every ergodic map.** -/
theorem ergodic_tail_prod (erg : Ergodic R π) :
    Ergodic (Prod.map tail R) ((samples m).prod π) := by
  have mR := erg.measurable
  have iter (n : ℕ) (z : (ℕ → α) × Y) : ((chain fun _ : α => R)^[n] z).2 = R^[n] z.2 := by
    induction n generalizing z with
    | zero => rfl
    | succ n ih => rw [iterate_succ_apply, iterate_succ_apply, ih]; rfl
  have vis : VisitsAE m π fun _ : α => R := by
    intro B mB pos
    let N : Set Y := ⋂ n, (R^[n] ⁻¹' B)ᶜ
    have mN : MeasurableSet N := .iInter fun n => (mR.iterate n mB).compl
    have sub : N ⊆ R ⁻¹' N := fun y hy => mem_iInter.mpr fun n => mem_iInter.mp hy (n + 1)
    rcases erg.ae_empty_or_univ_of_ae_le_preimage mN.nullMeasurableSet
      (.of_forall sub) with e | e
    · refine (measure_eq_zero_iff_ae_notMem.mp (ae_eq_empty.mp e)).mono fun y hy => ?_
      obtain ⟨n, hn⟩ := not_forall.mp (fun a => hy (mem_iInter.mpr a))
      exact .of_forall fun ω => ⟨n, by rw [iter]; exact not_not.mp hn⟩
    · refine (pos (measure_mono_null (fun y hy => ?_) (ae_eq_univ.mp e))).elim
      exact fun hN => mem_iInter.mp hN 0 hy
  have tr : TrivialAE m π fun _ : α => R :=
    (trivialAE_iff_visitsAE (mR.comp measurable_snd) fun N _ null =>
      (erg.quasiMeasurePreserving.ae (measure_eq_zero_iff_ae_notMem.mp null)).mono fun y hy =>
        measure_mono_null (t := ∅) (fun _ ha => hy ha) measure_empty).mpr vis
  refine .of_preimage_eq ((measurePreserving_tail m).prod erg.toMeasurePreserving)
    fun S mS inv => ?_
  rw [eventuallyEmptyOrUniv_iff']
  exact (tr S mS fun z hz => inv.ge hz).imp ae_eq_empty.mpr ae_eq_univ.mpr

end Shift
end Joinings
