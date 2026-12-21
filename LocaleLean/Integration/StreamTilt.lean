/-
Copyright (c) 2026 LocaleLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LocaleLean contributors
-/
import LocaleLean.Integration.PriceChange
import Mathlib.Topology.Instances.CantorSet

/-! # Arbitrarily close pairs with trivial joint stabilizer

On the ordinary stream space use the continuous ternary embedding
in the unit interval. Tilt the given probability law by one plus a
small multiple of this coordinate and normalize. Both multiplicative
comparisons hold on every region.
-/

namespace CantorSpace.ClosedNull
open TopologicalSpace MeasureTheory Filter NoAlarm NullPieces SigmaSublocale
noncomputable section
local notation "Ω" => ℕ → Bool
local notation "V" => Opens Ω
local notation "X" => RandomOpens
local notation "L" => SigmaSublocale RandomOpens
local notation "m" => cantorMeasure

open LocaleLean.Integration SigmaValuation
open scoped ENNReal

theorem Matches.le_mul {ν η : SigmaValuation X} {ρ τ : Measure Ω}
    (h : Matches ν ρ) (k : Matches η τ) {c : ℝ≥0∞} (nz : c ≠ 0) (fin : c ≠ ⊤)
    (le : ρ ≤ c • τ) (Z : L) : ν.outerSub Z ≤ c * η.outerSub Z := by
  change ν.outerSub Z ≤ c * ⨅ u : X, ⨅ _ : Z ≤ openSub u, η u
  simp_rw [ENNReal.mul_iInf_of_ne nz fin]
  apply _root_.le_iInf₂
  intro u sub
  obtain ⟨v,rfl⟩ := randomMap_surjective u
  refine (ν.outerSub_le_of_le sub).trans ?_
  change ν (randomMap v) ≤ c * η (randomMap v)
  rw [h v,k v]
  exact Measure.le_iff'.mp le _

/-- A strictly positive continuous likelihood ratio with finite values. -/
structure ContinuousRatio (ν η : SigmaValuation X) (w : Ω → ℝ≥0∞)
    [IsFiniteValuation ν] [IsFiniteValuation η] : Prop where
  cont : Continuous w
  positive : ∀ x, w x ≠ 0
  finite : ∀ x, w x ≠ ⊤
  law : (ordinary ν).withDensity w = ordinary η

/-- A continuous likelihood ratio that separates all ordinary streams. -/
structure SeparatingRatio (ν η : SigmaValuation X) (w : Ω → ℝ≥0∞)
    [IsFiniteValuation ν] [IsFiniteValuation η] : Prop extends ContinuousRatio ν η w where
  inj : Function.Injective w

theorem SeparatingRatio.rigid {ν η : SigmaValuation X} [IsFiniteValuation ν]
    [IsFiniteValuation η] {w : Ω → ℝ≥0∞} (h : SeparatingRatio ν η w)
    (faith : Random.IsFaithful ν) {e : L ≃o L} (a : Keeps ν e) (b : Keeps η e) :
    e = OrderIso.refl _ :=
  rigid_pair (matches_ordinary ν) (matches_ordinary η) faith h.cont.measurable h.inj h.law a b

namespace Tilt

def coordinate (x : Ω) : ℝ≥0∞ :=
  ENNReal.ofReal (cantorSetHomeomorphNatToBool.symm x).val

theorem continuous_coordinate : Continuous coordinate :=
  ENNReal.continuous_ofReal.comp (continuous_subtype_val.comp
    cantorSetHomeomorphNatToBool.symm.continuous)

theorem coordinate_le (x : Ω) : coordinate x ≤ 1 :=
  (ENNReal.ofReal_le_ofReal (cantorSet_subset_unitInterval
    (cantorSetHomeomorphNatToBool.symm x).property).2).trans_eq ENNReal.ofReal_one

theorem inj_coordinate : Function.Injective coordinate := by
  intro x y eq
  exact cantorSetHomeomorphNatToBool.symm.injective (Subtype.ext
    ((ENNReal.ofReal_eq_ofReal_iff
      (cantorSet_subset_unitInterval (cantorSetHomeomorphNatToBool.symm x).property).1
      (cantorSet_subset_unitInterval (cantorSetHomeomorphNatToBool.symm y).property).1).mp eq))

/-- The tilt can be chosen for any positive real tolerance. -/
theorem weight (ρ : Measure Ω) [IsProbabilityMeasure ρ] {ε : ℝ≥0∞}
    (nz : ε ≠ 0) (fin : ε ≠ ⊤) :
    ∃ w : Ω → ℝ≥0∞, Continuous w ∧ Function.Injective w ∧
      (∀ x, 1 ≤ (1 + ε) * w x) ∧ (∀ x, w x ≤ 1 + ε) ∧ IsProbabilityMeasure (ρ.withDensity w) := by
  let r (x : Ω) := 1 + ε * coordinate x
  have rc : Continuous r :=
    continuous_const.add ((ENNReal.continuous_const_mul fin).comp continuous_coordinate)
  have ri : Function.Injective r := fun _ _ eq => inj_coordinate
    ((ENNReal.mul_right_inj nz fin).mp ((ENNReal.add_right_inj ENNReal.one_ne_top).mp eq))
  have low (x : Ω) : 1 ≤ r x := le_self_add
  have high (x : Ω) : r x ≤ 1 + ε :=
    add_le_add le_rfl ((mul_le_mul_right (coordinate_le x) ε).trans_eq (mul_one _))
  let z := ∫⁻ x, r x ∂ρ
  have zl : 1 ≤ z := by
    simpa only [lintegral_const,measure_univ,mul_one] using
      (lintegral_mono (μ := ρ) (f := fun _ => 1) (g := r) low)
  have zh : z ≤ 1 + ε := by
    simpa only [lintegral_const,measure_univ,mul_one] using
      (lintegral_mono (μ := ρ) (f := r) (g := fun _ => 1 + ε) high)
  have zn := one_pos.trans_le zl |>.ne'
  have zf := ne_top_of_le_ne_top (ENNReal.add_ne_top.mpr ⟨ENNReal.one_ne_top,fin⟩) zh
  let w (x) := z⁻¹ * r x
  refine ⟨w,(ENNReal.continuous_const_mul (ENNReal.inv_ne_top.mpr zn)).comp rc,
    fun _ _ eq => ri ((ENNReal.mul_right_inj (ENNReal.inv_ne_zero.mpr zf)
      (ENNReal.inv_ne_top.mpr zn)).mp eq),fun x => ?_,fun x => ?_,⟨?_⟩⟩
  · have eq : z * w x = r x := ENNReal.mul_inv_cancel_left zn zf
    exact ((low x).trans eq.ge).trans (mul_le_mul_left zh _)
  · exact (ENNReal.inv_mul_le_iff zn zf).mpr
      ((high x).trans ((one_mul _).ge.trans (mul_le_mul_left zl _)))
  rw [withDensity_apply _ MeasurableSet.univ,Measure.restrict_univ]
  unfold w
  rw [lintegral_const_mul _ rc.measurable]
  exact ENNReal.inv_mul_cancel zn zf

end Tilt

/-- Starting from any faithful probability law, a second faithful law
can be arbitrarily close and still force joint rigidity. -/
theorem exists_separating_ratio (ν : SigmaValuation X) [IsProbabilityValuation ν]
    (faith : Random.IsFaithful ν) {ε : ℝ≥0∞} (nz : ε ≠ 0) (fin : ε ≠ ⊤) :
    ∃ (η : SigmaValuation X) (_ : IsProbabilityValuation η) (w : Ω → ℝ≥0∞),
      Random.IsFaithful η ∧ SeparatingRatio ν η w ∧
      ∀ Z, ν.outerSub Z ≤ (1 + ε) * η.outerSub Z ∧
        η.outerSub Z ≤ (1 + ε) * ν.outerSub Z := by
  let ρ := ordinary ν
  obtain ⟨w,cont,inj,low,high,prob⟩ := Tilt.weight ρ nz fin
  have ac := (withDensity_absolutelyContinuous ρ w).trans (ordinary_ac ν)
  let η := localLaw (ρ.withDensity w) ac
  have h : Matches η (ρ.withDensity w) := matches_localLaw _ _
  have hn : 1 + ε ≠ 0 := by simp
  have hf : 1 + ε ≠ ⊤ := ENNReal.add_ne_top.mpr ⟨ENNReal.one_ne_top,fin⟩
  have pos (x) : w x ≠ 0 := by
    intro eq
    exact one_ne_zero (bot_unique (show (1 : ℝ≥0∞) ≤ 0 by simpa [eq] using low x))
  refine ⟨η,inferInstance,w,h.faithful_iff.mpr ?_,⟨⟨cont,pos,fun x =>
    ne_top_of_le_ne_top hf (high x),h.measure_eq (matches_ordinary _)⟩,inj⟩,fun Z => ⟨?_,?_⟩⟩
  · exact ((matches_ordinary ν).faithful_iff.mp faith).trans
      (withDensity_absolutelyContinuous' cont.measurable.aemeasurable (Eventually.of_forall pos))
  · apply (matches_ordinary ν).le_mul h hn hf _ Z
    have cmp : ρ.withDensity 1 ≤ ρ.withDensity ((1 + ε) • w) :=
      withDensity_mono (Eventually.of_forall low)
    rwa [withDensity_one,withDensity_smul _ cont.measurable] at cmp
  apply h.le_mul (matches_ordinary ν) hn hf _ Z
  have cmp : ρ.withDensity w ≤ ρ.withDensity (fun _ => 1 + ε) :=
    withDensity_mono (Eventually.of_forall high)
  rwa [withDensity_const] at cmp

end
end CantorSpace.ClosedNull
