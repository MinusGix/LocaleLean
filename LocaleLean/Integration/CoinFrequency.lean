/-
Copyright (c) 2026 LocaleLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LocaleLean contributors
-/

module

public import Mathlib.Probability.StrongLaw
public import Mathlib.Probability.Independence.InfinitePi
public import Mathlib.Probability.Distributions.Bernoulli

/-! # Frequency of heads for an arbitrary coin law

The only probabilistic input for the frequency example is mathlib's
strong law for the coordinate projections under the product measure.
-/

open ProbabilityTheory MeasureTheory Filter
open scoped Topology ENNReal unitInterval
namespace CantorSpace.Frequency
noncomputable section

public def bit : Bool → ℝ := ({true} : Set Bool).indicator 1

/-- Stage n uses n flips. At stage zero the quotient is defined to be zero. -/
public def frequency (n : ℕ) (x : ℕ → Bool) : ℝ :=
  (∑ i ∈ Finset.range n, bit (x i)) / n

public theorem continuous_frequency (n : ℕ) : Continuous (frequency n) :=
  (continuous_finsetSum _ (fun i _ => (continuous_of_discreteTopology (f := bit)).comp
    (continuous_apply i))).div_const _

variable (m : Measure Bool) [IsProbabilityMeasure m]

public abbrev streams := Measure.infinitePi (fun _ : ℕ => m)
public def bias (m : Measure Bool) := m.real {true}

public theorem strong_law :
    ∀ᵐ x ∂streams m, Tendsto (fun n => frequency n x) atTop (𝓝 (bias m)) := by
  let X (i : ℕ) (x : ℕ → Bool) := bit (x i)
  have mb : Measurable bit := measurable_of_countable _
  have indep : iIndepFun X (streams m) :=
    iIndepFun_infinitePi (P := fun _ : ℕ => m) (X := fun _ => bit) (fun _ => mb)
  have ev (i : ℕ) : MeasurePreserving (fun x : ℕ → Bool => x i) (streams m) m :=
    measurePreserving_eval_infinitePi (fun _ : ℕ => m) i
  have identical (i : ℕ) : IdentDistrib (X i) (X 0) (streams m) (streams m) := by
    have id : IdentDistrib (fun x : ℕ → Bool => x i) (fun x => x 0) (streams m) (streams m) :=
      ⟨(ev i).measurable.aemeasurable, (ev 0).measurable.aemeasurable,
        (ev i).map_eq.trans (ev 0).map_eq.symm⟩
    exact id.comp mb
  have bi : Integrable bit m :=
    (integrable_const (1 : ℝ)).indicator (measurableSet_singleton true)
  have integrable : Integrable (X 0) (streams m) := (ev 0).integrable_comp_of_integrable bi
  have mean : (∫ x, X 0 x ∂streams m) = bias m := by
    have eq := integral_map (μ := streams m) (ev 0).measurable.aemeasurable mb.aestronglyMeasurable
    rw [(ev 0).map_eq] at eq
    exact eq.symm.trans (integral_indicator_one (measurableSet_singleton true))
  have s := strong_law_ae_real X integrable (fun _ _ h => indep.indepFun h) identical
  rw [mean] at s
  exact s

public def coin (p : I) : Measure Bool := bernoulliMeasure true false p

public instance coin_probability (p : I) : IsProbabilityMeasure (coin p) :=
  inferInstanceAs (IsProbabilityMeasure (bernoulliMeasure true false p))

public theorem coin_bias (p : I) : bias (coin p) = (p : ℝ) :=
  bernoulliMeasure_real_apply_of_mem_of_notMem p (measurableSet_singleton true)
    rfl (by simp)

public theorem coin_support (p : I) (lo : 0 < (p : ℝ)) (hi : (p : ℝ) < 1) (b : Bool) :
    coin p {b} ≠ 0 := by
  suffices 0 < (coin p).real {b} by
    exact fun e => this.ne' (by rw [measureReal_def, e, ENNReal.toReal_zero])
  cases b
  · rw [coin, bernoulliMeasure_real_apply_of_notMem_of_mem p (measurableSet_singleton false)
      (by simp) rfl]
    exact sub_pos.mpr hi
  · exact lo.trans_eq (coin_bias p).symm

end
end CantorSpace.Frequency
