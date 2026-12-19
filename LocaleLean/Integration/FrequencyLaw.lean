/-
Copyright (c) 2026 LocaleLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LocaleLean contributors
-/

import LocaleLean.Integration.CoinFrequency
import LocaleLean.Integration.BorelCantelli
import LocaleLean.Integration.RandomCantor

/-! # Which part of the strong law holds exactly on Ran?

Every tail contains a frequency arbitrarily close to the bias, as an
actual cover of the random locale. Persistent deviations have zero
mass. The latter estimate survives every measure-preserving refinement.
-/

open MeasureTheory Filter TopologicalSpace SigmaCompleteLattice SigmaValuation
open SigmaSublocale (IsFitted openSub)
open scoped LocaleIntegral ENNReal Topology
namespace CantorSpace.Frequency
open LocaleLean.Integration TailLaw
noncomputable section

variable (m : Measure Bool) [IsProbabilityMeasure m]

def law := SigmaValuation.ofMeasure (streams m)

instance : IsProbabilityValuation (law m) where
  measure_top := by
    change streams m ((⊤ : Opens (ℕ → Bool)) : Set _) = 1
    rw [Opens.coe_top, measure_univ]

/-- A finite observation of accuracy better than ε around p. -/
def near (p ε : ℝ) (n : ℕ) : Opens (ℕ → Bool) :=
  ⟨{x | |frequency n x - p| < ε}, isOpen_lt
    ((continuous_frequency n).sub continuous_const).abs continuous_const⟩

/-- A finite observation of an error strictly larger than ε. -/
def far (p ε : ℝ) (n : ℕ) : Opens (ℕ → Bool) :=
  ⟨{x | ε < |frequency n x - p|}, isOpen_lt continuous_const
    ((continuous_frequency n).sub continuous_const).abs⟩

theorem mem_after {x : ℕ → Bool} {E : ℕ → Opens (ℕ → Bool)} {N : ℕ} :
    x ∈ after E N ↔ ∃ i, x ∈ E (i + N) := by
  change x ∈ (⨆ i, E (i + N)) ↔ _
  exact Opens.mem_iSup

variable {ε : ℝ}

theorem full_near (he : 0 < ε) (N : ℕ) :
    law m (after (near (bias m) ε) N) = 1 := by
  change streams m (↑(after (near (bias m) ε) N) : Set _) = 1
  rw [← measure_univ (μ := streams m)]
  apply measure_congr
  filter_upwards [strong_law m] with x hx
  refine iff_of_true (mem_after.mpr ?_) trivial
  obtain ⟨n, hn⟩ := eventually_atTop.mp (Metric.tendsto_nhds.mp hx ε he)
  have a := hn (n + N) (Nat.le_add_right _ _)
  rw [Real.dist_eq] at a
  exact ⟨n, a⟩

/-- Arbitrarily late successes hold everywhere on Ran. -/
theorem ran_near (he : 0 < ε) :
    Random.ran (law m) ≤ infinitelyOften (near (bias m) ε) := by
  apply SigmaSublocale.le_iInf
  intro n
  rw [Random.ran_le_openSub_iff _ opens_isFitted, full_near m he,
    IsProbabilityValuation.measure_top]

theorem tendsto_far (he : 0 < ε) :
    Tendsto (fun n => law m (after (far (bias m) ε) n)) atTop (𝓝 0) := by
  let E := far (bias m) ε
  let S := fun n => (↑(after E n) : Set (ℕ → Bool))
  have hz : streams m (⋂ n, S n) = 0 := by
    apply measure_eq_zero_iff_ae_notMem.mpr
    filter_upwards [strong_law m] with x hx
    obtain ⟨n, hn⟩ := eventually_atTop.mp (Metric.tendsto_nhds.mp hx ε he)
    intro h
    obtain ⟨i, hi⟩ := mem_after.mp (Set.mem_iInter.mp h n)
    have lt := hn (i + n) (Nat.le_add_left _ _)
    rw [Real.dist_eq] at lt
    exact lt.not_ge (le_of_lt hi)
  have t := tendsto_measure_iInter_atTop (μ := streams m) (s := S)
    (fun n => (after E n).isOpen.measurableSet.nullMeasurableSet)
    (fun _ _ h => after_antitone E h) ⟨0, measure_ne_top _ _⟩
  rw [hz] at t
  exact t

theorem far_null_of_map {Y : Type*} [SigmaFrame Y] (ν : SigmaValuation Y)
    [IsFiniteValuation ν] (fit : IsFitted Y) (b : Opens (ℕ → Bool) →σ Y)
    (hb : ∀ U, ν (b U) = law m U) (he : 0 < ε) :
    ν.outerSub (SigmaSublocale.iInf fun N =>
      openSub (b (after (far (bias m) ε) N))) = 0 := by
  have a : Antitone fun n => b (after (far (bias m) ε) n) :=
    fun _ _ h => b.monotone (after_antitone _ h)
  rw [mass_decreasing ν fit a]
  apply le_zero_iff.mp
  apply ge_of_tendsto' (tendsto_far m he)
  intro i
  exact (iInf_le _ i).trans_eq (hb _)

theorem far_null (he : 0 < ε) :
    (law m).outerSub (infinitelyOften (far (bias m) ε)) = 0 :=
  far_null_of_map m (law m) opens_isFitted SigmaFrameHom.id (fun _ => rfl) he

theorem full_support (supp : ∀ b, m {b} ≠ 0) (U : Opens (ℕ → Bool)) (hu : law m U = 0) :
    U = ⊥ := by
  apply bot_unique
  intro x hx
  obtain ⟨s, t, ht, hs⟩ := isOpen_pi_iff.mp U.isOpen _ hx
  have sub : (cylinder s x).elt ≤ U := by
    intro y hy
    apply hs
    intro i hi
    rw [(mem_cylinder _ _ _).mp hy i hi]
    exact (ht i hi).2
  have hp : law m (cylinder s x).elt ≠ 0 := by
    change streams m (Set.pi (s : Set ℕ) (fun i => {x i})) ≠ 0
    rw [streams, Measure.infinitePi_pi _ (by intros; measurability)]
    exact Finset.prod_ne_zero_iff.mpr fun i _ => supp (x i)
  exact (hp (le_zero_iff.mp (((law m).mono sub).trans hu.le))).elim

theorem fair_bias : bias fairCoin = 1 / 2 := by
  rw [bias, measureReal_def, fairCoin_singleton, ENNReal.toReal_inv]
  norm_num

end
end CantorSpace.Frequency
