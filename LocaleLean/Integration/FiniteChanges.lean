/-
Copyright (c) 2026 LocaleLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LocaleLean contributors
-/
import LocaleLean.Integration.NullSymmetry
import Mathlib.Probability.Independence.InfinitePi
import Mathlib.Probability.Independence.ZeroOne

/-! # Saturating a set of streams under finite changes

Saturation preserves even outer nullity, by countably many bit flips.
For a positive measurable set the same operation gives a conull set
by Kolmogorov's zero-one law. Both facts enter the comparison of
classical null additivity with covers of the random locale.
-/

namespace CantorSpace.FiniteChanges
open Filter MeasureTheory ProbabilityTheory NullPieces.Toggle
noncomputable section
local notation "Ω" => ℕ → Bool
local notation "m" => cantorMeasure

/-- All streams that agree eventually with some member of A. -/
def saturate (A : Set Ω) : Set Ω := {x | ∃ y ∈ A, x =ᶠ[atTop] y}

theorem subset_saturate (A : Set Ω) : A ⊆ saturate A :=
  fun x hx => ⟨x, hx, EventuallyEq.rfl⟩

theorem mem_saturate_iff {x y : Ω} (eq : x =ᶠ[atTop] y) (A : Set Ω) :
    x ∈ saturate A ↔ y ∈ saturate A := by
  constructor
  · rintro ⟨z,hz,h⟩
    exact ⟨z,hz,eq.symm.trans h⟩
  rintro ⟨z,hz,h⟩
  exact ⟨z,hz,eq.trans h⟩

theorem saturate_eq (A : Set Ω) :
    saturate A = ⋃ s : Finset ℕ, bits (↑s) ⁻¹' A := by
  classical
  ext x
  rw [Set.mem_iUnion]
  constructor
  · rintro ⟨y,hy,e⟩
    obtain ⟨n,h⟩ := eventually_atTop.mp e
    let s := (Finset.range n).filter fun i => x i ≠ y i
    have eq : bits (↑s) x = y := by
      funext i
      rw [bits_apply]
      by_cases hi : i < n
      · simp only [Finset.mem_coe, s, Finset.mem_filter, Finset.mem_range, hi, true_and]
        cases x i <;> cases y i <;> simp
      simp [s, hi, h i (le_of_not_gt hi)]
    exact ⟨s, show bits (↑s) x ∈ A from eq.symm ▸ hy⟩
  rintro ⟨s,h⟩
  refine ⟨_, h, eventually_atTop.mpr ⟨s.sup id + 1, ?_⟩⟩
  intro i hi
  have miss : i ∉ s := fun he => Nat.not_succ_le_self _ (hi.trans (Finset.le_sup (f := id) he))
  simp [bits_apply,miss]

theorem saturate_null {A : Set Ω} (h : m A = 0) : m (saturate A) = 0 := by
  rw [saturate_eq]
  apply measure_iUnion_null
  intro s
  exact (show MeasurePreserving (bits (↑s)) m m from
    ⟨(bits (↑s)).continuous.measurable, bits_measure _⟩).preimage_null h

theorem saturate_measurable {A : Set Ω} (h : MeasurableSet A) :
    MeasurableSet (saturate A) := by
  rw [saturate_eq]
  exact MeasurableSet.iUnion fun s => (bits (↑s)).continuous.measurable h

private abbrev coord (i : ℕ) : MeasurableSpace Ω :=
  MeasurableSpace.comap (fun x : Ω => x i) inferInstance

private theorem tail {A : Set Ω} (h : MeasurableSet A) :
    MeasurableSet[limsup coord atTop] (saturate A) := by
  rw [limsup_eq_iInf_iSup_of_nat, MeasurableSpace.measurableSet_iInf]
  intro n
  let chop (x : Ω) (i : ℕ) := if i ≥ n then x i else false
  have fixed : chop ⁻¹' saturate A = saturate A := by
    ext x
    exact mem_saturate_iff (eventually_atTop.mpr ⟨n, fun i hi => ite_eq_left hi⟩) _
  have meas : Measurable[⨆ i ≥ n, coord i] chop := by
    apply (@measurable_pi_iff Ω ℕ (fun _ => Bool) (⨆ i ≥ n, coord i) _ chop).mpr
    intro i
    by_cases hi : i ≥ n
    · simp only [chop, ite_eq_left hi]
      exact (@measurable_iff_comap_le Ω Bool (⨆ j ≥ n, coord j) _ (fun x => x i)).mpr
        (le_iSup₂_of_le i hi le_rfl)
    simp only [chop, ite_eq_right hi]
    exact measurable_const
  exact fixed ▸ meas (saturate_measurable h)

theorem saturate_conull {A : Set Ω} (h : MeasurableSet A) (ne : m A ≠ 0) :
    ∀ᵐ x ∂m, x ∈ saturate A := by
  have ind : iIndep coord m := by
    have h' : iIndepFun (fun (i : ℕ) (x : Ω) => x i) m :=
      iIndepFun_infinitePi (P := fun _ : ℕ => fairCoin) (X := fun _ (b : Bool) => b)
        (fun _ => measurable_id)
    exact h'
  have one := (measure_zero_or_one_of_measurableSet_limsup_atTop
    (s := coord) (fun i => measurable_iff_comap_le.mp (measurable_pi_apply i))
    ind (tail h)).resolve_left
    (fun e => ne (measure_mono_null (subset_saturate A) e))
  rw [ae_iff]
  change m (saturate A)ᶜ = 0
  rw [measure_compl (saturate_measurable h) (measure_ne_top _ _), measure_univ, one, tsub_self]

end
end CantorSpace.FiniteChanges
