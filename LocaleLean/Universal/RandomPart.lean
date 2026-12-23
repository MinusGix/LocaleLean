/-
Copyright (c) 2026 LocaleLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LocaleLean contributors
-/
import LocaleLean.Measure.AlmostEverywhere
import LocaleLean.Regularity
import LocaleLean.Universal.Budget
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic

/-! # The part of a universal prior that does not depend on the machine

Let `C` be a class of laws and let `M` be universal for it: a member of `C` that dominates every
member up to a constant. Two universal laws can differ by any bounded factor. Their random parts are
the same.

* `aeSub_universal`: the random part of `M` is the join of the random parts of all members of `C`.
  The right side mentions no universal law and no machine. `ran_universal` says this for `Ran`.
* `singleton_le_aeSub`: a sequence is a point of the random part iff it has positive mass.
* `aeSub_eq_points_sup`, `pointless_part`: the random part is the set of these points, joined with a
  part that has no points at all.
* `point_iff_loss_bounded`: for a law on sequences of bits, that is so iff the predictor's total
  loss on the sequence is finite. So the points of the random part are the worlds that can be
  learned at a finite price. By `point_iff_loss_bounded_of_universal` the answer is the same for all
  universal laws, although the price is not.

The laws are measures on infinite sequences. A semimeasure that loses mass has to be read as a
measure on sequences that may stop.
-/

open scoped ENNReal
open TopologicalSpace MeasureTheory SigmaSublocale SigmaValuation Finset Filter

namespace Universal
section General
variable {X : Type*} [TopologicalSpace X] [MeasurableSpace X] {μ ν : Measure X}

theorem aeSub_mono (h : μ ≪ ν) : aeSub μ ≤ aeSub ν := fun _ _ k => h.ae_le k

/-- `M` lies in the class and dominates every member up to a constant. -/
def IsUniversalLaw (C : Set (Measure X)) (M : Measure X) : Prop :=
  M ∈ C ∧ ∀ P ∈ C, ∃ c : ℝ≥0∞, c ≠ ∞ ∧ P ≤ c • M

omit [TopologicalSpace X] in
theorem IsUniversalLaw.ac {C : Set (Measure X)} {M P : Measure X} (hM : IsUniversalLaw C M)
    (hP : P ∈ C) : P ≪ M := by
  obtain ⟨c, -, h⟩ := hM.2 P hP
  exact Measure.absolutelyContinuous_of_le_smul h

/-- **The random part of a universal law is the join of the random parts of all laws in the
class.** -/
theorem aeSub_universal {C : Set (Measure X)} {M : Measure X} (hM : IsUniversalLaw C M) :
    aeSub M = ⨆ P ∈ C, aeSub P :=
  le_antisymm (_root_.le_iSup₂ (f := fun P (_ : P ∈ C) => aeSub P) M hM.1)
    (_root_.iSup₂_le fun _ hP => aeSub_mono (hM.ac hP))

/-- Two machines give the same random part. -/
theorem aeSub_eq_of_universal {C : Set (Measure X)} {M N : Measure X} (hM : IsUniversalLaw C M)
    (hN : IsUniversalLaw C N) : aeSub M = aeSub N :=
  (aeSub_universal hM).trans (aeSub_universal hN).symm

/-- A mixture of laws, such as Solomonoff's sum over all programs, has the join of their random
parts. -/
theorem aeSub_sum {ι : Type*} [Countable ι] (P : ι → Measure X) :
    aeSub (Measure.sum P) = ⨆ i, aeSub (P i) := by
  refine le_antisymm (fun U V h => ?_) (_root_.iSup_le fun i => aeSub_mono
    (Measure.absolutelyContinuous_sum_right i .rfl))
  exact Measure.ae_sum_iff.mpr fun i => (_root_.le_iSup (fun i => aeSub (P i)) i) U V h

/-- **The points of the random part are the points of positive mass.** -/
theorem singleton_le_aeSub [T1Space X] {x : X} : ofSet {x} ≤ aeSub μ ↔ μ {x} ≠ 0 := by
  constructor
  · intro h k
    have e : (aeSub μ).rel ⊤ ⟨{x}ᶜ, isOpen_compl_singleton⟩ := by
      filter_upwards [compl_mem_ae_iff.mpr k] with y hy using ⟨fun _ => hy, fun _ => trivial⟩
    exact (h _ _ e x rfl).mp trivial rfl
  · rintro h U V k y rfl
    by_contra bad
    exact h (measure_mono_null (Set.singleton_subset_iff.mpr bad) k)

omit [TopologicalSpace X] in
/-- Only countably many points have positive mass. -/
theorem countable_atoms [MeasurableSingletonClass X] (μ : Measure X) [SFinite μ] :
    {x | μ {x} ≠ 0}.Countable := by
  have := Measure.countable_meas_pos_of_disjoint_iUnion (μ := μ) (As := fun x : X => {x})
    (fun x => measurableSet_singleton x) fun x y h => Set.disjoint_singleton.mpr h
  exact this.mono fun x hx => pos_iff_ne_zero.mpr hx

/-- **Points and randomness.** The random part is the join of the set of its points and of a part
without points. -/
theorem aeSub_eq_points_sup [T1Space X] [MeasurableSingletonClass X] [SFinite μ] :
    aeSub μ = ofSet {x | μ {x} ≠ 0} ⊔ aeSub (μ.restrict {x | μ {x} ≠ 0}ᶜ) := by
  refine le_antisymm (fun U V h => ?_) (sup_le ?_ (aeSub_restrict_le _ _))
  · have k := (ae_restrict_iff' (countable_atoms μ).measurableSet.compl).mp h.2
    filter_upwards [k] with x hx
    by_cases a : μ {x} ≠ 0
    · exact h.1 x a
    · exact hx a
  · exact ofSet_le_iff_singleton.mpr fun x hx => singleton_le_aeSub.mpr hx

theorem pointless_part [T1Space X] [MeasurableSingletonClass X] (x : X) :
    ¬ ofSet {x} ≤ aeSub (μ.restrict {x | μ {x} ≠ 0}ᶜ) := by
  rw [singleton_le_aeSub, not_not, Measure.restrict_apply (measurableSet_singleton x)]
  by_cases h : μ {x} = 0
  · exact measure_mono_null Set.inter_subset_left h
  · convert measure_empty (μ := μ)
    exact Set.eq_empty_of_forall_notMem fun y hy => hy.2 (Set.mem_singleton_iff.mp hy.1 ▸ h)

/-- In Simpson's terms: on a regular second countable space, `Ran M` is the join of the random parts
`Ran P` of all laws in the class. -/
theorem ran_universal [BorelSpace X] [RegularSpace X] [SecondCountableTopology X]
    {C : Set (Measure X)} (fin : ∀ P ∈ C, IsFiniteMeasure P) {M : Measure X}
    (hM : IsUniversalLaw C M) :
    haveI := fin M hM.1
    Random.ran (ofMeasure M) = ⨆ P : C, haveI := fin P P.2; Random.ran (ofMeasure P.1) := by
  have := fin M hM.1
  rw [← aeSub_eq_ran M RegularFitted.isFitted_opens, aeSub_universal hM, _root_.iSup_subtype']
  refine _root_.iSup_congr fun P => ?_
  have := fin P P.2
  exact aeSub_eq_ran P.1 RegularFitted.isFitted_opens

end General

/-! ### Sequences of bits -/

/-- The sequences that begin with the word `x`. -/
def cyl (x : List Bool) : Set (ℕ → Bool) := {ω | pre ω x.length = x}

theorem mem_cyl_pre {ω η : ℕ → Bool} {n : ℕ} : η ∈ cyl (pre ω n) ↔ ∀ i < n, η i = ω i := by
  simp only [cyl, Set.mem_ofPred_eq, length_pre]
  exact ⟨pre_inj, pre_congr⟩

theorem cyl_append (x : List Bool) (b : Bool) : cyl (x ++ [b]) = cyl x ∩ {ω | ω x.length = b} := by
  ext ω
  simp only [cyl, Set.mem_ofPred_eq, Set.mem_inter_iff, List.length_append, List.length_singleton,
    pre_succ]
  rw [List.append_eq_append_iff_of_size_eq_left (by simp)]
  simp

theorem measurableSet_bit (i : ℕ) (b : Bool) : MeasurableSet {ω : ℕ → Bool | ω i = b} :=
  (measurable_pi_apply (X := fun _ : ℕ => Bool) i) (measurableSet_singleton b)

theorem measurableSet_cyl (x : List Bool) : MeasurableSet (cyl x) := by
  induction x using List.reverseRecOn with
  | nil => simp [cyl]
  | append_singleton x b ih =>
    rw [cyl_append]
    exact ih.inter (measurableSet_bit _ b)

/-- A probability law on sequences, seen as a semimeasure. -/
noncomputable def ofLaw (μ : Measure (ℕ → Bool)) [IsProbabilityMeasure μ] : Semimeasure where
  mass x := μ.real (cyl x)
  nonneg _ := measureReal_nonneg
  le_one := measureReal_le_one
  split x := by
    rw [cyl_append, cyl_append, ← measureReal_union]
    · exact measureReal_mono (Set.union_subset Set.inter_subset_left Set.inter_subset_left)
    · refine Set.disjoint_left.mpr fun ω h k => ?_
      exact Bool.false_ne_true (h.2.symm.trans k.2)
    · exact (measurableSet_cyl x).inter (measurableSet_bit _ true)

variable (μ : Measure (ℕ → Bool)) [IsProbabilityMeasure μ]

theorem tendsto_mass (ω : ℕ → Bool) :
    Tendsto (fun n => (ofLaw μ).mass (pre ω n)) atTop (nhds (μ.real {ω})) := by
  have e : ⋂ n, cyl (pre ω n) = {ω} := by
    ext η
    simp only [Set.mem_iInter, mem_cyl_pre, Set.mem_singleton_iff]
    exact ⟨fun h => funext fun i => h (i + 1) i (Nat.lt_succ_self i), fun h _ _ _ => h ▸ rfl⟩
  have anti : Antitone fun n => cyl (pre ω n) := fun m n h η hη =>
    mem_cyl_pre.mpr fun i hi => mem_cyl_pre.mp hη i (hi.trans_le h)
  have k := tendsto_measure_iInter_atTop (μ := μ)
    (fun n => (measurableSet_cyl (pre ω n)).nullMeasurableSet) anti ⟨0, MeasureTheory.measure_ne_top _ _⟩
  rw [e] at k
  exact (ENNReal.tendsto_toReal (MeasureTheory.measure_ne_top _ _)).comp k

theorem mass_singleton_le (ω : ℕ → Bool) (n : ℕ) :
    μ.real {ω} ≤ (ofLaw μ).mass (pre ω n) :=
  measureReal_mono (Set.singleton_subset_iff.mpr (mem_cyl_pre.mpr fun _ _ => rfl))

/-- **A world is a point of the random part iff it is learned at a finite price.** The first
condition on the right says that the world is never ruled out. -/
theorem point_iff_loss_bounded (ω : ℕ → Bool) : ofSet {ω} ≤ aeSub μ ↔
    (∀ n, 0 < (ofLaw μ).mass (pre ω n)) ∧
      ∃ B, ∀ N, ∑ t ∈ range N, (ofLaw μ).loss ω t ≤ B := by
  rw [singleton_le_aeSub, ← measureReal_ne_zero_iff (MeasureTheory.measure_ne_top _ _)]
  constructor
  · intro h
    have pos : 0 < μ.real {ω} := measureReal_nonneg.lt_of_ne h.symm
    refine ⟨fun n => pos.trans_le (mass_singleton_le μ ω n),
      Real.log ((ofLaw μ).mass (pre ω 0) / μ.real {ω}), fun N => ?_⟩
    rw [range_eq_Ico]
    exact Semimeasure.sum_loss_le pos (mass_singleton_le μ ω) 0 N
  · rintro ⟨pos, B, hB⟩
    have low (N : ℕ) : (ofLaw μ).mass (pre ω 0) * Real.exp (-B) ≤ (ofLaw μ).mass (pre ω N) := by
      have h := hB N
      rw [range_eq_Ico, Semimeasure.sum_loss pos (Nat.zero_le N)] at h
      rw [← Real.log_le_log_iff (mul_pos (pos 0) (Real.exp_pos _)) (pos N),
        Real.log_mul (pos 0).ne' (Real.exp_pos _).ne', Real.log_exp]
      linarith
    exact ((mul_pos (pos 0) (Real.exp_pos _)).trans_le
      (ge_of_tendsto' (tendsto_mass μ ω) low)).ne'

/-- **Which worlds are learned at a finite price does not depend on the machine.** They are the
worlds that some law in the class gives positive mass. -/
theorem point_iff_loss_bounded_of_universal {C : Set (Measure (ℕ → Bool))}
    (hM : IsUniversalLaw C μ) (ω : ℕ → Bool) :
    ((∀ n, 0 < (ofLaw μ).mass (pre ω n)) ∧
      ∃ B, ∀ N, ∑ t ∈ range N, (ofLaw μ).loss ω t ≤ B) ↔ ∃ P ∈ C, P {ω} ≠ 0 := by
  rw [← point_iff_loss_bounded, singleton_le_aeSub]
  exact ⟨fun h => ⟨μ, hM.1, h⟩, fun ⟨P, hP, h⟩ k => h (hM.ac hP k)⟩

end Universal
