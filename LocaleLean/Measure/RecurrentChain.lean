/-
Copyright (c) 2026 LocaleLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LocaleLean contributors
-/
import LocaleLean.Measure.BernoulliShift

/-! # Markov chains, subharmonic functions and recurrence

A Markov chain on a countable set `S` is driven by independent samples
`ω 0, ω 1, …` from a law `m`: in state `s`, read a sample `a` and go to `φ a s`.
Carry the unread samples along, and the chain becomes one map
`(ω, s) ↦ (shift ω, φ (ω 0) s)`, called `chain φ`.

Three conditions are equivalent (`trivial_iff_liouville`,
`trivial_iff_visits`):

* a measurable set that `chain φ` sends into itself is null or has null complement;
* a function `h : S → [0, 1]` with `h s ≤ ∫ h (φ a s) dm` is constant;
* from every state, almost surely every state is visited.

A set that the chain cannot leave gives such a function `h`, its measure
over each state. Conversely, staying where `h > θ` forever has probability at
least `h s - θ` when the chain starts at `s`. No martingale theory is used.
-/

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal

namespace MarkovChain
variable {α S : Type*}

/-- Drop the first sample. -/
def tail (ω : ℕ → α) : ℕ → α := fun n => ω (n + 1)

/-- Put one sample in front. -/
def cons (a : α) (ω : ℕ → α) : ℕ → α := fun n => n.casesOn a ω

@[simp] theorem cons_zero (a : α) (ω : ℕ → α) : cons a ω 0 = a := rfl
@[simp] theorem cons_succ (a : α) (ω : ℕ → α) (n : ℕ) : cons a ω (n + 1) = ω n := rfl
@[simp] theorem tail_cons (a : α) (ω : ℕ → α) : tail (cons a ω) = ω := rfl

/-- One step of the chain, together with the unread samples. -/
def chain (φ : α → S → S) (z : (ℕ → α) × S) : (ℕ → α) × S := (tail z.1, φ (z.1 0) z.2)

variable [MeasurableSpace α]

theorem measurable_tail : Measurable (tail (α := α)) :=
  Measurable.of_eval fun n => measurable_pi_apply (n + 1)

theorem measurable_cons : Measurable fun p : α × (ℕ → α) => cons p.1 p.2 :=
  Measurable.of_eval fun n => by
    cases n with
    | zero => exact measurable_fst
    | succ n => exact (measurable_pi_apply n).comp measurable_snd

variable (m : Measure α) [IsProbabilityMeasure m]

/-- Independent samples from `m`. -/
noncomputable abbrev samples : Measure (ℕ → α) := BernoulliShift.samples m ℕ

/-- A sequence of samples is one sample followed by another sequence. -/
theorem map_cons : (m.prod (samples m)).map (fun p => cons p.1 p.2) = samples m := by
  classical
  refine Measure.eq_infinitePi _ fun s t mt => ?_
  let s' : Finset ℕ := (s.erase 0).image Nat.pred
  have pre : (fun p : α × (ℕ → α) => cons p.1 p.2) ⁻¹' Set.pi s t =
      (if 0 ∈ s then t 0 else univ) ×ˢ Set.pi s' (fun n => t (n + 1)) := by
    ext ⟨a, ω⟩
    simp only [mem_preimage, Set.mem_pi, mem_prod, s', Finset.coe_image, Finset.coe_erase,
      Finset.mem_coe, mem_image, mem_sdiff, mem_singleton_iff]
    constructor
    · intro h
      refine ⟨?_, ?_⟩
      · split
        · exact h 0 ‹_›
        · trivial
      · rintro n ⟨k, ⟨hk, nz⟩, rfl⟩
        obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero nz
        exact h (k + 1) hk
    · rintro ⟨h0, h1⟩ n hn
      cases n with
      | zero => rwa [ite_eq_left hn] at h0
      | succ n => exact h1 n ⟨n + 1, ⟨hn, n.succ_ne_zero⟩, rfl⟩
  have ms : MeasurableSet (Set.pi (s : Set ℕ) t) := .pi s.countable_toSet fun i _ => mt i
  rw [Measure.map_apply measurable_cons ms, pre, Measure.prod_prod,
    Measure.infinitePi_pi _ fun i _ => mt (i + 1)]
  have inj : Set.InjOn Nat.pred (s.erase 0 : Finset ℕ) := by
    intro x hx y hy e
    have := (Finset.mem_erase.mp hx).1
    have := (Finset.mem_erase.mp hy).1
    simp only [Nat.pred_eq_sub_one] at e
    omega
  have k : ∏ i ∈ s', m (t (i + 1)) = ∏ i ∈ s.erase 0, m (t i) := by
    rw [Finset.prod_image inj]
    refine Finset.prod_congr rfl fun i hi => ?_
    rw [Nat.pred_eq_sub_one, Nat.sub_add_cancel (Nat.pos_of_ne_zero (Finset.mem_erase.mp hi).1)]
  rw [k]
  split
  · exact Finset.mul_prod_erase s (fun i => m (t i)) ‹_›
  · rw [measure_univ, one_mul, Finset.erase_eq_of_notMem ‹_›]

/-- Condition on the first sample. -/
theorem samples_apply {A : Set (ℕ → α)} (mA : MeasurableSet A) :
    samples m A = ∫⁻ a, samples m {ω | cons a ω ∈ A} ∂m := by
  conv_lhs => rw [← map_cons m, Measure.map_apply measurable_cons mA,
    Measure.prod_apply (measurable_cons mA)]
  rfl

/-- If no outcome has a chance above `r < 1`, single sequences of samples are null. -/
theorem samples_no_atoms [MeasurableSingletonClass α] {r : ℝ≥0∞} (r1 : r < 1)
    (atom : ∀ a, m {a} ≤ r) : NullSingletonClass (samples m) := by
  have bound (n : ℕ) : ∀ ω : ℕ → α, samples m {ω} ≤ r ^ n := by
    induction n with
    | zero => exact fun ω => prob_le_one.trans_eq (pow_zero r).symm
    | succ n ih =>
      intro ω
      have e (a : α) : samples m {η | cons a η ∈ ({ω} : Set (ℕ → α))} ≤
          ({ω 0} : Set α).indicator (fun _ => r ^ n) a := by
        by_cases h : a = ω 0
        · rw [Set.indicator_of_mem h]
          refine (measure_mono fun η hη => ?_).trans (ih (tail ω))
          exact congrArg tail (show cons a η = ω from hη)
        · rw [Set.indicator_of_notMem h, le_zero_iff]
          refine measure_mono_null (t := ∅) (fun η hη => h ?_) measure_empty
          exact congrFun (show cons a η = ω from hη) 0
      rw [samples_apply m (measurableSet_singleton ω)]
      refine (lintegral_mono e).trans ?_
      rw [lintegral_indicator (measurableSet_singleton _), setLIntegral_const, pow_succ]
      gcongr
      exact atom _
  exact ⟨fun ω => le_zero_iff.mp (ge_of_tendsto' (ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one r1)
    fun n => bound n ω)⟩

variable [Countable S] [MeasurableSpace S] [MeasurableSingletonClass S] {φ : α → S → S}
  (mφ : ∀ s, Measurable fun a => φ a s)

include mφ in
theorem measurable_chain : Measurable (chain φ) :=
  measurable_from_prod_countable_left fun s =>
    (measurable_tail).prodMk ((mφ s).comp (measurable_pi_apply 0))

/-- The part of a set over one state. -/
abbrev slice (Z : Set ((ℕ → α) × S)) (s : S) : Set (ℕ → α) := {ω | (ω, s) ∈ Z}

omit [Countable S] [MeasurableSingletonClass S] in
theorem measurable_slice {Z : Set ((ℕ → α) × S)} (mZ : MeasurableSet Z) (s : S) :
    MeasurableSet (slice Z s) := measurable_prodMk_right mZ

include mφ in
/-- The chance to be in `Z` after one step. -/
theorem slice_preimage {Z : Set ((ℕ → α) × S)} (mZ : MeasurableSet Z) (s : S) :
    samples m (slice (chain φ ⁻¹' Z) s) = ∫⁻ a, samples m (slice Z (φ a s)) ∂m :=
  samples_apply m (measurable_slice (measurable_chain mφ mZ) s)

/-- The measure of samples and states. All states count equally. -/
noncomputable abbrev walkMeasure (S : Type*) [MeasurableSpace S] : Measure ((ℕ → α) × S) :=
  (samples m).prod Measure.count

theorem walkMeasure_eq_zero {Z : Set ((ℕ → α) × S)} (mZ : MeasurableSet Z) :
    walkMeasure m S Z = 0 ↔ ∀ s, samples m (slice Z s) = 0 := by
  rw [Measure.prod_apply_symm mZ, lintegral_count, tsum_eq_zero_iff]
  rfl

include mφ in
theorem quasi : QuasiMeasurePreserving (chain φ) (walkMeasure m S) (walkMeasure m S) := by
  refine ⟨(measurable_chain mφ).aemeasurable, Measure.AbsolutelyContinuous.mk fun Z mZ h => ?_⟩
  rw [Measure.map_apply (measurable_chain mφ) mZ, walkMeasure_eq_zero m (measurable_chain mφ mZ)]
  intro s
  rw [slice_preimage m mφ mZ]
  simp only [(walkMeasure_eq_zero m mZ).mp h, lintegral_zero]

variable (φ) in
/-- A set that the chain cannot leave is null or has null complement. -/
def Trivial : Prop := ∀ Z : Set ((ℕ → α) × S), MeasurableSet Z → MapsTo (chain φ) Z Z →
  walkMeasure m S Z = 0 ∨ walkMeasure m S Zᶜ = 0

omit [Countable S] [MeasurableSpace S] [MeasurableSingletonClass S] in
variable (φ) in
/-- Bounded functions that grow on average along the chain are constant. -/
def Liouville : Prop := ∀ h : S → ℝ≥0∞, (∀ s, h s ≤ 1) → (∀ s, h s ≤ ∫⁻ a, h (φ a s) ∂m) →
  ∀ s t, h s = h t

variable (φ) in
/-- From every state, almost surely every state is visited. -/
def Visits : Prop := ∀ s t, ∀ᵐ ω ∂samples m, ∃ n, ((chain φ)^[n] (ω, s)).2 = t

include mφ in
/-- A set of constant measure over each state that the chain cannot leave is
independent of the first samples, and so it is trivial. -/
theorem trivial_of_liouville (lio : Liouville m φ) : Trivial m φ := by
  intro Z mZ inv
  have sub : Z ⊆ chain φ ⁻¹' Z := inv
  obtain h | ⟨⟨s₀⟩⟩ := isEmpty_or_nonempty S
  · exact .inl (by rw [Set.eq_empty_of_isEmpty Z, measure_empty])
  let c := samples m (slice Z s₀)
  have hc (s) : samples m (slice Z s) = c :=
    lio (fun s => samples m (slice Z s)) (fun _ => prob_le_one)
      (fun s => (measure_mono (t := slice (chain φ ⁻¹' Z) s) fun ω h => sub h).trans_eq
        (slice_preimage m mφ mZ s)) s s₀
  -- up to measure zero the chain does not enter `Z` either
  have same (s) : slice Z s =ᵐ[samples m] slice (chain φ ⁻¹' Z) s := by
    refine ae_eq_of_subset_of_measure_ge (fun ω h => sub h) ?_
      (measurable_slice mZ s).nullMeasurableSet (measure_ne_top _ _)
    rw [slice_preimage m mφ mZ, hc]
    simp only [hc, lintegral_const, measure_univ, mul_one, le_refl]
  have past (n : ℕ) : ∀ s, ∀ A : Set (ℕ → α), MeasurableSet A →
      (∀ ω ω' : ℕ → α, (∀ i < n, ω i = ω' i) → ω ∈ A → ω' ∈ A) →
      samples m (slice Z s ∩ A) = c * samples m A := by
    induction n with
    | zero =>
      intro s A _ dep
      rcases A.eq_empty_or_nonempty with rfl | ⟨ω, h⟩
      · rw [inter_empty, measure_empty, mul_zero]
      · rw [show A = univ from eq_univ_of_forall fun ω' => dep ω ω' (fun _ h => absurd h
          (Nat.not_lt_zero _)) h, inter_univ, measure_univ, mul_one, hc]
    | succ n ih =>
      intro s A mA dep
      have mS := (measurable_slice (measurable_chain mφ mZ) s).inter mA
      rw [measure_congr ((same s).inter Filter.EventuallyEqSet.rfl), samples_apply m mS,
        samples_apply m mA, ← lintegral_const_mul]
      · refine lintegral_congr fun a => ?_
        refine ih (φ a s) {ω | cons a ω ∈ A} ((measurable_cons.comp measurable_prodMk_left) mA)
          fun ω ω' e h => dep _ _ (fun i hi => ?_) h
        cases i with
        | zero => rfl
        | succ i => exact e i (Nat.lt_of_succ_lt_succ hi)
      · exact measurable_measure_prodMk_left (measurable_cons mA)
  have ind (s) : (samples m).restrict (slice Z s) = c • samples m := by
    refine ext_of_generate_finite _ generateFrom_measurableCylinders.symm
      isPiSystem_measurableCylinders (fun A hA => ?_) ?_
    · obtain ⟨F, B, hB, rfl⟩ := (mem_measurableCylinders _).mp hA
      have mA : MeasurableSet (cylinder (α := fun _ : ℕ => α) F B) := .cylinder F hB
      rw [Measure.restrict_apply mA, inter_comm, _root_.smul_apply, smul_eq_mul]
      refine past (F.sup id + 1) s _ mA fun ω ω' e h => ?_
      have : F.restrict ω = F.restrict ω' := funext fun i =>
        e i (Nat.lt_succ_of_le (Finset.le_sup (f := id) i.2))
      rw [mem_cylinder] at h ⊢
      exact this ▸ h
    · rw [Measure.restrict_apply .univ, univ_inter, _root_.smul_apply, measure_univ, smul_eq_mul,
        mul_one, hc]
  have idem : c = c * c := by
    have k := congrArg (· (slice Z s₀)) (ind s₀)
    simp only [Measure.restrict_apply (measurable_slice mZ s₀), inter_self, _root_.smul_apply,
      smul_eq_mul] at k
    exact k
  rw [walkMeasure_eq_zero m mZ, walkMeasure_eq_zero m mZ.compl]
  by_cases z : c = 0
  · exact .inl fun s => (hc s).trans z
  · right
    intro s
    have one : c = 1 := ((ENNReal.mul_eq_left z (measure_ne_top _ _)).mp idem.symm)
    exact (prob_compl_eq_zero_iff (measurable_slice mZ s)).mpr ((hc s).trans one)

/-- States and samples for which `h` stays above `θ` for `n` steps. -/
def above (φ : α → S → S) (h : S → ℝ≥0∞) (θ : ℝ≥0∞) : ℕ → Set ((ℕ → α) × S)
  | 0 => {z | θ < h z.2}
  | n + 1 => {z | θ < h z.2} ∩ chain φ ⁻¹' above φ h θ n

section Above
variable {h : S → ℝ≥0∞} {θ : ℝ≥0∞}

include mφ in
theorem measurable_above (n : ℕ) : MeasurableSet (above φ h θ n) := by
  have z : MeasurableSet {z : (ℕ → α) × S | θ < h z.2} :=
    measurable_snd (Set.to_countable {s | θ < h s}).measurableSet
  induction n with
  | zero => exact z
  | succ n ih => exact z.inter (measurable_chain mφ ih)

omit [MeasurableSpace α] [Countable S] [MeasurableSpace S] [MeasurableSingletonClass S] in
theorem above_antitone : Antitone (above φ h θ) := by
  refine antitone_nat_of_succ_le fun n => ?_
  induction n with
  | zero => exact inter_subset_left
  | succ n ih => exact inter_subset_inter_right _ (preimage_mono ih)

omit [MeasurableSpace α] [Countable S] [MeasurableSpace S] [MeasurableSingletonClass S] in
theorem mem_above {n : ℕ} {z : (ℕ → α) × S} :
    z ∈ above φ h θ n ↔ ∀ k ≤ n, θ < h ((chain φ)^[k] z).2 := by
  induction n generalizing z with
  | zero => exact ⟨fun h k hk => by obtain rfl := Nat.le_zero.mp hk; exact h, fun h => h 0 le_rfl⟩
  | succ n ih =>
    refine ⟨fun ⟨a, b⟩ k hk => ?_, fun h => ⟨h 0 (Nat.zero_le _), ih.mpr fun k hk =>
      h (k + 1) (Nat.succ_le_succ hk)⟩⟩
    cases k with
    | zero => exact a
    | succ k => exact ih.mp b k (Nat.le_of_succ_le_succ hk)

include mφ in
/-- **Staying above a level forever.** If `h ≤ 1` grows on average, then from `s`
it stays above `θ` forever with probability at least `h s - θ`. -/
theorem le_stay (h1 : ∀ s, h s ≤ 1) (sub : ∀ s, h s ≤ ∫⁻ a, h (φ a s) ∂m) (s : S) :
    h s ≤ θ + samples m (slice (⋂ n, above φ h θ n) s) := by
  have fin (n : ℕ) : ∀ s, h s ≤ θ + samples m (slice (above φ h θ n) s) := by
    induction n with
    | zero =>
      intro s
      by_cases l : θ < h s
      · have : slice (above φ h θ 0) s = univ := eq_univ_of_forall fun _ => l
        rw [this, measure_univ]
        exact (h1 s).trans le_add_self
      · exact (not_lt.mp l).trans le_self_add
    | succ n ih =>
      intro s
      by_cases l : θ < h s
      · have : slice (above φ h θ (n + 1)) s = slice (chain φ ⁻¹' above φ h θ n) s :=
          Set.ext fun _ => and_iff_right l
        rw [this, slice_preimage m mφ (measurable_above mφ n)]
        refine (sub s).trans ((lintegral_mono fun a => ih (φ a s)).trans_eq ?_)
        rw [lintegral_add_left measurable_const, lintegral_const, measure_univ, mul_one]
      · exact (not_lt.mp l).trans le_self_add
  have e : slice (⋂ n, above φ h θ n) s = ⋂ n, slice (above φ h θ n) s := by
    ext ω; simp only [mem_ofPred_eq, mem_iInter]
  have anti : Antitone fun n => slice (above φ h θ n) s :=
    fun a b hab ω hω => above_antitone hab hω
  rw [e, anti.measure_iInter
      (fun n => (measurable_slice (measurable_above mφ n) s).nullMeasurableSet)
      ⟨0, measure_ne_top _ _⟩, ENNReal.add_iInf]
  exact le_iInf fun n => fin n s

end Above

include mφ in
theorem visits_of_trivial (tr : Trivial m φ) : Visits m φ := by
  intro s t
  let Z : Set ((ℕ → α) × S) := {z | ∀ n, ((chain φ)^[n] z).2 ≠ t}
  have mZ : MeasurableSet Z := by
    have e : Z = ⋂ n, (fun z => ((chain φ)^[n] z).2) ⁻¹' {t}ᶜ := by
      ext z; simp only [Z, mem_ofPred_eq, mem_iInter, mem_preimage, mem_compl_iff,
        mem_singleton_iff, ne_eq]
    rw [e]
    exact .iInter fun n =>
      (measurable_snd.comp ((measurable_chain mφ).iterate n)) (measurableSet_singleton t).compl
  rcases tr Z mZ fun z hz n => hz (n + 1) with h | h
  · have k := (walkMeasure_eq_zero m mZ).mp h s
    refine (measure_eq_zero_iff_ae_notMem.mp k).mono fun ω hω => ?_
    by_contra c
    exact hω fun n e => c ⟨n, e⟩
  · have k := (walkMeasure_eq_zero m mZ.compl).mp h t
    have : slice Zᶜ t = univ := eq_univ_of_forall fun ω hω => hω 0 rfl
    rw [this, measure_univ] at k
    exact (one_ne_zero k).elim

include mφ in
theorem liouville_of_visits (vis : Visits m φ) : Liouville m φ := by
  intro h h1 sub
  have key (s t) : h s ≤ h t := by
    refine (le_stay m mφ (θ := h t) h1 sub s).trans_eq ?_
    rw [measure_eq_zero_iff_ae_notMem.mpr, add_zero]
    refine (vis s t).mono fun ω ⟨n, hn⟩ hω => ?_
    have := mem_above.mp (mem_iInter.mp hω n) n le_rfl
    rw [hn] at this
    exact lt_irrefl _ this
  exact fun s t => le_antisymm (key s t) (key t s)

include mφ in
/-- **Sets the chain cannot leave and subharmonic functions.** -/
theorem trivial_iff_liouville : Trivial m φ ↔ Liouville m φ :=
  ⟨fun h => liouville_of_visits m mφ (visits_of_trivial m mφ h), trivial_of_liouville m mφ⟩

include mφ in
/-- **Sets the chain cannot leave and recurrence.** -/
theorem trivial_iff_visits : Trivial m φ ↔ Visits m φ :=
  ⟨visits_of_trivial m mφ, fun h => trivial_of_liouville m mφ (liouville_of_visits m mφ h)⟩

include mφ in
/-- In that case every state is visited infinitely often. -/
theorem Visits.frequently (vis : Visits m φ) (s t : S) :
    ∀ᵐ ω ∂samples m, ∃ᶠ n in Filter.atTop, ((chain φ)^[n] (ω, s)).2 = t := by
  have all : ∀ᵐ z ∂walkMeasure m S, ∃ n, ((chain φ)^[n] z).2 = t := by
    have mN : MeasurableSet {z : (ℕ → α) × S | ¬ ∃ n, ((chain φ)^[n] z).2 = t} := by
      have e : {z : (ℕ → α) × S | ¬ ∃ n, ((chain φ)^[n] z).2 = t} =
          ⋂ n, (fun z => ((chain φ)^[n] z).2) ⁻¹' {t}ᶜ := by
        ext z; simp only [mem_ofPred_eq, mem_iInter, mem_preimage, mem_compl_iff,
          mem_singleton_iff, not_exists]
      rw [e]
      exact .iInter fun n =>
        (measurable_snd.comp ((measurable_chain mφ).iterate n)) (measurableSet_singleton t).compl
    exact (walkMeasure_eq_zero m mN).mpr fun s => vis s t
  have later : ∀ᵐ z ∂walkMeasure m S, ∀ N, ∃ n, ((chain φ)^[n] ((chain φ)^[N] z)).2 = t :=
    ae_all_iff.mpr fun N => ((quasi m mφ).iterate N).ae all
  have k := measure_mono_null (t := toMeasurable (walkMeasure m S) _) (subset_toMeasurable _ _)
    ((measure_toMeasurable _).trans later)
  have k' := (walkMeasure_eq_zero m (measurableSet_toMeasurable _ _)).mp
    ((measure_toMeasurable _).trans later) s
  refine (measure_eq_zero_iff_ae_notMem.mp k').mono fun ω hω => ?_
  have good := not_not.mp fun c => hω (subset_toMeasurable _ _ c)
  refine Filter.frequently_atTop.mpr fun N => ?_
  obtain ⟨n, hn⟩ := good N
  exact ⟨n + N, Nat.le_add_left _ _, by rwa [Function.iterate_add_apply]⟩

end MarkovChain
