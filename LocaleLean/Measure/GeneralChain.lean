/-
Copyright (c) 2026 LocaleLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LocaleLean contributors
-/
import LocaleLean.Measure.RecurrentChain
import Mathlib.MeasureTheory.Function.EssSup

/-! # Markov chains on any space of states

This extends `RecurrentChain` to uncountable state spaces. A measure `π` on the
states takes the place of counting. The only link between the chain and `π` is that
one step does not lead from almost every state into a null set (`Nonsingular`);
the measure need not be preserved.

Again three conditions are equivalent (`trivialAE_iff_liouvilleAE`,
`trivialAE_iff_visitsAE`):

* a measurable set of samples and states that the chain sends into itself is null
  or has null complement;
* a measurable function `h : S → [0, 1]` with `h s ≤ ∫ h (φ a s) dm` for almost
  every `s` is constant almost everywhere;
* from almost every state, almost surely every given set of states of positive
  measure is visited.

If the last condition is known only for the sets in some class, such as the open
sets, then it also holds for events that specify finitely many
samples after the visit (`visits_box`).
-/

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal

namespace MarkovChain
variable {α S : Type*} [MeasurableSpace α] [MeasurableSpace S] (m : Measure α)
  (π : Measure S)

/-- One step does not lead from almost every state into a null set. -/
def Nonsingular (φ : α → S → S) : Prop :=
  ∀ N, MeasurableSet N → π N = 0 → ∀ᵐ s ∂π, m {a | φ a s ∈ N} = 0

variable [IsProbabilityMeasure m]

/-- The measure of samples and states. -/
noncomputable abbrev stateMeasure : Measure ((ℕ → α) × S) := (samples m).prod π

variable (φ : α → S → S)

/-- A set that the chain cannot leave is null or has null complement. -/
def TrivialAE : Prop := ∀ Z : Set ((ℕ → α) × S), MeasurableSet Z → MapsTo (chain φ) Z Z →
  stateMeasure m π Z = 0 ∨ stateMeasure m π Zᶜ = 0

omit [IsProbabilityMeasure m] in
/-- Bounded functions that grow on average along the chain are constant almost everywhere. -/
def LiouvilleAE : Prop := ∀ h : S → ℝ≥0∞, Measurable h → (∀ s, h s ≤ 1) →
  (∀ᵐ s ∂π, h s ≤ ∫⁻ a, h (φ a s) ∂m) → ∃ c, ∀ᵐ s ∂π, h s = c

omit [IsProbabilityMeasure m] in
/-- Counting the states gives the condition for countable chains. -/
theorem trivialAE_count : TrivialAE m Measure.count φ ↔ Trivial m φ := Iff.rfl

/-- From almost every state, the set `B` is almost surely visited. -/
def VisitsSet (B : Set S) : Prop :=
  ∀ᵐ s ∂π, ∀ᵐ ω ∂samples m, ∃ n, ((chain φ)^[n] (ω, s)).2 ∈ B

/-- Every set of positive measure is visited. -/
def VisitsAE : Prop := ∀ B, MeasurableSet B → π B ≠ 0 → VisitsSet m π φ B

section
variable [SFinite π] {φ} {m π}

theorem stateMeasure_eq_zero {Z : Set ((ℕ → α) × S)} (mZ : MeasurableSet Z) :
    stateMeasure m π Z = 0 ↔ ∀ᵐ s ∂π, samples m (slice Z s) = 0 := by
  rw [Measure.prod_apply_symm mZ, lintegral_eq_zero_iff (measurable_measure_prodMk_right mZ)]
  rfl

theorem measurable_mass {Z : Set ((ℕ → α) × S)} (mZ : MeasurableSet Z) :
    Measurable fun s => samples m (slice Z s) := measurable_measure_prodMk_right mZ

variable (mφ : Measurable fun p : α × S => φ p.1 p.2) (ns : Nonsingular m π φ)

omit [SFinite π] [IsProbabilityMeasure m] in
include ns in
/-- What holds for almost every state holds almost surely after one step. -/
theorem ae_next {p : S → Prop} (h : ∀ᵐ s ∂π, p s) : ∀ᵐ s ∂π, ∀ᵐ a ∂m, p (φ a s) := by
  refine (ns (toMeasurable π {s | ¬ p s}) (measurableSet_toMeasurable _ _)
    ((measure_toMeasurable _).trans h)).mono fun s hs => ?_
  exact measure_mono_null (fun a ha => subset_toMeasurable π {s | ¬ p s} ha) hs

include mφ in
theorem measurable_chain' : Measurable (chain φ) := by
  have k : Measurable fun z : (ℕ → α) × S => (z.1 0, z.2) :=
    ((measurable_pi_apply 0).comp measurable_fst).prodMk measurable_snd
  exact (measurable_tail.comp measurable_fst).prodMk (mφ.comp k)

include mφ in
theorem slice_step {Z : Set ((ℕ → α) × S)} (mZ : MeasurableSet Z) (s : S) :
    samples m (slice (chain φ ⁻¹' Z) s) = ∫⁻ a, samples m (slice Z (φ a s)) ∂m :=
  samples_apply m (measurable_slice (measurable_chain' mφ mZ) s)

include mφ ns in
theorem quasi' : QuasiMeasurePreserving (chain φ) (stateMeasure m π) (stateMeasure m π) := by
  refine ⟨(measurable_chain' mφ).aemeasurable, Measure.AbsolutelyContinuous.mk fun Z mZ h => ?_⟩
  rw [Measure.map_apply (measurable_chain' mφ) mZ, stateMeasure_eq_zero (measurable_chain' mφ mZ)]
  refine (ae_next ns ((stateMeasure_eq_zero mZ).mp h)).mono fun s hs => ?_
  rw [slice_step mφ mZ, lintegral_congr_ae hs, lintegral_zero]

/-- A set that only depends on the first `n` samples. -/
def Past (n : ℕ) (A : Set (ℕ → α)) : Prop :=
  ∀ ω ω' : ℕ → α, (∀ i < n, ω i = ω' i) → ω ∈ A → ω' ∈ A

omit [MeasurableSpace α] in
theorem Past.zero {A : Set (ℕ → α)} (h : Past 0 A) : A = ∅ ∨ A = univ := by
  rcases A.eq_empty_or_nonempty with e | ⟨ω, hω⟩
  · exact .inl e
  · exact .inr (eq_univ_of_forall fun ω' => h ω ω' (fun _ l => absurd l (Nat.not_lt_zero _)) hω)

omit [MeasurableSpace α] in
theorem Past.cons {n : ℕ} {A : Set (ℕ → α)} (h : Past (n + 1) A) (a : α) :
    Past n {ω | cons a ω ∈ A} := fun ω ω' e hω => h _ _ (fun i hi => by
  cases i with
  | zero => rfl
  | succ i => exact e i (Nat.lt_of_succ_lt_succ hi)) hω

theorem measurable_consSet {A : Set (ℕ → α)} (mA : MeasurableSet A) (a : α) :
    MeasurableSet {ω | cons a ω ∈ A} := (measurable_cons.comp measurable_prodMk_left) mA

omit [MeasurableSpace α] in
theorem past_cylinder (F : Finset ℕ) (B : Set (F → α)) :
    Past (F.sup id + 1) (cylinder (α := fun _ : ℕ => α) F B) := fun ω ω' e h => by
  have : F.restrict ω = F.restrict ω' := funext fun i =>
    e i (Nat.lt_succ_of_le (Finset.le_sup (f := id) i.2))
  rw [mem_cylinder] at h ⊢
  exact this ▸ h

include mφ ns in
theorem trivialAE_of_liouvilleAE (lio : LiouvilleAE m π φ) : TrivialAE m π φ := by
  intro Z mZ inv
  have sub : Z ⊆ chain φ ⁻¹' Z := inv
  obtain ⟨c, hc⟩ := lio (fun s => samples m (slice Z s)) (measurable_mass mZ)
    (fun _ => prob_le_one) (.of_forall fun s =>
      (measure_mono (t := slice (chain φ ⁻¹' Z) s) fun ω h => sub h).trans_eq
        (slice_step mφ mZ s))
  have same : ∀ᵐ s ∂π, slice Z s =ᵐ[samples m] slice (chain φ ⁻¹' Z) s := by
    filter_upwards [hc, ae_next ns hc] with s h h'
    refine ae_eq_of_subset_of_measure_ge (fun ω h => sub h) ?_
      (measurable_slice mZ s).nullMeasurableSet (measure_ne_top _ _)
    rw [slice_step mφ mZ, lintegral_congr_ae h', h, lintegral_const, measure_univ, mul_one]
  have past (n : ℕ) : ∀ᵐ s ∂π, ∀ A : Set (ℕ → α), MeasurableSet A → Past n A →
      samples m (slice Z s ∩ A) = c * samples m A := by
    induction n with
    | zero =>
      refine hc.mono fun s h A _ dep => ?_
      rcases dep.zero with rfl | rfl
      · rw [inter_empty, measure_empty, mul_zero]
      · rw [inter_univ, measure_univ, mul_one, h]
    | succ n ih =>
      filter_upwards [same, ae_next ns ih] with s e next A mA dep
      have mS := (measurable_slice (measurable_chain' mφ mZ) s).inter mA
      rw [measure_congr (e.inter Filter.EventuallyEqSet.rfl), samples_apply m mS,
        samples_apply m mA, ← lintegral_const_mul]
      · exact lintegral_congr_ae (next.mono fun a h =>
          h {ω | cons a ω ∈ A} (measurable_consSet mA a) (dep.cons a))
      · exact measurable_measure_prodMk_left (measurable_cons mA)
  have idem : ∀ᵐ s ∂π, samples m (slice Z s) = c ∧ c = c * c := by
    filter_upwards [hc, ae_all_iff.mpr past] with s h all
    have e : (samples m).restrict (slice Z s) = c • samples m := by
      refine ext_of_generate_finite _ generateFrom_measurableCylinders.symm
        isPiSystem_measurableCylinders (fun A hA => ?_) ?_
      · obtain ⟨F, B, hB, rfl⟩ := (mem_measurableCylinders _).mp hA
        have mA : MeasurableSet (cylinder (α := fun _ : ℕ => α) F B) := .cylinder F hB
        rw [Measure.restrict_apply mA, inter_comm, smul_apply, smul_eq_mul]
        exact all _ _ mA (past_cylinder F B)
      · rw [Measure.restrict_apply .univ, univ_inter, smul_apply, measure_univ, smul_eq_mul,
          mul_one, h]
    have k := congrArg (· (slice Z s)) e
    simp only [Measure.restrict_apply (measurable_slice mZ s), inter_self, smul_apply,
      smul_eq_mul, h] at k
    exact ⟨h, k⟩
  rw [stateMeasure_eq_zero mZ, stateMeasure_eq_zero mZ.compl]
  by_cases z : c = 0
  · exact .inl (hc.mono fun s h => h.trans z)
  · refine .inr (idem.mono fun s ⟨h, k⟩ => ?_)
    have fin : c ≠ ⊤ := h ▸ measure_ne_top _ _
    have one : c = 1 := (ENNReal.mul_eq_left z fin).mp k.symm
    exact (prob_compl_eq_zero_iff (measurable_slice mZ s)).mpr (h.trans one)

section Above
variable {h : S → ℝ≥0∞} {θ : ℝ≥0∞} (mh : Measurable h)

include mφ mh in
theorem measurable_above' (n : ℕ) : MeasurableSet (above φ h θ n) := by
  have z : MeasurableSet {z : (ℕ → α) × S | θ < h z.2} :=
    measurableSet_lt measurable_const (mh.comp measurable_snd)
  induction n with
  | zero => exact z
  | succ n ih => exact z.inter (measurable_chain' mφ ih)

omit [SFinite π] in
include mφ ns mh in
/-- **Staying above a level forever**, from almost every state. -/
theorem ae_le_stay (h1 : ∀ s, h s ≤ 1) (sub : ∀ᵐ s ∂π, h s ≤ ∫⁻ a, h (φ a s) ∂m) :
    ∀ᵐ s ∂π, h s ≤ θ + samples m (slice (⋂ n, above φ h θ n) s) := by
  have fin (n : ℕ) : ∀ᵐ s ∂π, h s ≤ θ + samples m (slice (above φ h θ n) s) := by
    induction n with
    | zero =>
      refine .of_forall fun s => ?_
      by_cases l : θ < h s
      · have : slice (above φ h θ 0) s = univ := eq_univ_of_forall fun _ => l
        rw [this, measure_univ]
        exact (h1 s).trans le_add_self
      · exact (not_lt.mp l).trans le_self_add
    | succ n ih =>
      filter_upwards [sub, ae_next ns ih] with s hs next
      by_cases l : θ < h s
      · have : slice (above φ h θ (n + 1)) s = slice (chain φ ⁻¹' above φ h θ n) s :=
          Set.ext fun _ => and_iff_right l
        rw [this, slice_step mφ (measurable_above' mφ mh n)]
        refine (hs.trans (lintegral_mono_ae next)).trans_eq ?_
        rw [lintegral_add_left measurable_const, lintegral_const, measure_univ, mul_one]
      · exact (not_lt.mp l).trans le_self_add
  refine (ae_all_iff.mpr fin).mono fun s hs => ?_
  have e : slice (⋂ n, above φ h θ n) s = ⋂ n, slice (above φ h θ n) s := by
    ext ω; simp only [mem_ofPred_eq, mem_iInter]
  have anti : Antitone fun n => slice (above φ h θ n) s :=
    fun a b hab ω hω => above_antitone hab hω
  rw [e, anti.measure_iInter
      (fun n => (measurable_slice (measurable_above' mφ mh n) s).nullMeasurableSet)
      ⟨0, measure_ne_top _ _⟩, ENNReal.add_iInf]
  exact le_iInf hs

omit [SFinite π] in
include mφ ns mh in
/-- If the set where `h ≤ θ` is visited, then `h ≤ θ` almost everywhere. -/
theorem le_of_visits (h1 : ∀ s, h s ≤ 1) (sub : ∀ᵐ s ∂π, h s ≤ ∫⁻ a, h (φ a s) ∂m)
    (vis : VisitsSet m π φ {s | h s ≤ θ}) : ∀ᵐ s ∂π, h s ≤ θ := by
  filter_upwards [ae_le_stay mφ ns mh (θ := θ) h1 sub, vis] with s stay v
  refine stay.trans_eq ?_
  rw [measure_eq_zero_iff_ae_notMem.mpr, add_zero]
  refine v.mono fun ω ⟨n, hn⟩ hω => ?_
  exact absurd (mem_above.mp (mem_iInter.mp hω n) n le_rfl) (not_lt.mpr hn)

end Above

/-- Samples and states from which `B` is never visited. -/
def never (φ : α → S → S) (B : Set ((ℕ → α) × S)) : Set ((ℕ → α) × S) :=
  {z | ∀ n, (chain φ)^[n] z ∉ B}

include mφ in
theorem measurable_never {B : Set ((ℕ → α) × S)} (mB : MeasurableSet B) :
    MeasurableSet (never φ B) := by
  have e : never φ B = ⋂ n, (chain φ)^[n] ⁻¹' Bᶜ := by
    ext z; simp only [never, mem_ofPred_eq, mem_iInter, mem_preimage, mem_compl_iff]
  rw [e]
  exact .iInter fun n => ((measurable_chain' mφ).iterate n) mB.compl

omit [MeasurableSpace α] [MeasurableSpace S] in
theorem never_mapsTo (B : Set ((ℕ → α) × S)) : MapsTo (chain φ) (never φ B) (never φ B) :=
  fun _ hz n => hz (n + 1)

include mφ in
theorem visitsAE_of_trivialAE (tr : TrivialAE m π φ) : VisitsAE m π φ := by
  intro B mB pos
  have mU : MeasurableSet ((univ : Set (ℕ → α)) ×ˢ B) := .prod .univ mB
  have mN := measurable_never mφ mU
  rcases tr _ mN (never_mapsTo _) with h | h
  · refine ((stateMeasure_eq_zero mN).mp h).mono fun s hs => ?_
    refine (measure_eq_zero_iff_ae_notMem.mp hs).mono fun ω hω => ?_
    by_contra c
    exact hω fun n k => c ⟨n, k.2⟩
  · refine (pos ?_).elim
    have k := measure_mono_null (s := univ ×ˢ B) (fun z hz => fun q => q 0 hz) h
    rwa [Measure.prod_prod, measure_univ, one_mul] at k

omit [SFinite π] in
/-- A function whose level sets are trivial is constant almost everywhere. -/
theorem ae_const_of_levels {h : S → ℝ≥0∞}
    (cut : ∀ θ, (∀ᵐ s ∂π, h s ≤ θ) ∨ ∀ᵐ s ∂π, θ < h s) : ∃ c, ∀ᵐ s ∂π, h s = c := by
  refine ⟨essSup h π, ?_⟩
  have up := ENNReal.ae_le_essSup (μ := π) h
  have low : ∀ᵐ s ∂π, ∀ q : ℚ, ENNReal.ofReal q < essSup h π → ENNReal.ofReal q < h s := by
    refine ae_all_iff.mpr fun q => ?_
    by_cases l : ENNReal.ofReal q < essSup h π
    · rcases cut (ENNReal.ofReal q) with k | k
      · exact absurd (essSup_le_of_ae_le _ k) (not_le.mpr l)
      · exact k.mono fun s hs _ => hs
    · exact .of_forall fun s c => absurd c l
  filter_upwards [up, low] with s a b
  refine le_antisymm a (le_of_not_gt fun l => ?_)
  obtain ⟨q, -, q1, q2⟩ := ENNReal.lt_iff_exists_rat_btwn.mp l
  exact lt_asymm q1 (b q q2)

omit [SFinite π] in
include mφ ns in
theorem liouvilleAE_of_visitsAE (vis : VisitsAE m π φ) : LiouvilleAE m π φ := by
  intro h mh h1 sub
  refine ae_const_of_levels fun θ => ?_
  by_cases z : π {s | h s ≤ θ} = 0
  · exact .inr ((measure_eq_zero_iff_ae_notMem.mp z).mono fun s hs => not_le.mp hs)
  · exact .inl (le_of_visits mφ ns mh h1 sub (vis _ (measurableSet_le mh measurable_const) z))

include mφ ns in
/-- **Sets the chain cannot leave and subharmonic functions**, for any state space. -/
theorem trivialAE_iff_liouvilleAE : TrivialAE m π φ ↔ LiouvilleAE m π φ :=
  ⟨fun h => liouvilleAE_of_visitsAE mφ ns (visitsAE_of_trivialAE mφ h),
    trivialAE_of_liouvilleAE mφ ns⟩

include mφ ns in
/-- **Sets the chain cannot leave and recurrence**, for any state space. -/
theorem trivialAE_iff_visitsAE : TrivialAE m π φ ↔ VisitsAE m π φ :=
  ⟨visitsAE_of_trivialAE mφ, fun h =>
    trivialAE_of_liouvilleAE mφ ns (liouvilleAE_of_visitsAE mφ ns h)⟩

include mφ ns in
/-- **Prescribed samples after a visit.** If `U` is visited almost surely, then so is
`A ×ˢ U`, for an event `A` of positive probability about finitely many samples. -/
theorem visits_box {U : Set S} (mU : MeasurableSet U) (vis : VisitsSet m π φ U) {k : ℕ}
    {A : Set (ℕ → α)} (mA : MeasurableSet A) (pA : Past k A) (pos : samples m A ≠ 0) :
    stateMeasure m π (never φ (A ×ˢ U)) = 0 := by
  let V := never φ (A ×ˢ U)
  have mV : MeasurableSet V := measurable_never mφ (mA.prod mU)
  let g (s : S) := samples m (slice V s)
  let c := essSup g π
  have up : ∀ᵐ s ∂π, g s ≤ c := ENNReal.ae_le_essSup g
  have c1 : c ≤ 1 := essSup_le_of_ae_le _ (.of_forall fun s => prob_le_one)
  -- after `n` steps the chance never to visit is at most `c`, whatever happened before
  have fresh (n : ℕ) : ∀ᵐ s ∂π, ∀ B : Set (ℕ → α), MeasurableSet B → Past n B →
      samples m (slice ((chain φ)^[n] ⁻¹' V) s ∩ B) ≤ c * samples m B := by
    induction n with
    | zero =>
      refine up.mono fun s h B _ dep => ?_
      rcases dep.zero with rfl | rfl
      · rw [inter_empty, measure_empty]; exact zero_le
      · rw [inter_univ, measure_univ, mul_one]; exact h
    | succ n ih =>
      filter_upwards [ae_next ns ih] with s next B mB dep
      have mS := (measurable_slice (((measurable_chain' mφ).iterate (n + 1)) mV) s).inter mB
      rw [samples_apply m mS, samples_apply m mB, ← lintegral_const_mul]
      · exact lintegral_mono_ae (next.mono fun a h =>
          h {ω | cons a ω ∈ B} (measurable_consSet mB a) (dep.cons a))
      · exact measurable_measure_prodMk_left (measurable_cons mB)
  have onU : ∀ᵐ s ∂π, s ∈ U → g s ≤ c * samples m Aᶜ := by
    filter_upwards [fresh k] with s h hs
    refine (measure_mono fun ω hω => ?_).trans (h Aᶜ mA.compl fun ω ω' e a b =>
      a (pA ω' ω (fun i hi => (e i hi).symm) b))
    exact ⟨fun n q => hω (n + k) (by rwa [Function.iterate_add_apply]), fun a => hω 0 ⟨a, hs⟩⟩
  have small : ∀ᵐ s ∂π, g s ≤ c * samples m Aᶜ := by
    refine le_of_visits mφ ns (measurable_mass mV) (fun _ => prob_le_one)
      (.of_forall fun s => ?_) ?_
    · exact (measure_mono (t := slice (chain φ ⁻¹' V) s) fun ω h => never_mapsTo _ h).trans_eq
        (slice_step mφ mV s)
    · -- visits to `U` avoid the exceptional null set of states
      have all : ∀ᵐ z ∂stateMeasure m π, ∀ n, ((chain φ)^[n] z).2 ∈ U →
          g ((chain φ)^[n] z).2 ≤ c * samples m Aᶜ :=
        ae_all_iff.mpr fun n => ((quasi' mφ ns).iterate n).ae
          (Measure.quasiMeasurePreserving_snd.ae onU)
      have all' : ∀ᵐ s ∂π, ∀ᵐ ω ∂samples m, ∀ n, ((chain φ)^[n] (ω, s)).2 ∈ U →
          g ((chain φ)^[n] (ω, s)).2 ≤ c * samples m Aᶜ :=
        Measure.ae_ae_of_ae_prod (Measure.measurePreserving_swap.quasiMeasurePreserving.ae all)
      filter_upwards [vis, all'] with s v w
      filter_upwards [v, w] with ω ⟨n, hn⟩ q
      exact ⟨n, q n hn⟩
  have zero : c = 0 := by
    by_contra nz
    have lt : samples m Aᶜ < 1 := by
      refine lt_of_le_of_ne prob_le_one fun e => pos ?_
      have := (prob_compl_eq_one_iff mA).mp e
      exact this
    have : c * samples m Aᶜ < c * 1 :=
      ENNReal.mul_lt_mul_right nz (ne_top_of_le_ne_top ENNReal.one_ne_top c1) lt
    rw [mul_one] at this
    exact absurd (essSup_le_of_ae_le _ small) (not_le.mpr this)
  exact (stateMeasure_eq_zero mV).mpr (up.mono fun s h => le_zero_iff.mp (h.trans zero.le))

end
end MarkovChain
