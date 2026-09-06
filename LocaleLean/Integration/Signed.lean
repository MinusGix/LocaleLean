/-
Copyright (c) 2026 LocaleLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LocaleLean contributors
-/
import LocaleLean.Integration.Density
import Mathlib.Tactic.LinearCombination

/-! # Integrable signed simple functions

Signed integration subtracts the finite positive and negative integrals.
Integrability means that the absolute-value integral is finite.
-/
universe u
namespace LocaleLean.Integration
open Reals
open scoped ENNReal
variable {X : Type u} [SigmaFrame X]

namespace SimpleRep

/-- Apply a rational operation to the coefficients, keeping the partition cells. -/
def mapCoeff (c : ℚ → ℚ) (s : SimpleRep X) : SimpleRep X :=
  s.map fun a => (c a.1, a.2)

theorem isDisjointCover_mapCoeff (c : ℚ → ℚ) {s : SimpleRep X} (hs : IsDisjointCover s) :
    IsDisjointCover (mapCoeff c s) := by
  refine ⟨List.pairwise_map.mpr hs.1, ?_⟩
  have h : cover (mapCoeff c s) = cover s := by
    clear hs
    induction s with
    | nil => rfl
    | cons a s ih => change a.2 ⊔ cover (mapCoeff c s) = a.2 ⊔ cover s; rw [ih]
  exact h.trans hs.2

private theorem eval_mapCoeff_unary (c : ℚ → ℚ)
    (F : ∀ {Y : Type u} [SigmaFrame Y], C Y → C Y)
    (hF : ∀ {Y : Type u} [SigmaFrame Y] (h : X →σ Y) (f : C X),
      C.pullback h (F f) = F (C.pullback h f))
    (hc : ∀ {Y : Type u} [SigmaFrame Y] (q : ℚ),
      F (C.ofReal (q : ℝ) : C Y) = C.ofReal (c q : ℝ))
    {s : SimpleRep X} (hs : IsDisjointCover s) : eval (mapCoeff c s) = F s.eval := by
  have hp := isDisjointCover_mapCoeff c hs
  apply eq_of_restrict_eq hs.2
  intro a ha
  rw [restrict_eval_of_mem hp.1 (List.mem_map.mpr ⟨a, ha, rfl⟩) le_rfl,
    hF, restrict_eval_of_mem hs.1 ha le_rfl, hc]

theorem eval_mapCoeff_pos {s : SimpleRep X} (hs : IsDisjointCover s) :
    eval (mapCoeff (fun q => max q 0) s) = C.posPart s.eval := by
  apply eval_mapCoeff_unary _ (@C.posPart) (fun h f => C.posPart_pullback h f) _ hs
  intro Y _ q
  rw [C.posPart_ofReal]
  congr 1
  simp

theorem eval_mapCoeff_neg {s : SimpleRep X} (hs : IsDisjointCover s) :
    eval (mapCoeff (fun q => max (-q) 0) s) = C.negPart s.eval := by
  apply eval_mapCoeff_unary _ (@C.negPart) (fun h f => C.negPart_pullback h f) _ hs
  intro Y _ q
  rw [C.negPart_ofReal]
  congr 1
  simp

theorem eval_mapCoeff_abs {s : SimpleRep X} (hs : IsDisjointCover s) :
    eval (mapCoeff abs s) = C.abs s.eval := by
  apply eval_mapCoeff_unary _ (@C.abs) (fun h f => C.abs_pullback h f) _ hs
  intro Y _ q
  rw [C.abs_ofReal]
  congr 1
  simp

/-- A real weighted sum for signed coefficients. -/
noncomputable def signedSum (μ : SigmaValuation X) (s : SimpleRep X) : ℝ :=
  (s.map fun a => (a.1 : ℝ) * (μ a.2.elt).toReal).sum

private theorem toReal_weightedSum (μ : SigmaValuation X) {s : SimpleRep X}
    (h : weightedSum μ s ≠ ⊤) :
    (weightedSum μ s).toReal =
      (s.map fun a => (ENNReal.ofReal (a.1 : ℝ)).toReal * (μ a.2.elt).toReal).sum := by
  induction s with
  | nil => simp [weightedSum]
  | cons a s ih =>
    have ha : ENNReal.ofReal (a.1 : ℝ) * μ a.2.elt ≠ ⊤ := (ENNReal.add_ne_top.mp h).1
    have hs : weightedSum μ s ≠ ⊤ := (ENNReal.add_ne_top.mp h).2
    simp only [weightedSum_cons, List.map_cons, List.sum_cons]
    rw [ENNReal.toReal_add ha hs, ENNReal.toReal_mul, ih hs]

/-- Only cells with nonzero coefficients need finite measure. -/
theorem weightedSum_abs_finite_iff (μ : SigmaValuation X) (s : SimpleRep X) :
    weightedSum μ (mapCoeff abs s) ≠ ⊤ ↔ ∀ a ∈ s, a.1 ≠ 0 → μ a.2.elt ≠ ⊤ := by
  induction s with
  | nil => simp [mapCoeff]
  | cons a s ih =>
    have hc : ENNReal.ofReal (|a.1| : ℚ) * μ a.2.elt ≠ ⊤ ↔
        (a.1 ≠ 0 → μ a.2.elt ≠ ⊤) := by
      simp [ENNReal.mul_eq_top, ENNReal.ofReal_eq_zero]
    change (ENNReal.ofReal (|a.1| : ℚ) * μ a.2.elt + weightedSum μ (mapCoeff abs s) ≠ ⊤) ↔ _
    rw [ENNReal.add_ne_top, hc, ih]
    simp

end SimpleRep

/-- A simple function whose absolute-value integral is finite. -/
def SimpleIntegrable (μ : SigmaValuation X) (f : C X) : Prop :=
  ∃ hf : IsSimple f, simpleIntegral μ (C.abs f) hf.isNonnegSimple_abs ≠ ⊤

namespace SimpleIntegrable

theorem isSimple {μ : SigmaValuation X} {f : C X} (hf : SimpleIntegrable μ f) : IsSimple f :=
  hf.choose

theorem abs_finite {μ : SigmaValuation X} {f : C X} (hf : SimpleIntegrable μ f) :
    simpleIntegral μ (C.abs f) hf.isSimple.isNonnegSimple_abs ≠ ⊤ := hf.choose_spec

theorem pos_finite {μ : SigmaValuation X} {f : C X} (hf : SimpleIntegrable μ f) :
    simpleIntegral μ (C.posPart f) hf.isSimple.isNonnegSimple_posPart ≠ ⊤ :=
  ne_top_of_le_ne_top hf.abs_finite
    (simpleIntegral_mono μ _ _ (C.AnLE'_posPart_abs f))

theorem neg_finite {μ : SigmaValuation X} {f : C X} (hf : SimpleIntegrable μ f) :
    simpleIntegral μ (C.negPart f) hf.isSimple.isNonnegSimple_negPart ≠ ⊤ :=
  ne_top_of_le_ne_top hf.abs_finite
    (simpleIntegral_mono μ _ _ (C.AnLE'_negPart_abs f))

theorem neg {μ : SigmaValuation X} {f : C X} (hf : SimpleIntegrable μ f) :
    SimpleIntegrable μ (-f) := by
  refine ⟨hf.isSimple.neg, ?_⟩
  simpa only [show C.abs (-f) = C.abs f from C.abs_neg f] using hf.abs_finite

theorem add {μ : SigmaValuation X} {f g : C X}
    (hf : SimpleIntegrable μ f) (hg : SimpleIntegrable μ g) : SimpleIntegrable μ (f + g) := by
  refine ⟨hf.isSimple.add hg.isSimple, ?_⟩
  have h := simpleIntegral_mono μ (hf.isSimple.add hg.isSimple).isNonnegSimple_abs
    (hf.isSimple.isNonnegSimple_abs.add hg.isSimple.isNonnegSimple_abs)
    (C.abs_add_AnLE' f g)
  apply ne_top_of_le_ne_top _ h
  rw [simpleIntegral_add μ hf.isSimple.isNonnegSimple_abs hg.isSimple.isNonnegSimple_abs]
  exact ENNReal.add_ne_top.mpr ⟨hf.abs_finite, hg.abs_finite⟩

theorem sub {μ : SigmaValuation X} {f g : C X}
    (hf : SimpleIntegrable μ f) (hg : SimpleIntegrable μ g) : SimpleIntegrable μ (f - g) := by
  simpa [sub_eq_add_neg] using hf.add hg.neg

/-- Every rational scalar preserves absolute integrability. -/
theorem rat_smul {μ : SigmaValuation X} {f : C X} (hf : SimpleIntegrable μ f) (q : ℚ) :
    SimpleIntegrable μ ((q : ℝ) • f) := by
  obtain ⟨s, hs, he⟩ := hf.isSimple.exists_partition
  have hscale : (SimpleRep.scale q s).IsDisjointCover :=
    SimpleRep.isDisjointCover_mapCoeff (fun r => q * r) hs.1
  have hse : (SimpleRep.scale q s).eval = (q : ℝ) • f := by rw [SimpleRep.eval_scale, he]
  have hb := hf.abs_finite
  rw [simpleIntegral_eq_weightedSum μ _ (SimpleRep.isDisjointCover_mapCoeff abs hs.1)
    ((SimpleRep.eval_mapCoeff_abs hs.1).trans (congrArg C.abs he))] at hb
  refine ⟨hf.isSimple.rat_smul q, ?_⟩
  rw [simpleIntegral_eq_weightedSum μ _ (SimpleRep.isDisjointCover_mapCoeff abs hscale)
    ((SimpleRep.eval_mapCoeff_abs hscale).trans (congrArg C.abs hse))]
  have hm : SimpleRep.mapCoeff abs (SimpleRep.scale q s) =
      SimpleRep.scale |q| (SimpleRep.mapCoeff abs s) := by
    simp [SimpleRep.mapCoeff, SimpleRep.scale, List.map_map, Function.comp_def, abs_mul]
  rw [hm, SimpleRep.weightedSum_scale μ (abs_nonneg q)]
  exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top hb

end SimpleIntegrable

/-- Integrability can be checked on any partition representation. -/
theorem simpleIntegrable_iff_partition (μ : SigmaValuation X) {f : C X}
    {s : SimpleRep X} (hs : s.IsDisjointCover) (he : s.eval = f) :
    SimpleIntegrable μ f ↔ ∀ a ∈ s, a.1 ≠ 0 → μ a.2.elt ≠ ⊤ := by
  have hi : IsSimple f := ⟨s, he⟩
  have hw := simpleIntegral_eq_weightedSum μ hi.isNonnegSimple_abs
    (SimpleRep.isDisjointCover_mapCoeff abs hs)
    ((SimpleRep.eval_mapCoeff_abs hs).trans (congrArg C.abs he))
  constructor
  · intro hf
    apply (SimpleRep.weightedSum_abs_finite_iff μ s).mp
    rw [← hw]
    exact hf.abs_finite
  · intro hf
    refine ⟨hi, ?_⟩
    rw [hw]
    exact (SimpleRep.weightedSum_abs_finite_iff μ s).mpr hf

/-- Every simple function is integrable for a finite valuation. -/
theorem IsSimple.integrable {μ : SigmaValuation X} [SigmaValuation.IsFiniteValuation μ]
    {f : C X} (hf : IsSimple f) : SimpleIntegrable μ f := by
  obtain ⟨s, hs, he⟩ := hf.exists_partition
  exact (simpleIntegrable_iff_partition μ hs.1 he).mpr
    (fun a _ _ => SigmaValuation.measure_ne_top μ a.2.elt)

@[simp] theorem SimpleIntegrable.zero (μ : SigmaValuation X) : SimpleIntegrable μ (0 : C X) := by
  apply (simpleIntegrable_iff_partition μ (SimpleRep.normalizeRaw_isDisjointCover [])
    (by simp)).mpr
  simp [SimpleRep.normalizeRaw]

/-- Analytically nonnegative functions equal their absolute values. -/
theorem IsNonnegSimple.abs_eq {f : C X} (hf : IsNonnegSimple f) : C.abs f = f := by
  have ho := ((isNonnegSimple_iff f).mp hf).2
  have hn : C.AnLE' (-f) 0 := by
    have h := ho.neg
    change C.AnLE' (-f) (-0) at h
    simpa using h
  exact C.AnLE'.antisymm (C.AnLE'.max_le (C.AnLE'.rfl f) (hn.trans ho))
    (C.AnLE'_self_abs f)

/-- For a nonnegative simple function, integrability means its integral is finite. -/
theorem IsNonnegSimple.integrable_iff (μ : SigmaValuation X) {f : C X}
    (hf : IsNonnegSimple f) : SimpleIntegrable μ f ↔ simpleIntegral μ f hf ≠ ⊤ := by
  constructor
  · intro hi
    simpa only [hf.abs_eq] using hi.abs_finite
  · intro hi
    refine ⟨hf.isSimple, ?_⟩
    simpa only [hf.abs_eq] using hi

/-- The signed simple integral, with finiteness of both parts guaranteed by integrability. -/
noncomputable def signedSimpleIntegral (μ : SigmaValuation X) (f : C X)
    (hf : SimpleIntegrable μ f) : ℝ :=
  (simpleIntegral μ (C.posPart f) hf.isSimple.isNonnegSimple_posPart).toReal -
    (simpleIntegral μ (C.negPart f) hf.isSimple.isNonnegSimple_negPart).toReal

/-- Compute a signed integral from any disjoint partition representation. -/
theorem signedSimpleIntegral_eq_sum (μ : SigmaValuation X) {f : C X}
    (hf : SimpleIntegrable μ f) {s : SimpleRep X} (hs : s.IsDisjointCover) (he : s.eval = f) :
    signedSimpleIntegral μ f hf = s.signedSum μ := by
  have hp := simpleIntegral_eq_weightedSum μ hf.isSimple.isNonnegSimple_posPart
    (SimpleRep.isDisjointCover_mapCoeff (fun q => max q 0) hs)
    ((SimpleRep.eval_mapCoeff_pos hs).trans (congrArg C.posPart he))
  have hn := simpleIntegral_eq_weightedSum μ hf.isSimple.isNonnegSimple_negPart
    (SimpleRep.isDisjointCover_mapCoeff (fun q => max (-q) 0) hs)
    ((SimpleRep.eval_mapCoeff_neg hs).trans (congrArg C.negPart he))
  have hpf := hf.pos_finite
  have hnf := hf.neg_finite
  rw [hp] at hpf
  rw [hn] at hnf
  unfold signedSimpleIntegral
  rw [hp, hn, SimpleRep.toReal_weightedSum μ hpf, SimpleRep.toReal_weightedSum μ hnf]
  simp only [SimpleRep.mapCoeff, List.map_map, Function.comp_def]
  clear hp hn hpf hnf he hs hf f
  induction s with
  | nil => simp [SimpleRep.signedSum]
  | cons a s ih =>
    simp only [List.map_cons, List.sum_cons, SimpleRep.signedSum] at *
    have ha : (ENNReal.ofReal ((max a.1 0 : ℚ) : ℝ)).toReal -
        (ENNReal.ofReal ((max (-a.1) 0 : ℚ) : ℝ)).toReal = (a.1 : ℝ) := by
      rw [ENNReal.toReal_ofReal (by positivity), ENNReal.toReal_ofReal (by positivity)]
      push_cast
      by_cases h : 0 ≤ (a.1 : ℝ)
      · simp [max_eq_left h, max_eq_right (neg_nonpos.mpr h)]
      · have h' := le_of_not_ge h
        simp [max_eq_right h', max_eq_left (neg_nonneg.mpr h')]
    linear_combination ih + (μ a.2.elt).toReal * ha

/-- Any finite nonnegative difference computes the same signed integral. -/
theorem signedSimpleIntegral_of_difference (μ : SigmaValuation X) {f p n : C X}
    (hf : SimpleIntegrable μ f) (hp : IsNonnegSimple p) (hn : IsNonnegSimple n)
    (hpfin : simpleIntegral μ p hp ≠ ⊤) (hnfin : simpleIntegral μ n hn ≠ ⊤)
    (he : f = p - n) :
    signedSimpleIntegral μ f hf = (simpleIntegral μ p hp).toReal -
      (simpleIntegral μ n hn).toReal := by
  have hd : f = C.posPart f - C.negPart f := C.self_eq_posPart_sub_negPart f
  have heq : C.posPart f + n = C.negPart f + p := by
    linear_combination he - hd
  have hi : simpleIntegral μ (C.posPart f + n) (hf.isSimple.isNonnegSimple_posPart.add hn) =
      simpleIntegral μ (C.negPart f + p) (hf.isSimple.isNonnegSimple_negPart.add hp) := by
    simp only [heq]
  rw [simpleIntegral_add μ hf.isSimple.isNonnegSimple_posPart hn,
    simpleIntegral_add μ hf.isSimple.isNonnegSimple_negPart hp] at hi
  have hr := congrArg ENNReal.toReal hi
  rw [ENNReal.toReal_add hf.pos_finite hnfin, ENNReal.toReal_add hf.neg_finite hpfin] at hr
  unfold signedSimpleIntegral
  linarith

/-- Additivity of the integrable signed simple integral. -/
theorem signedSimpleIntegral_add (μ : SigmaValuation X) {f g : C X}
    (hf : SimpleIntegrable μ f) (hg : SimpleIntegrable μ g) :
    signedSimpleIntegral μ (f + g) (hf.add hg) =
      signedSimpleIntegral μ f hf + signedSimpleIntegral μ g hg := by
  have he : f + g = (C.posPart f + C.posPart g) - (C.negPart f + C.negPart g) := by
    have hf' : f = C.posPart f - C.negPart f := C.self_eq_posPart_sub_negPart f
    have hg' : g = C.posPart g - C.negPart g := C.self_eq_posPart_sub_negPart g
    linear_combination hf' + hg'
  rw [signedSimpleIntegral_of_difference μ (hf.add hg)
    (hf.isSimple.isNonnegSimple_posPart.add hg.isSimple.isNonnegSimple_posPart)
    (hf.isSimple.isNonnegSimple_negPart.add hg.isSimple.isNonnegSimple_negPart)
    (by rw [simpleIntegral_add μ hf.isSimple.isNonnegSimple_posPart
          hg.isSimple.isNonnegSimple_posPart]
        exact ENNReal.add_ne_top.mpr ⟨hf.pos_finite, hg.pos_finite⟩)
    (by rw [simpleIntegral_add μ hf.isSimple.isNonnegSimple_negPart
          hg.isSimple.isNonnegSimple_negPart]
        exact ENNReal.add_ne_top.mpr ⟨hf.neg_finite, hg.neg_finite⟩) he,
    simpleIntegral_add μ hf.isSimple.isNonnegSimple_posPart hg.isSimple.isNonnegSimple_posPart,
    simpleIntegral_add μ hf.isSimple.isNonnegSimple_negPart hg.isSimple.isNonnegSimple_negPart,
    ENNReal.toReal_add hf.pos_finite hg.pos_finite,
    ENNReal.toReal_add hf.neg_finite hg.neg_finite]
  unfold signedSimpleIntegral
  ring

theorem signedSimpleIntegral_neg (μ : SigmaValuation X) {f : C X}
    (hf : SimpleIntegrable μ f) :
    signedSimpleIntegral μ (-f) hf.neg = -signedSimpleIntegral μ f hf := by
  have he : -f = C.negPart f - C.posPart f := by
    have hd : f = C.posPart f - C.negPart f := C.self_eq_posPart_sub_negPart f
    linear_combination -hd
  rw [signedSimpleIntegral_of_difference μ hf.neg hf.isSimple.isNonnegSimple_negPart
    hf.isSimple.isNonnegSimple_posPart hf.neg_finite hf.pos_finite he]
  unfold signedSimpleIntegral
  ring

theorem signedSimpleIntegral_sub (μ : SigmaValuation X) {f g : C X}
    (hf : SimpleIntegrable μ f) (hg : SimpleIntegrable μ g) :
    signedSimpleIntegral μ (f - g) (hf.sub hg) =
      signedSimpleIntegral μ f hf - signedSimpleIntegral μ g hg := by
  simpa [sub_eq_add_neg, signedSimpleIntegral_neg μ hg] using signedSimpleIntegral_add μ hf hg.neg

/-- Homogeneity for every rational scalar, including negative scalars. -/
theorem signedSimpleIntegral_rat_smul (μ : SigmaValuation X) {f : C X}
    (hf : SimpleIntegrable μ f) (q : ℚ) :
    signedSimpleIntegral μ ((q : ℝ) • f) (hf.rat_smul q) =
      (q : ℝ) * signedSimpleIntegral μ f hf := by
  obtain ⟨s, hs, he⟩ := hf.isSimple.exists_partition
  rw [signedSimpleIntegral_eq_sum μ (hf.rat_smul q)
    (SimpleRep.isDisjointCover_mapCoeff (fun r => q * r) hs.1)
    (show (SimpleRep.scale q s).eval = (q : ℝ) • f by rw [SimpleRep.eval_scale, he]),
    signedSimpleIntegral_eq_sum μ hf hs.1 he]
  change (SimpleRep.scale q s).signedSum μ = (q : ℝ) * s.signedSum μ
  simp only [SimpleRep.signedSum, SimpleRep.scale, List.map_map, Function.comp_def, Rat.cast_mul]
  simp only [mul_assoc]
  exact List.sum_map_mul_left _ _ _

/-- On integrable nonnegative functions, the signed integral agrees with the old integral. -/
theorem signedSimpleIntegral_eq_nonneg (μ : SigmaValuation X) {f : C X}
    (hf : SimpleIntegrable μ f) (hn : IsNonnegSimple f) :
    signedSimpleIntegral μ f hf = (simpleIntegral μ f hn).toReal := by
  have hfin := (hn.integrable_iff μ).mp hf
  simpa using signedSimpleIntegral_of_difference μ hf hn IsNonnegSimple.zero
    hfin (by simp) (by simp)

@[simp] theorem signedSimpleIntegral_zero (μ : SigmaValuation X) :
    signedSimpleIntegral μ 0 (SimpleIntegrable.zero μ) = 0 := by
  simpa using signedSimpleIntegral_eq_nonneg μ (SimpleIntegrable.zero μ) IsNonnegSimple.zero

/-- An analytically nonnegative integrable simple function has nonnegative signed integral. -/
theorem signedSimpleIntegral_nonneg (μ : SigmaValuation X) {f : C X}
    (hf : SimpleIntegrable μ f) (h : C.AnLE' 0 f) :
    0 ≤ signedSimpleIntegral μ f hf := by
  have hn := (isNonnegSimple_iff f).mpr ⟨hf.isSimple, h⟩
  rw [signedSimpleIntegral_eq_nonneg μ hf hn]
  exact ENNReal.toReal_nonneg

/-- The signed integral respects the analytic order on integrable simple functions. -/
theorem signedSimpleIntegral_mono (μ : SigmaValuation X) {f g : C X}
    (hf : SimpleIntegrable μ f) (hg : SimpleIntegrable μ g) (h : C.AnLE' f g) :
    signedSimpleIntegral μ f hf ≤ signedSimpleIntegral μ g hg := by
  have hd : C.AnLE' 0 (g - f) := by
    have hh := h.add_right (-f)
    change C.AnLE' (f + -f) (g + -f) at hh
    simpa [sub_eq_add_neg] using hh
  have hi := signedSimpleIntegral_nonneg μ (hg.sub hf) hd
  rw [signedSimpleIntegral_sub μ hg hf] at hi
  exact sub_nonneg.mp hi

/-- An analytically nonpositive integrable simple function has nonpositive integral. -/
theorem signedSimpleIntegral_nonpos (μ : SigmaValuation X) {f : C X}
    (hf : SimpleIntegrable μ f) (h : C.AnLE' f 0) :
    signedSimpleIntegral μ f hf ≤ 0 := by
  simpa using signedSimpleIntegral_mono μ hf (SimpleIntegrable.zero μ) h

end LocaleLean.Integration
