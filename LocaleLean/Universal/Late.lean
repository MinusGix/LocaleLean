/-
Copyright (c) 2026 LocaleLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LocaleLean contributors
-/
import LocaleLean.Universal.Traitor
import Mathlib.Computability.Halting

/-! # Every universal prior errs later than can be computed

The total loss of a universal prior on a computable world is bounded, and the bound can be read off
a program for the world (`total_loss_le`). The time of the last error cannot. For every universal
law and every computable function `b` there is a world with a program `c` on which the predictor is
almost certainly wrong at some time after `b c` (`no_bound_on_errors`). So it is known how much a
universal prior can be misled, but not when this is over.

The worlds print zeros until some program halts, and ones from then on. A predictor that gives
positive mass to the sequence of zeros is surprised by almost every late halt
(`Semimeasure.late_one_unlikely`). If it had no late errors, one could decide which programs halt.
-/

open scoped ENNReal
open MeasureTheory Filter Encodable
open Nat.Partrec (Code)

namespace Universal

/-- The program `c` prints the sequence `ω` on every tape. -/
def Writes (c : Code) (ω : ℕ → Bool) : Prop := out (run c) = fun _ i => some (ω i)

/-! ### Halting times -/

/-- Has the program halted on input `0` within `t` steps? -/
def halted (a : Code) (t : ℕ) : Bool := (Code.evaln t a 0).isSome

theorem primrec_halted : Primrec₂ halted :=
  Primrec.option_isSome.comp (Code.primrec_evaln.comp (.pair (.pair .snd .fst) (.const 0)))

theorem halted_mono {a : Code} {s t : ℕ} (h : s ≤ t) (k : halted a s = true) :
    halted a t = true := by
  obtain ⟨x, hx⟩ := Option.isSome_iff_exists.mp k
  exact Option.isSome_iff_exists.mpr ⟨x, Code.evaln_mono h hx⟩

/-- **Halting times are not bounded by a computable function.** -/
theorem exists_late_halt {b : Code → ℕ} (hb : Computable b) :
    ∃ a h, b a ≤ h ∧ halted a h = true ∧ ∀ t < h, halted a t = false := by
  by_contra! bad
  have key (a : Code) : halted a (b a) = true ↔ (Code.eval a 0).Dom := by
    constructor
    · intro h
      obtain ⟨x, hx⟩ := Option.isSome_iff_exists.mp h
      exact Part.dom_iff_mem.mpr ⟨x, Code.evaln_sound hx⟩
    · intro h
      obtain ⟨x, hx⟩ := Part.dom_iff_mem.mp h
      obtain ⟨k, hk⟩ := Code.evaln_complete.mp hx
      have ex : ∃ k, halted a k = true := ⟨k, Option.isSome_iff_exists.mpr ⟨x, hk⟩⟩
      by_contra no
      have le : b a ≤ Nat.find ex := by
        by_contra! lt
        exact no (halted_mono lt.le (Nat.find_spec ex))
      obtain ⟨t, ht, k⟩ := bad a _ le (Nat.find_spec ex)
      exact Nat.find_min ex ht (by simpa using k)
  let dec : DecidablePred fun a : Code => (Code.eval a 0).Dom := fun a =>
    decidable_of_iff _ (key a)
  refine ComputablePred.halting_problem 0 ⟨dec, ?_⟩
  refine (primrec_halted.to_comp.comp .id hb).of_eq fun a => ?_
  rw [Bool.eq_iff_iff, decide_eq_true_iff]
  exact key a

/-- **Programs for a computable family of worlds can be computed.** -/
theorem exists_writes {W : Code → ℕ → Bool} (hW : Computable₂ W) :
    ∃ g : Code → Code, Computable g ∧ ∀ a, Writes (g a) (W a) := by
  obtain ⟨e, he⟩ := Code.exists_code.mp (show Partrec fun p : Code × List Bool × ℕ =>
    (Part.some (some (W p.1 p.2.2)) : Part (Option Bool)) from
      Computable.option_some.comp (hW.comp .fst (Computable.snd.comp .snd)))
  refine ⟨fun a => Code.curry e (encode a),
    (Code.primrec₂_curry.comp (.const e) .encode).to_comp, fun a => ?_⟩
  have comp : Computable (W a) := hW.comp (.const a) .id
  rw [Writes, out_run (isMachine_print comp) fun w i => ?_]
  · funext τ i
    exact (out_eq_some (isMachine_print comp)).mpr ⟨0, rfl⟩
  · rw [Code.eval_curry, he]
    have : Nat.pair (encode a) (encode (w, i)) = encode (a, w, i) := rfl
    rw [this]
    simp

/-! ### How much -/

theorem prior_ge {c : Code} {ω : ℕ → Bool} (h : Writes c ω) (n : ℕ) :
    (1 / 2) ^ (encode c + 1) ≤ (bits prior).mass (pre ω n) := by
  have k := law_run_le (encode c) 0 (cyl ((pre ω n).map some))
  rw [Nat.zero_add, Denumerable.ofNat_encode, law, h, Measure.map_const, measure_univ, one_smul,
    Measure.dirac_apply' _ (measurableSet_cyl _), Set.indicator_of_mem
      (by rw [map_pre, mem_cyl_pre]; exact fun _ _ => rfl)] at k
  have k' : 1 ≤ (2 ^ (encode c + 1) : ℝ≥0∞) * prior (cyl ((pre ω n).map some)) := k
  have r := ENNReal.toReal_mono (ENNReal.mul_ne_top (by simp)
    (MeasureTheory.measure_ne_top _ _)) k'
  rw [ENNReal.toReal_mul, ENNReal.toReal_one] at r
  have p : (0 : ℝ) < 2 ^ (encode c + 1) := by positivity
  change _ ≤ (prior (cyl ((pre ω n).map some))).toReal
  rw [one_div, inv_pow, inv_le_iff_one_le_mul₀ p, mul_comm]
  simpa using r

/-- **How much `prior` can be misled is known from a program.** On the world written by the program
with number `c`, its total loss is at most `c + 1` bits. -/
theorem total_loss_le {c : Code} {ω : ℕ → Bool} (h : Writes c ω) (N : ℕ) :
    ∑ t ∈ Finset.range N, (bits prior).loss ω t ≤ (encode c + 1) * Real.log 2 := by
  have p : (0 : ℝ) < (1 / 2) ^ (encode c + 1) := by positivity
  rw [Finset.range_eq_Ico]
  refine (Semimeasure.sum_loss_le p (prior_ge h) 0 N).trans ?_
  have m := (bits prior).mass_pre_le_one ω 0
  have q := p.trans_le (prior_ge h 0)
  refine (Real.log_le_log (div_pos q p) (div_le_div_of_nonneg_right m p.le)).trans_eq ?_
  rw [one_div, one_div, inv_pow, inv_inv, Real.log_pow]
  push_cast
  ring

/-! ### When -/

/-- After many zeros a one is unlikely, for a predictor that does not rule out the sequence of
zeros. -/
theorem Semimeasure.late_one_unlikely (M : Semimeasure) {δ : ℝ} (hδ : 0 < δ)
    (pos : ∀ n, δ ≤ M.mass (pre (fun _ => false) n)) {θ : ℝ} (hθ : θ < 1) :
    ∃ N, ∀ h ≥ N, M.mass (pre (fun _ => false) h ++ [true]) ≤
      (1 - θ) * M.mass (pre (fun _ => false) h) := by
  let m : ℕ → ℝ := fun n => M.mass (pre (fun _ => false) n)
  have lim := tendsto_atTop_ciInf (M.mass_pre_anti fun _ => false)
    ⟨0, by rintro _ ⟨n, rfl⟩; exact M.nonneg _⟩
  have diff := lim.sub (lim.comp (tendsto_add_atTop_nat 1))
  rw [sub_self] at diff
  have κ : 0 < (1 - θ) * δ := mul_pos (sub_pos.mpr hθ) hδ
  obtain ⟨N, hN⟩ := eventually_atTop.mp (diff.eventually_lt_const κ)
  refine ⟨N, fun h hh => ?_⟩
  have a : m h - m (h + 1) < (1 - θ) * δ := hN h hh
  have s := M.split (pre (fun _ => false) h)
  have e : m (h + 1) = M.mass (pre (fun _ => false) h ++ [false]) := by simp only [m, pre_succ]
  have l := mul_le_mul_of_nonneg_left (pos h) (sub_pos.mpr hθ).le
  simp only [m] at a e
  linarith

/-- The same for the errors: a predictor that gives positive mass to the zeros is almost certainly
wrong at late halts. -/
theorem Semimeasure.exists_late_error (M : Semimeasure) {δ : ℝ} (hδ : 0 < δ)
    (pos : ∀ n, δ ≤ M.mass (pre (fun _ => false) n)) {θ : ℝ} (hθ : θ < 1) {b : Code → ℕ}
    (hb : Computable b) : ∃ a, ∃ t ≥ b a, θ ≤ M.wrong (halted a) t := by
  obtain ⟨N, hN⟩ := M.late_one_unlikely hδ pos hθ
  obtain ⟨a, h, le, yes, no⟩ := exists_late_halt
    (Primrec.nat_max.to_comp.comp hb (.const N))
  refine ⟨a, h, (le_max_left _ _).trans le, ?_⟩
  have e : pre (halted a) h = pre (fun _ => false) h := pre_congr no
  have p := hδ.trans_le (pos h)
  rw [Semimeasure.wrong, Semimeasure.right, pre_succ, e, yes, le_sub_comm, div_le_iff₀ p]
  exact hN h ((le_max_right _ _).trans le)

/-- **When a universal prior stops being misled cannot be known from a program.** Let `b` be any
computable function. For every universal law some world, written by a program `c`, has an error of
size `θ` after time `b c`. Here `θ` can be as close to `1` as one likes. -/
theorem no_bound_on_errors {M : Measure (ℕ → Option Bool)} [IsProbabilityMeasure M]
    (hM : IsUniversalLaw Laws M) {θ : ℝ} (hθ : θ < 1) {b : Code → ℕ} (hb : Computable b) :
    ∃ c ω, Writes c ω ∧ ∃ t ≥ b c, θ ≤ (bits M).wrong ω t := by
  obtain ⟨g, hg, w⟩ := exists_writes primrec_halted.to_comp
  obtain ⟨δ, hδ, pos⟩ := Semimeasure.loss_bounded_iff.mp
    ((finite_loss_iff_computable hM fun _ => false).mpr (.const false))
  obtain ⟨a, t, ht, h⟩ := (bits M).exists_late_error hδ pos hθ (hb.comp hg)
  exact ⟨g a, _, w a, t, ht, h⟩

end Universal
