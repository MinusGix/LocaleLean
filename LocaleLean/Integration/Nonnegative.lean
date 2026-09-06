/-
Copyright (c) 2026 LocaleLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LocaleLean contributors
-/
import LocaleLean.Integration.Lower

/-! # An explicit nonnegative domain for the lower integral

`NonnegFunction X` bundles a pointfree real function with analytic nonnegativity.
Its order is analytic, rather than the inherited order on σ-frame homomorphisms.
`nonnegIntegral` is the domain-explicit front end to `lowerIntegral`.

Constructing a bundle from an existing function requires a proof; positive-part
and absolute-value constructors explicitly change the function. No signed or
positive-part interpretation is silently assigned to the old `lowerIntegral`.
-/

universe u
namespace LocaleLean.Integration
open Reals
open scoped ENNReal

/-- A pointfree real function together with evidence of analytic nonnegativity. -/
structure NonnegFunction (X : Type u) [SigmaFrame X] where
  toC : C X
  nonneg : C.AnLE' 0 toC

namespace NonnegFunction
variable {X : Type u} [SigmaFrame X]

@[ext] theorem ext {f g : NonnegFunction X} (h : f.toC = g.toC) : f = g := by
  cases f
  cases g
  cases h
  rfl

theorem toC_injective : Function.Injective (toC : NonnegFunction X → C X) :=
  fun _ _ h => ext h

/-- Forgetting the proof returns the original pointfree function. -/
instance : Coe (NonnegFunction X) (C X) := ⟨toC⟩

instance : PartialOrder (NonnegFunction X) :=
  PartialOrder.lift (fun f => AnC.mk f.toC) (fun _ _ h => ext h)

/-- Comparisons between bundles always use the analytic order. -/
theorem le_iff {f g : NonnegFunction X} : f ≤ g ↔ C.AnLE' f.toC g.toC := Iff.rfl

noncomputable instance : Zero (NonnegFunction X) := ⟨⟨0, C.AnLE'.rfl 0⟩⟩

@[simp] theorem toC_zero : (0 : NonnegFunction X).toC = 0 := rfl

theorem zero_le (f : NonnegFunction X) : 0 ≤ f := f.nonneg

/-- Bundle a nonnegative simple function without changing it. -/
def ofSimple {f : C X} (hf : IsNonnegSimple f) : NonnegFunction X :=
  ⟨f, ((isNonnegSimple_iff f).mp hf).2⟩

@[simp] theorem toC_ofSimple {f : C X} (hf : IsNonnegSimple f) : (ofSimple hf).toC = f := rfl

/-- Clopen indicators are admissible nonnegative integrands. -/
noncomputable def char (S : Clopen X) : NonnegFunction X := ofSimple (IsNonnegSimple.char S)

@[simp] theorem toC_char (S : Clopen X) : (char S).toC = S.χ := rfl

/-- A real constant requires evidence that its value is nonnegative. -/
noncomputable def ofReal (r : ℝ) (hr : 0 ≤ r) : NonnegFunction X :=
  ⟨C.ofReal r, by
    have h := C.AnLE'_zero_posPart (C.ofReal r : C X)
    rwa [C.posPart_ofReal, max_eq_left hr] at h⟩

@[simp] theorem toC_ofReal (r : ℝ) (hr : 0 ≤ r) : (ofReal r hr : NonnegFunction X).toC =
    C.ofReal r := rfl

/-- Taking the positive part explicitly discards the negative values. -/
noncomputable def posPart (f : C X) : NonnegFunction X :=
  ⟨C.posPart f, C.AnLE'_zero_posPart f⟩

@[simp] theorem toC_posPart (f : C X) : (posPart f).toC = C.posPart f := rfl

/-- Absolute value explicitly replaces the input by its magnitude. -/
noncomputable def abs (f : C X) : NonnegFunction X :=
  ⟨C.abs f, C.ofReal_zero_AnLE'_abs f⟩

@[simp] theorem toC_abs (f : C X) : (abs f).toC = C.abs f := rfl

/-- Addition preserves the domain, without asserting additivity of its lower integral. -/
noncomputable def add (f g : NonnegFunction X) : NonnegFunction X :=
  ⟨f.toC + g.toC, by
    have h := f.nonneg.add g.nonneg
    change C.AnLE' (0 + 0) (f.toC + g.toC) at h
    simpa only [add_zero] using h⟩

@[simp] theorem toC_add (f g : NonnegFunction X) : (add f g).toC = f.toC + g.toC := rfl

/-- Every bundled integrand has an admissible simple minorant (at least zero). -/
theorem exists_simple_below (f : NonnegFunction X) :
    ∃ s : C X, IsNonnegSimple s ∧ C.AnLE' s f.toC :=
  (exists_nonnegSimple_below_iff f.toC).mpr f.nonneg

end NonnegFunction

variable {X : Type u} [SigmaFrame X]

/-- Integrate an explicitly nonnegative function using the existing lower integral. -/
noncomputable def nonnegIntegral (μ : SigmaValuation X) (f : NonnegFunction X) : ℝ≥0∞ :=
  lowerIntegral μ f.toC

theorem nonnegIntegral_eq_lowerIntegral (μ : SigmaValuation X) (f : NonnegFunction X) :
    nonnegIntegral μ f = lowerIntegral μ f.toC := rfl

/-- A proof-taking constructor preserves the old value exactly. -/
theorem nonnegIntegral_mk (μ : SigmaValuation X) (f : C X) (hf : C.AnLE' 0 f) :
    nonnegIntegral μ ⟨f, hf⟩ = lowerIntegral μ f := rfl

@[simp] theorem nonnegIntegral_zero (μ : SigmaValuation X) : nonnegIntegral μ 0 = 0 :=
  lowerIntegral_zero μ

theorem nonnegIntegral_mono (μ : SigmaValuation X) : Monotone (nonnegIntegral μ) :=
  fun _ _ h => lowerIntegral_mono μ h

/-- Agreement with the existing nonnegative simple integral includes infinite values. -/
@[simp] theorem nonnegIntegral_ofSimple (μ : SigmaValuation X) {f : C X}
    (hf : IsNonnegSimple f) :
    nonnegIntegral μ (NonnegFunction.ofSimple hf) = simpleIntegral μ f hf :=
  lowerIntegral_eq_simpleIntegral μ hf

@[simp] theorem nonnegIntegral_char (μ : SigmaValuation X) (S : Clopen X) :
    nonnegIntegral μ (NonnegFunction.char S) = μ S.elt := lowerIntegral_char μ S

/-- The new front end has the same usable upper-bound rule as the lower integral. -/
theorem nonnegIntegral_le_iff (μ : SigmaValuation X) (f : NonnegFunction X) (a : ℝ≥0∞) :
    nonnegIntegral μ f ≤ a ↔
      ∀ s : C X, ∀ hs : IsNonnegSimple s, C.AnLE' s f.toC → simpleIntegral μ s hs ≤ a :=
  lowerIntegral_le_iff μ f.toC a

end LocaleLean.Integration
