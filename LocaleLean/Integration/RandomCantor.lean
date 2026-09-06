/-
Copyright (c) 2026 LocaleLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LocaleLean contributors
-/
import LocaleLean.Integration.RandomQuotient
import LocaleLean.Integration.Cantor
import LocaleLean.CantorRandom
import LocaleLean.Regularity

/-! # Simple expectations on the random Cantor quotient

Fittedness of Cantor opens supplies the structural hypothesis of the random
quotient valuation. Finite rational payoffs retain their fair-coin expectations,
although no evaluation point of the original Cantor space lives in this sublocale.
-/
namespace CantorSpace
open LocaleLean.Integration Reals TopologicalSpace SigmaSublocale SigmaValuation
open scoped ENNReal

/-- Cantor opens satisfy fittedness, with no additional assumption. -/
theorem opens_isFitted : SigmaSublocale.IsFitted (Opens (ℕ → Bool)) :=
  RegularFitted.isFitted_opens

/-- The σ-frame of opens of the random Cantor locale. -/
abbrev RandomOpens := (Random.ran cantorValuation).Quotient

/-- The canonical map from Cantor opens to random Cantor opens. -/
noncomputable def randomMap : Opens (ℕ → Bool) →σ RandomOpens :=
  Quotient.mkHom (Random.ran cantorValuation)

/-- The fair-coin probability valuation on the random quotient. -/
noncomputable def randomValuation : SigmaValuation RandomOpens :=
  Random.quotientValuation cantorValuation opens_isFitted

instance : IsProbabilityValuation randomValuation :=
  inferInstanceAs (IsProbabilityValuation
    (Random.quotientValuation cantorValuation opens_isFitted))

@[simp] theorem randomValuation_map (U : Opens (ℕ → Bool)) :
    randomValuation (randomMap U) = cantorValuation U := rfl

theorem randomValuation_faithful : Random.IsFaithful randomValuation :=
  Random.quotientValuation_faithful cantorValuation opens_isFitted

instance : Nontrivial RandomOpens :=
  Random.quotient_nontrivial cantorValuation opens_isFitted (by
    rw [IsProbabilityValuation.measure_top]; exact one_ne_zero)

/-- Transport to the random quotient preserves nonnegative simple integration. -/
theorem random_simpleIntegral {f : C (Opens (ℕ → Bool))} (hf : IsNonnegSimple f) :
    simpleIntegral randomValuation (C.pullback randomMap f) (hf.pullback randomMap) =
      simpleIntegral cantorValuation f hf :=
  Random.simpleIntegral_quotient cantorValuation opens_isFitted hf

/-- Expectation of a source simple function after transport to the random quotient. -/
noncomputable def randomExpectation (f : C (Opens (ℕ → Bool))) (hf : IsSimple f) : ℝ :=
  signedSimpleIntegral randomValuation (C.pullback randomMap f)
    (hf.pullback randomMap).integrable

/-- Random quotient expectations agree with ordinary fair-coin simple expectations. -/
theorem randomExpectation_eq (f : C (Opens (ℕ → Bool))) (hf : IsSimple f) :
    randomExpectation f hf = expectation f hf :=
  Random.signedSimpleIntegral_quotient cantorValuation opens_isFitted hf.integrable

/-- Cylinder events keep their usual probability in the quotient. -/
theorem random_cylinder_probability (s : Finset ℕ) (w : ℕ → Bool) :
    randomValuation ((cylinder s w).map randomMap).elt = (2⁻¹ : ℝ≥0∞) ^ s.card :=
  cylinder_probability s w

/-- A payoff on the first `n` flips still has the uniform table average. -/
theorem randomExpectation_prefixPayoff (n : ℕ) (q : (Fin n → Bool) → ℚ) :
    randomExpectation (prefixPayoff n q) (prefixPayoff_isSimple n q) =
      (1 / 2 : ℝ) ^ n * ∑ w : Fin n → Bool, (q w : ℝ) := by
  rw [randomExpectation_eq, expectation_prefixPayoff]

/-- The expected number of heads remains `n / 2`. -/
theorem randomExpectation_headsCount (n : ℕ) :
    randomExpectation (headsCount n) (headsCount_isSimple n) = (n : ℝ) / 2 := by
  rw [randomExpectation_eq, expectation_headsCount]

/-- A centered flip retains zero signed expectation. -/
theorem randomExpectation_centered_flip (i : ℕ) :
    randomExpectation ((headsEvent i).χ - C.ofReal (1 / 2 : ℚ))
      ((IsSimple.char _).sub (IsSimple.ofRat _)) = 0 := by
  rw [randomExpectation_eq, expectation_centered_flip]

end CantorSpace
