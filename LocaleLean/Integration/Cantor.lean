/-
Copyright (c) 2026 LocaleLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LocaleLean contributors
-/
import LocaleLean.CantorSpace
import LocaleLean.Integration.ClopenTopology
import LocaleLean.Integration.SignedRestriction

/-! # Cantor cylinder expectations

Finite-coordinate cylinder events are clopen and have probability `2⁻¹ ^ card`.
Their pointfree indicators and rational combinations can be integrated with the
simple-function API. Prefix payoffs give finite decision tables on coin flips.
-/
namespace CantorSpace
open LocaleLean.Integration Reals TopologicalSpace MeasureTheory
open scoped ENNReal

/-- Sequences agreeing with `w` on the specified finite set of coordinates. -/
def cylinderSet (s : Finset ℕ) (w : ℕ → Bool) : Set (ℕ → Bool) :=
  {x | ∀ i ∈ s, x i = w i}

theorem cylinderSet_isClopen (s : Finset ℕ) (w : ℕ → Bool) : IsClopen (cylinderSet s w) := by
  have he : cylinderSet s w = ⋂ i ∈ s, {x : ℕ → Bool | x i = w i} := by ext x; simp [cylinderSet]
  rw [he]
  apply isClopen_biInter_finset
  intro i _
  exact (isClopen_discrete {w i}).preimage (continuous_apply i)

/-- The cylinder event as a complemented open, ready for the characteristic-function API. -/
def cylinder (s : Finset ℕ) (w : ℕ → Bool) : Clopen (Opens (ℕ → Bool)) :=
  Clopen.ofIsClopen (cylinderSet s w) (cylinderSet_isClopen s w)

@[simp] theorem mem_cylinder (s : Finset ℕ) (w x : ℕ → Bool) :
    x ∈ (cylinder s w).elt ↔ ∀ i ∈ s, x i = w i := Iff.rfl

/-- Each specified flip contributes a factor of one half. -/
theorem cylinder_probability (s : Finset ℕ) (w : ℕ → Bool) :
    cantorValuation (cylinder s w).elt = (2⁻¹ : ℝ≥0∞) ^ s.card := by
  change Measure.infinitePi (fun _ : ℕ => fairCoin) (Set.pi (s : Set ℕ) (fun i => {w i})) = _
  rw [Measure.infinitePi_pi _ (by intros; measurability)]
  simp only [fairCoin_singleton, Finset.prod_const]

/-- A prefix event specifies the first `n` flips. -/
def prefixCylinder {n : ℕ} (w : Fin n → Bool) : Clopen (Opens (ℕ → Bool)) :=
  cylinder (Finset.range n) (fun i => if h : i < n then w ⟨i, h⟩ else false)

@[simp] theorem mem_prefix {n : ℕ} (w : Fin n → Bool) (x : ℕ → Bool) :
    x ∈ (prefixCylinder w).elt ↔ ∀ i : Fin n, x i = w i := by
  simp only [prefixCylinder, mem_cylinder, Finset.mem_range]
  constructor
  · intro h i
    simpa only [dif_pos i.isLt] using h i i.isLt
  · intro h i hi
    simpa only [dif_pos hi] using h ⟨i, hi⟩

@[simp] theorem prefix_probability {n : ℕ} (w : Fin n → Bool) :
    cantorValuation (prefixCylinder w).elt = (2⁻¹ : ℝ≥0∞) ^ n := by
  simp [prefixCylinder, cylinder_probability]

/-- Expectation of a rational simple function under the fair-coin valuation. -/
noncomputable def expectation (f : C (Opens (ℕ → Bool))) (hf : IsSimple f) : ℝ :=
  signedSimpleIntegral cantorValuation f hf.integrable

@[simp] theorem expectation_zero : expectation 0 IsSimple.zero = 0 := signedSimpleIntegral_zero _

theorem expectation_add {f g : C (Opens (ℕ → Bool))} (hf : IsSimple f) (hg : IsSimple g) :
    expectation (f + g) (hf.add hg) = expectation f hf + expectation g hg :=
  signedSimpleIntegral_add _ hf.integrable hg.integrable

theorem expectation_rat_smul {f : C (Opens (ℕ → Bool))} (hf : IsSimple f) (q : ℚ) :
    expectation ((q : ℝ) • f) (hf.rat_smul q) = (q : ℝ) * expectation f hf :=
  signedSimpleIntegral_rat_smul _ hf.integrable q

@[simp] theorem expectation_char (S : Clopen (Opens (ℕ → Bool))) :
    expectation S.χ (IsSimple.char S) = (cantorValuation S.elt).toReal := by
  rw [expectation, signedSimpleIntegral_eq_nonneg _ _ (IsNonnegSimple.char S), simpleIntegral_char]

theorem expectation_cylinder (s : Finset ℕ) (w : ℕ → Bool) :
    expectation (cylinder s w).χ (IsSimple.char _) = (1 / 2 : ℝ) ^ s.card := by
  rw [expectation_char, cylinder_probability]
  simp

theorem expectation_prefix {n : ℕ} (w : Fin n → Bool) :
    expectation (prefixCylinder w).χ (IsSimple.char _) = (1 / 2 : ℝ) ^ n := by
  rw [expectation_char, prefix_probability]
  simp

/-- Finite expectation sums use the signed integral's additivity. -/
theorem expectation_sum {ι : Type*} (s : Finset ι) (f : ι → C (Opens (ℕ → Bool)))
    (hf : ∀ i, IsSimple (f i)) :
    expectation (∑ i ∈ s, f i) (IsSimple.sum s f (fun i _ => hf i)) =
      ∑ i ∈ s, expectation (f i) (hf i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    rw [expectation_add (hf i) (IsSimple.sum s f (fun j _ => hf j)), ih]

/-- A rational payoff table indexed by the first `n` coin flips. -/
noncomputable def prefixPayoff (n : ℕ) (q : (Fin n → Bool) → ℚ) : C (Opens (ℕ → Bool)) :=
  ∑ w : Fin n → Bool, (q w : ℝ) • (prefixCylinder w).χ

theorem prefixPayoff_isSimple (n : ℕ) (q : (Fin n → Bool) → ℚ) : IsSimple (prefixPayoff n q) :=
  IsSimple.sum_smul_char Finset.univ q prefixCylinder

/-- A finite payoff's expectation is the uniform average of its table entries. -/
theorem expectation_prefixPayoff (n : ℕ) (q : (Fin n → Bool) → ℚ) :
    expectation (prefixPayoff n q) (prefixPayoff_isSimple n q) =
      (1 / 2 : ℝ) ^ n * ∑ w : Fin n → Bool, (q w : ℝ) := by
  change expectation (∑ w : Fin n → Bool, (q w : ℝ) • (prefixCylinder w).χ) _ = _
  rw [expectation_sum _ _ (fun w => IsSimple.smul_char (q w) (prefixCylinder w))]
  simp only [expectation_rat_smul (IsSimple.char _), expectation_prefix]
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro w _
  exact mul_comm _ _

/-- Distinct bit patterns give disjoint prefix cylinders. -/
theorem prefix_disjoint {n : ℕ} {v w : Fin n → Bool} (h : v ≠ w) :
    Disjoint (prefixCylinder v) (prefixCylinder w) := by
  apply disjoint_iff.mpr
  apply Clopen.ext
  ext x
  change (x ∈ (prefixCylinder v).elt ∧ x ∈ (prefixCylinder w).elt) ↔ False
  rw [mem_prefix, mem_prefix]
  constructor
  · rintro ⟨hv, hw⟩
    exact h (funext fun i => (hv i).symm.trans (hw i))
  · exact False.elim

/-- Every sequence belongs to exactly one cylinder at a fixed prefix length. -/
theorem existsUnique_prefix (n : ℕ) (x : ℕ → Bool) :
    ∃! w : Fin n → Bool, x ∈ (prefixCylinder w).elt := by
  refine ⟨fun i => x i, by simp, ?_⟩
  intro w hw
  exact funext fun i => ((mem_prefix w x).mp hw i).symm

/-- The payoff really has the specified coefficient on each prefix cell. -/
theorem prefixPayoff_mul_char (n : ℕ) (q : (Fin n → Bool) → ℚ) (w : Fin n → Bool) :
    prefixPayoff n q * (prefixCylinder w).χ = (q w : ℝ) • (prefixCylinder w).χ := by
  classical
  unfold prefixPayoff
  rw [Finset.sum_mul, Finset.sum_eq_single w]
  · rw [smul_mul_assoc, Clopen.χ_mul_of_le le_rfl]
  · intro v _ hv
    rw [smul_mul_assoc, Clopen.χ_mul_of_disjoint (prefix_disjoint hv), smul_zero]
  · simp

/-- The event that coordinate `i` is a head (`true`). -/
def headsEvent (i : ℕ) : Clopen (Opens (ℕ → Bool)) := cylinder {i} (fun _ => true)

@[simp] theorem mem_headsEvent (i : ℕ) (x : ℕ → Bool) :
    x ∈ (headsEvent i).elt ↔ x i = true := by simp [headsEvent]

/-- Each individual flip has expectation one half. -/
theorem expectation_heads (i : ℕ) :
    expectation (headsEvent i).χ (IsSimple.char _) = (1 / 2 : ℝ) := by
  simpa [headsEvent] using expectation_cylinder {i} (fun _ => true)

/-- Count heads among the first `n` flips. -/
noncomputable def headsCount (n : ℕ) : C (Opens (ℕ → Bool)) :=
  ∑ i ∈ Finset.range n, (headsEvent i).χ

theorem headsCount_isSimple (n : ℕ) : IsSimple (headsCount n) :=
  IsSimple.sum _ _ (fun _ _ => IsSimple.char _)

theorem expectation_headsCount (n : ℕ) :
    expectation (headsCount n) (headsCount_isSimple n) = (n : ℝ) / 2 := by
  change expectation (∑ i ∈ Finset.range n, (headsEvent i).χ) _ = _
  rw [expectation_sum _ _ (fun _ => IsSimple.char _)]
  simp only [expectation_heads, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  ring

/-- Centering a flip subtracts its mean and gives expectation zero. -/
theorem expectation_centered_flip (i : ℕ) :
    expectation ((headsEvent i).χ - C.ofReal (1 / 2 : ℚ))
      ((IsSimple.char _).sub (IsSimple.ofRat _)) = 0 := by
  change signedSimpleIntegral cantorValuation _ _ = _
  rw [signedSimpleIntegral_sub cantorValuation (IsSimple.char _).integrable
    (IsSimple.ofRat (1 / 2 : ℚ)).integrable]
  have hc : signedSimpleIntegral cantorValuation (C.ofReal ((1 / 2 : ℚ) : ℝ))
      (IsSimple.ofRat _).integrable = (1 / 2 : ℝ) := by
    rw [signedSimpleIntegral_eq_nonneg _ _ (IsNonnegSimple.ofRat (by norm_num))]
    rw [simpleIntegral_ofRat _ (by norm_num)]
    simp [SigmaValuation.IsProbabilityValuation.measure_top]
  change expectation (headsEvent i).χ (IsSimple.char _) - _ = _
  rw [expectation_heads, hc]
  ring

end CantorSpace
