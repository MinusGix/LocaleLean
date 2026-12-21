/-
Copyright (c) 2026 LocaleLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LocaleLean contributors
-/
import LocaleLean.Integration.NullReconstruction

/-! # Finite representatives of σ-finite null classes

Reweight a countable cover by finite opens. The resulting finite law
has the same outer-null sublocales, including on a nonfitted σ-frame.
The argument uses relative joins of open restrictions.
-/

namespace SigmaValuation
open scoped ENNReal
open SigmaCompleteLattice SigmaSublocale
variable {X : Type*} [SigmaFrame X] (μ : SigmaValuation X)

/-- A weighted sum of restrictions to opens. -/
noncomputable def weightedRestrictions (u : ℕ → X) (w : ℕ → ℝ≥0∞) : SigmaValuation X where
  toFun x := ∑' n, w n * μ (x ⊓ u n)
  map_bot' := by simp
  monotone' := fun _ _ le => tsum_le_tsum fun n =>
    mul_le_mul_right (μ.mono (inf_le_inf_right (u n) le)) _
  modular' x y := by
    rw [← tsum_add, ← tsum_add]
    apply tsum_congr
    intro n
    rw [← mul_add, ← mul_add, μ.modular, inf_sup_right,
      inf_inf_inf_comm x (u n) y (u n), inf_idem]
  σcontinuous' f hf := by
    let h (n k : ℕ) := w n * μ (f k ⊓ u n)
    have mono (n : ℕ) : Monotone (h n) := fun _ _ le =>
      mul_le_mul_right (μ.mono (inf_le_inf_right (u n) (hf le))) _
    have eq (n : ℕ) : w n * μ (σSup f ⊓ u n) = ⨆ k, h n k := by
      rw [SigmaFrame.σSup_inf_eq, μ.σcontinuous
        (show Monotone (fun k => f k ⊓ u n) from fun _ _ le =>
          inf_le_inf_right _ (hf le)), ENNReal.mul_iSup]
    simp_rw [eq, tsum_eq_iSup_sum, ENNReal.finsetSum_iSup_of_monotone mono]
    exact iSup_comm

theorem weightedRestrictions_apply (u : ℕ → X) (w : ℕ → ℝ≥0∞) (x : X) :
    μ.weightedRestrictions u w x = ∑' n, w n * μ (x ⊓ u n) := rfl

/-- A bound on opens passes to outer mass, even with an infinite multiplier. -/
theorem outerSub_div_le_of_le_mul (ν : SigmaValuation X) (c : ℝ≥0∞)
    (le : ∀ u, μ u ≤ c * ν u) (A : SigmaSublocale X) :
    μ.outerSub A / c ≤ ν.outerSub A :=
  _root_.le_iInf₂ fun u h => ENNReal.div_le_of_le_mul'
    ((μ.outerSub_le_of_le h).trans (le u))

/-- Each summand bounds the localized outer mass from above. -/
theorem weightedRestrictions_lower (u : ℕ → X) (w : ℕ → ℝ≥0∞)
    (A : SigmaSublocale X) (n : ℕ) :
    w n * μ.outerSub (A ⊓ openSub (u n)) ≤ (μ.weightedRestrictions u w).outerSub A := by
  refine _root_.le_iInf₂ fun v h => le_trans ?_ (le_tsum (fun i => w i * μ (v ⊓ u i)) n)
  apply mul_le_mul_right
  apply μ.outerSub_le_of_le
  rw [openSub_inf]
  exact inf_le_inf_right _ h

theorem weightedRestrictions_null_iff (u : ℕ → X) (w : ℕ → ℝ≥0∞)
    (pos : ∀ i, w i ≠ 0) (fin : ∑' i, w i ≠ ⊤)
    (A : SigmaSublocale X) (cov : A ≤ openSub (σSup u)) :
    A ∈ (μ.weightedRestrictions u w).nullPieces ↔ A ∈ μ.nullPieces := by
  let ν := μ.weightedRestrictions u w
  change ν.outerSub A = 0 ↔ μ.outerSub A = 0
  constructor
  · intro h
    have cover : SigmaSublocale.iSup (fun n => A ⊓ openSub (u n)) = A := by
      rw [← inf_openSub_σSup, inf_eq_left.mpr cov]
    rw [← cover]
    refine outerSub_iSup_null fun i => ?_
    exact (mul_eq_zero.mp (le_zero_iff.mp
      ((μ.weightedRestrictions_lower u w A i).trans h.le))).resolve_left (pos i)
  intro h
  have le (a : X) : ν a ≤ (∑' i, w i) * μ a := by
    rw [← ENNReal.tsum_mul_right]
    exact tsum_le_tsum fun _ => mul_le_mul_right (μ.mono inf_le_left) _
  have r := ν.outerSub_div_le_of_le_mul μ _ le A
  rw [h, le_zero_iff, ENNReal.div_eq_zero_iff] at r
  exact r.resolve_right fin

/-- Positive summable coefficients for a sequence of finite restrictions. -/
theorem finite_weights (u : ℕ → X) (fin : ∀ i, μ (u i) ≠ ⊤) :
    ∃ w : ℕ → ℝ≥0∞, (∀ i, w i ≠ 0) ∧ (∑' i, w i) ≠ ⊤ ∧
      IsFiniteValuation (μ.weightedRestrictions u w) := by
  let w (n : ℕ) := (2⁻¹ : ℝ≥0∞) ^ n / (1 + μ (u n))
  have pos (i : ℕ) : w i ≠ 0 := (ENNReal.div_pos (pow_ne_zero _ (by simp))
    (ENNReal.add_ne_top.mpr ⟨ENNReal.one_ne_top, fin i⟩)).ne'
  have sum : ∑' n, w n ≠ ⊤ := by
    refine ne_top_of_le_ne_top (b := (2 : ℝ≥0∞)) (by simp) ?_
    rw [← ENNReal.tsum_geometric_two]
    exact tsum_le_tsum fun n => (ENNReal.div_le_div_left le_self_add _).trans_eq (div_one _)
  refine ⟨w,pos,sum,⟨?_⟩⟩
  refine ne_top_of_le_ne_top (b := (2 : ℝ≥0∞)) (by simp) ?_
  rw [weightedRestrictions_apply, ← ENNReal.tsum_geometric_two]
  apply tsum_le_tsum
  intro i
  dsimp only
  rw [top_inf_eq, mul_comm]
  have h : μ (u i) ≤ 1 + μ (u i) := le_add_self
  exact (mul_le_mul_left h (w i)).trans ENNReal.mul_div_le

/-- Finite representation on the interval covered by a countable
family of finite opens. -/
theorem finite_on_cover (u : ℕ → X) (fin : ∀ i, μ (u i) ≠ ⊤) :
    ∃ ν : SigmaValuation X, IsFiniteValuation ν ∧
      ∀ A ≤ openSub (σSup u), A ∈ ν.nullPieces ↔ A ∈ μ.nullPieces := by
  obtain ⟨w,pos,sum,cost⟩ := μ.finite_weights u fin
  exact ⟨μ.weightedRestrictions u w,cost,μ.weightedRestrictions_null_iff u w pos sum⟩

/-- Every σ-finite valuation has a finite representative of the same
null class on the entire sublocale lattice. -/
theorem exists_finite_nullPieces [IsSigmaFiniteValuation μ] :
    ∃ ν : SigmaValuation X, IsFiniteValuation ν ∧ ν.nullPieces = μ.nullPieces := by
  obtain ⟨u, _, cov, fin⟩ := IsSigmaFiniteValuation.exists_cover (μ := μ)
  obtain ⟨ν,f,h⟩ := μ.finite_on_cover u fin
  exact ⟨ν, f, Set.ext fun A => h A (by rw [cov,openSub_top]; exact le_top)⟩

/-- The open cover need not be arranged in advance as an ascending chain. -/
theorem sigmaFinite_of_cover (u : ℕ → X) (fin : ∀ i, μ (u i) ≠ ⊤) (cov : σSup u = ⊤) :
    IsSigmaFiniteValuation μ := by
  refine ⟨partialSup u, partialSup_mono u, (σSup_eq_σSup_partialSup u).symm.trans cov, ?_⟩
  intro i
  induction i with
  | zero => simp
  | succ n ih =>
    rw [partialSup_succ]
    exact ne_top_of_le_ne_top (ENNReal.add_ne_top.mpr ⟨fin n,ih⟩) (μ.map_sup _ _)

end SigmaValuation
