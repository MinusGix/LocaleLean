/-
Copyright (c) 2026 LocaleLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LocaleLean contributors
-/
import LocaleLean.Reals.Algebra
import LocaleLean.Reals.MinMaxOps
import Mathlib.Topology.Sets.Opens

/-! # Evaluating pointfree functions on a topological space -/
namespace Reals.C
open TopologicalSpace
variable {α : Type*} [TopologicalSpace α]

/-- Membership at a point, as a σ-frame homomorphism. -/
def opensPoint (x : α) : Opens α →σ Prop where
  toFun U := x ∈ U
  map_inf' _ _ := rfl
  map_top' := propext (by simp)
  map_bot' := propext (by simp)
  map_σSup' s := by
    apply propext
    change x ∈ (⨆ n, s n : Opens α) ↔ SigmaCompleteLattice.σSup (fun n => x ∈ s n)
    rw [Point.σSup_prop_iff, Opens.mem_iSup]

/-- The preimage-map representation of an ordinary continuous function. -/
noncomputable def ofContinuous (f : α → ℝ) (hf : Continuous f) : C (Opens α) :=
  (SigmaFrameHom.ofFrameHom (Opens.comap ⟨f, hf⟩)).comp toOpens

/-- Recover the ordinary real value of a pointfree function. -/
noncomputable def evaluate (F : C (Opens α)) (x : α) : ℝ :=
  realOfPoint ((opensPoint x).comp F)

theorem point_evaluate (F : C (Opens α)) (x : α) :
    pointOfReal (evaluate F x) = (opensPoint x).comp F := pointOfReal_realOfPoint _

@[simp] theorem mem_gen_evaluate (F : C (Opens α)) (x : α) (p q : ℚ) :
    x ∈ F (gen p q) ↔ (p : ℝ) < evaluate F x ∧ evaluate F x < (q : ℝ) := by
  have h := congrArg (fun pt : Point Reals => pt (gen p q)) (point_evaluate F x)
  exact (Iff.of_eq h).symm.trans (pointOfReal_gen _ _ _)

@[simp] theorem mem_upperRay_evaluate (F : C (Opens α)) (x : α) (p : ℚ) :
    x ∈ F (upperRay p) ↔ (p : ℝ) < evaluate F x := by
  have h := congrArg (fun pt : Point Reals => pt (upperRay p)) (point_evaluate F x)
  exact (Iff.of_eq h).symm.trans (Iff.of_eq (pointOfReal_upperRay _ _))

@[simp] theorem mem_lowerRay_evaluate (F : C (Opens α)) (x : α) (q : ℚ) :
    x ∈ F (lowerRay q) ↔ evaluate F x < (q : ℝ) := by
  have h := congrArg (fun pt : Point Reals => pt (lowerRay q)) (point_evaluate F x)
  exact (Iff.of_eq h).symm.trans (Iff.of_eq (pointOfReal_lowerRay _ _))

@[simp] theorem evaluate_ofContinuous (f : α → ℝ) (hf : Continuous f) (x : α) :
    evaluate (ofContinuous f hf) x = f x := by
  apply pointOfReal_injective
  rw [point_evaluate]
  apply hom_ext
  intro p q
  apply propext
  change f x ∈ toOpens (gen p q) ↔ pointOfReal (f x) (gen p q)
  rw [toOpens_gen]
  exact (pointOfReal_gen _ _ _).symm

@[simp] theorem mem_ofContinuous_gen (f : α → ℝ) (hf : Continuous f) (x : α) (p q : ℚ) :
    x ∈ ofContinuous f hf (gen p q) ↔ (p : ℝ) < f x ∧ f x < (q : ℝ) := by
  rw [mem_gen_evaluate, evaluate_ofContinuous]

@[simp] theorem mem_ofContinuous_upperRay (f : α → ℝ) (hf : Continuous f) (x : α) (p : ℚ) :
    x ∈ ofContinuous f hf (upperRay p) ↔ (p : ℝ) < f x := by
  rw [mem_upperRay_evaluate, evaluate_ofContinuous]

@[simp] theorem mem_ofContinuous_lowerRay (f : α → ℝ) (hf : Continuous f) (x : α) (q : ℚ) :
    x ∈ ofContinuous f hf (lowerRay q) ↔ f x < (q : ℝ) := by
  rw [mem_lowerRay_evaluate, evaluate_ofContinuous]

theorem evaluate_ext {F G : C (Opens α)} (h : ∀ x, evaluate F x = evaluate G x) : F = G := by
  apply hom_ext
  intro p q
  ext x
  change x ∈ F (gen p q) ↔ x ∈ G (gen p q)
  simp only [mem_gen_evaluate, h]

theorem anLE'_iff_evaluate_le (F G : C (Opens α)) :
    AnLE' F G ↔ ∀ x, evaluate F x ≤ evaluate G x := by
  constructor
  · intro h x
    by_contra hn
    obtain ⟨q, hqG, hqF⟩ := exists_rat_btwn (lt_of_not_ge hn)
    have hm := h.1 q ((mem_upperRay_evaluate F x q).mpr hqF)
    exact (not_lt_of_ge hqG.le) ((mem_upperRay_evaluate G x q).mp hm)
  · intro h
    constructor
    · intro p x hx
      exact (mem_upperRay_evaluate G x p).mpr (((mem_upperRay_evaluate F x p).mp hx).trans_le (h x))
    · intro q x hx
      exact (mem_lowerRay_evaluate F x q).mpr ((h x).trans_lt ((mem_lowerRay_evaluate G x q).mp hx))

@[simp] theorem evaluate_ofReal (r : ℝ) (x : α) : evaluate (ofReal r) x = r := by
  classical
  apply pointOfReal_injective
  rw [point_evaluate]
  apply hom_ext
  intro p q
  apply propext
  change x ∈ (ofReal r : C (Opens α)) (gen p q) ↔ _
  rw [ofReal_apply]
  change (x ∈ if pointOfReal r (gen p q) then (⊤ : Opens α) else ⊥) ↔ pointOfReal r (gen p q)
  by_cases h : pointOfReal r (gen p q)
  · rw [if_pos h]
    exact iff_of_true (Set.mem_univ x) h
  · rw [if_neg h]
    exact iff_of_false (Set.notMem_empty x) h

@[simp] theorem evaluate_add (F G : C (Opens α)) (x : α) :
    evaluate (F + G) x = evaluate F x + evaluate G x := by
  apply pointOfReal_injective
  rw [point_evaluate]
  exact add_of_pointOfReal (point_evaluate F x).symm (point_evaluate G x).symm

@[simp] theorem evaluate_neg (F : C (Opens α)) (x : α) :
    evaluate (-F) x = -evaluate F x := by
  apply pointOfReal_injective
  rw [point_evaluate]
  exact neg_of_pointOfReal (point_evaluate F x).symm

@[simp] theorem evaluate_sub (F G : C (Opens α)) (x : α) :
    evaluate (F - G) x = evaluate F x - evaluate G x := by
  change evaluate (F + -G) x = _
  rw [evaluate_add, evaluate_neg]
  ring

@[simp] theorem evaluate_mul (F G : C (Opens α)) (x : α) :
    evaluate (F * G) x = evaluate F x * evaluate G x := by
  apply pointOfReal_injective
  rw [point_evaluate]
  exact mul_of_pointOfReal (point_evaluate F x).symm (point_evaluate G x).symm

@[simp] theorem evaluate_smul (r : ℝ) (F : C (Opens α)) (x : α) :
    evaluate (r • F) x = r * evaluate F x := by
  rw [smul_def, evaluate_mul, evaluate_ofReal]

@[simp] theorem evaluate_abs (F : C (Opens α)) (x : α) :
    evaluate (C.abs F) x = |evaluate F x| := by
  apply pointOfReal_injective
  rw [point_evaluate, comp_abs, ← point_evaluate]
  rw [← ofReal_Prop_eq_pointOfReal, abs_ofReal, ofReal_Prop_eq_pointOfReal]

@[simp] theorem evaluate_posPart (F : C (Opens α)) (x : α) :
    evaluate (C.posPart F) x = Max.max (evaluate F x) 0 := by
  apply pointOfReal_injective
  rw [point_evaluate, comp_posPart, ← point_evaluate]
  rw [← ofReal_Prop_eq_pointOfReal, posPart_ofReal, ofReal_Prop_eq_pointOfReal]

/-- Evaluation recovers membership in every represented open. -/
theorem mem_evaluate (F : C (Opens α)) (x : α) (a : Reals) :
    x ∈ F a ↔ evaluate F x ∈ toOpens a := by
  have h := congrArg (fun pt : Point Reals => pt a) (point_evaluate F x)
  exact (Iff.of_eq h).symm.trans (pointOfReal_mem_iff _ _)

/-- The values recovered from a pointfree function vary continuously. -/
theorem continuous_evaluate (F : C (Opens α)) : Continuous (evaluate F) := by
  rw [continuous_def]
  intro s hs
  obtain ⟨a, ha⟩ := toOpens_surjective (⟨s, hs⟩ : Opens ℝ)
  have he : evaluate F ⁻¹' s = (F a : Set α) := by
    ext x
    change evaluate F x ∈ s ↔ x ∈ F a
    rw [mem_evaluate, ha]
    rfl
  rw [he]
  exact (F a).isOpen

@[simp] theorem ofContinuous_evaluate (F : C (Opens α)) :
    ofContinuous (evaluate F) (continuous_evaluate F) = F := by
  apply evaluate_ext
  intro x
  exact evaluate_ofContinuous _ _ _

@[simp] theorem evaluate_zero (x : α) : evaluate (0 : C (Opens α)) x = 0 :=
  evaluate_ofReal 0 x

@[simp] theorem evaluate_sum {ι : Type*} (s : Finset ι) (f : ι → C (Opens α)) (x : α) :
    evaluate (∑ i ∈ s, f i) x = ∑ i ∈ s, evaluate (f i) x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih => simp only [Finset.sum_insert hi, evaluate_add, ih]

end Reals.C
