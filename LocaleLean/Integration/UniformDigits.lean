/-
Copyright (c) 2026 LocaleLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LocaleLean contributors
-/

import LocaleLean.Integration.FiniteSeparation
import LocaleLean.Integration.TernaryDisplay

/-! # Reading the ternary digits uniformly

A sequence of clopen questions can be stored in one continuous
payoff in [0,1]. Uniform continuity on any patch is equivalent to
a finite-time decision there for every digit. Both the filtration
and the patch can be chosen after the payoff is fixed.
-/

open scoped LocaleIntegral
namespace LocaleLean.Integration.ObservationFiltration
open SigmaValuation SigmaCompleteLattice Conditioning.Ternary LowerFunction Reals
noncomputable section
universe u
variable {X : Type u} [SigmaFrame X] {μ : SigmaValuation X}
  {F : ObservationFiltration μ} {V U D : X}

theorem FiniteOn.opposite (h : F.FiniteOn V U) (c : IsCompl U D) : F.FiniteOn V D := by
  obtain ⟨n, dec⟩ := h
  refine ⟨n, fun i => ?_⟩
  rcases dec i with yes | no
  · exact .inr (c.disjoint.mono_left yes)
  exact .inl (c.le_right_iff.mpr no)

namespace Digits
variable (A : ℕ → X)

private theorem step (i : ℕ) (cl : IsComplemented (A i))
    (ok : F.Resolves V (tail A i).above) :
    F.FiniteOn V (A i) ∧ F.Resolves V (tail A (i+1)).above := by
  let c := 2 * scale (i+1)
  let u := (tail A i).above
  let v := (tail A (i+1)).above
  have pos : 0 < scale (i+1) := by unfold scale; positivity
  have room : scale (i+1) < c := by unfold c; linarith
  obtain ⟨r, lo, hi⟩ := exists_between room
  have bit := ok _ _ lo
  rw [gap A _ lo.le hi, gap A _ le_rfl room] at bit
  refine ⟨bit, ?_⟩
  obtain ⟨W, both⟩ := cl
  have split (p : ℚ) : v p = W ⊓ u p ⊔ A i ⊓ u (p+c) := by
    have off : W ⊓ u p = W ⊓ v p := by
      unfold u v
      rw [digit_cut A i p, inf_sup_left, ← inf_assoc, both.symm.inf_eq_bot,
        bot_inf_eq, sup_bot_eq]
    have on : A i ⊓ u (p+c) = A i ⊓ v p := by
      have le : v (p+c) ≤ v p := (tail _ _).antitone
        (le_add_of_nonneg_right (mul_nonneg (by norm_num) pos.le))
      rw [show u (p+c) = v (p+c) ⊔ A i ⊓ v p from
        (digit_cut A i (p+c)).trans (by unfold v c; rw [add_sub_cancel_right])]
      rw [inf_sup_left, ← inf_assoc, inf_idem, sup_eq_right.mpr (inf_le_inf_left _ le)]
    rw [off, on, ← inf_sup_right, both.symm.sup_eq_top, top_inf_eq]
  have opp : F.Separates V W W := FiniteOn.opposite bit both
  intro p q lt
  change F.Separates V (v q) (v p)
  rw [split q, split p]
  exact (opp.inf (ok _ _ lt)).sup (bit.inf (ok _ _ (add_lt_add_left lt c)))

theorem reads (cl : ∀ i, IsComplemented (A i)) (ok : F.Resolves V (tail A 0).above) :
    ∀ i, F.FiniteOn V (A i) := by
  have h (i) : F.Resolves V (tail A i).above := by
    induction i with
    | zero => exact ok
    | succ i ih => exact (step A i (cl i) ih).2
  exact fun i => (step A i (cl i) (h i)).1

private theorem approx (all : ∀ i, F.FiniteOn V (A i)) (k i : ℕ)
    (p q : ℚ) (lt : scale (i + k) < q - p) :
    F.Separates V ((tail A i).above q) ((tail A i).above p) := by
  induction k generalizing i p q with
  | zero =>
    rcases lt_or_ge p 0 with neg | nonneg
    · rw [(tail A i).negative _ neg]
      exact ⟨0, fun _ => .inl le_top⟩
    rw [upper A i (lt.le.trans (sub_le_self _ nonneg))]
    exact ⟨0, fun _ => .inr disjoint_bot_right⟩
  | succ k ih =>
    have le : scale (i+1+k) < q - p := by rwa [show i+1+k = i+(k+1) by omega]
    have bit : F.Separates V (A i) (A i) := all i
    rw [digit_cut A i q, digit_cut A i p]
    exact (ih _ _ _ le).sup (bit.inf (ih _ _ _ (by linarith only [le])))

theorem resolves (all : ∀ i, F.FiniteOn V (A i)) : F.Resolves V (tail A 0).above := by
  intro p q lt
  obtain ⟨k, small⟩ := exists_pow_lt_of_lt_one (sub_pos.mpr lt) (by norm_num : (3⁻¹ : ℚ) < 1)
  exact approx A all k 0 p q (by simpa [scale] using small)

theorem range {f : NonnegFunction X} (unit : f.toLower ≤ 1)
    {a b : ℚ} (ha : a < 0) (hb : 1 < b) : f.toC (gen a b) = ⊤ := by
  have z : f.toC (upperRay 1) = ⊥ := by
    change f.toLower.above 1 = ⊥
    apply bot_unique
    apply (unit 1).trans
    change (indicator (⊤ : X)).above 1 ≤ ⊥
    rw [indicator_above]
    norm_num
  have cov : f.toC (upperRay 1) ⊔ f.toC (lowerRay b) = ⊤ := by
    rw [← f.toC.map_sup, upperRay_sup_lowerRay_of_lt hb, f.toC.map_top]
  rw [z, bot_sup_eq] at cov
  rw [gen_eq_upperRay_inf_lowerRay, f.toC.map_inf, cov, inf_top_eq]
  exact f.toLower.negative _ ha

/-- The decision criterion holds on arbitrary patches without a
generating assumption or finite detectability of the patch. -/
theorem uniform_iff (cl : ∀ i, IsComplemented (A i)) {f : NonnegFunction X}
    (eq : f.toLower = tail A 0) :
    F.UniformOn f.toC V ↔ ∀ i, F.FiniteOn V (A i) := by
  have full := range (eq.le.trans (bounded A))
    (show (-1 : ℚ) < 0 by norm_num) (show (1 : ℚ) < 2 by norm_num)
  rw [uniformOn_iff, and_iff_right (show ∃ a b, V ≤ f.toC (gen a b) from
    ⟨_, _, full.ge.trans' le_top⟩)]
  change F.Resolves V f.toLower.above ↔ _
  rw [eq]
  exact ⟨reads A cl, resolves A⟩

/-- One continuous payoff encodes all the decisions. The observer
and payoff are independent of the presentation by finite tests. -/
theorem encode (D : ℕ → Clopen X) :
    ∃ f : NonnegFunction X, f.toLower ≤ 1 ∧
      ∀ (F : ObservationFiltration μ) V, F.UniformOn f.toC V ↔ ∀ i, F.FiniteOn V (D i).elt := by
  let U (i : ℕ) := (D i).elt
  have cl (i) : IsComplemented (U i) := ⟨_, (D i).isCompl'⟩
  obtain ⟨f, eq⟩ := continuous U cl
  exact ⟨f, eq.le.trans (bounded U), fun _ _ => uniform_iff U cl eq⟩

variable [IsFiniteValuation μ]

theorem represents {f : NonnegFunction X} (unit : f.toLower ≤ 1) :
    ∃ x : L¹ₗ μ, x.Represents f.toC := by
  have fin : LayerIntegrable μ f.toC := by
    rw [LayerIntegrable, abs_nonnegFunction]
    exact ne_top_of_le_ne_top (by rw [layerIntegral_one]; exact μ.measure_ne_top _)
      (layerIntegral_mono _ unit)
  exact ⟨_, fin, rfl⟩

theorem quote {f : NonnegFunction X} (unit : f.toLower ≤ 1)
    {x : L¹ₗ μ} (rep : x.Represents f.toC) (P : Observation μ) (i : P.Index) :
    P.quote x i ∈ Set.Icc 0 1 := by
  constructor
  · by_contra! bad
    obtain ⟨p, lo, hi⟩ := exists_rat_btwn bad
    have h := range unit (show p < 0 by exact_mod_cast hi) (show (1 : ℚ) < 2 by norm_num)
    exact lo.not_ge (P.quote_of_interval rep (i := i) (h.ge.trans' le_top)).1
  by_contra! bad
  obtain ⟨q, lo, hi⟩ := exists_rat_btwn bad
  have h := range unit (show (-1 : ℚ) < 0 by norm_num) (show (1 : ℚ) < q by exact_mod_cast lo)
  exact hi.not_ge (P.quote_of_interval rep (i := i) (h.ge.trans' le_top)).2

end Digits
end
end LocaleLean.Integration.ObservationFiltration
