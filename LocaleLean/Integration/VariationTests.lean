/-
Copyright (c) 2026 LocaleLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LocaleLean contributors
-/
import LocaleLean.Integration.SubEvent

/-! # Testing finite sums of open tickets on complemented sublocales

A signed sum can be tested on its positive pieces in the lattice of
sublocales, even when none of its individual reports is decidable.
The proof splits along an open and its closed complement at each step.
It uses no countability assumption on the frame of opens.
-/

open scoped LocaleIntegral
namespace LocaleLean.Integration
open SigmaValuation SigmaSublocale SignedLayer
noncomputable section
variable {X : Type*} [SigmaFrame X] {μ : SigmaValuation X} [IsFiniteValuation μ]
  (fit : IsFitted X)

/-- Integrals of a finite real linear combination of open indicators,
tested on arbitrary sublocales. -/
inductive OpenSum (μ : SigmaValuation X) : (SigmaSublocale X → ℝ) → Prop where
  | zero : OpenSum μ (fun _ => 0)
  | term {f} (U : X) (c : ℝ) : OpenSum μ f →
      OpenSum μ (fun T => c * subMass μ (T ⊓ openSub U) + f T)

namespace OpenSum
variable {f g : SigmaSublocale X → ℝ}

omit [IsFiniteValuation μ] in
theorem add (hf : OpenSum μ f) (hg : OpenSum μ g) : OpenSum μ (fun T => f T + g T) := by
  induction hf with
  | zero => simpa using hg
  | term U c _ ih => simp_rw [add_assoc]; exact .term U c ih

omit [IsFiniteValuation μ] in
theorem neg (hf : OpenSum μ f) : OpenSum μ (fun T => -f T) := by
  induction hf with
  | zero => simp only [neg_zero]; exact .zero
  | term U c _ ih => simpa only [neg_mul, neg_add] using OpenSum.term U (-c) ih

omit [IsFiniteValuation μ] in
theorem sub (hf : OpenSum μ f) (hg : OpenSum μ g) : OpenSum μ (fun T => f T - g T) := by
  simpa only [sub_eq_add_neg] using hf.add hg.neg

omit [IsFiniteValuation μ] in
theorem sum (U : ℕ → X) (c : ℝ) (n : ℕ) :
    OpenSum μ (fun T => ∑ i ∈ Finset.range n, c * subMass μ (T ⊓ openSub (U i))) := by
  induction n with
  | zero => simp only [Finset.range_zero, Finset.sum_empty]; exact .zero
  | succ n ih => simp_rw [Finset.sum_range_succ, add_comm _ (c * _)]; exact .term (U n) c ih

include fit in
theorem disjoint (hf : OpenSum μ f) {A B} (h : Disjoint A B) : f (A ⊔ B) = f A + f B := by
  induction hf with
  | zero => simp
  | term U c _ ih =>
    dsimp only
    rw [inf_sup_right, subMass.disjoint μ fit (h.mono inf_le_left inf_le_left), ih]
    ring

include fit in
/-- The scalar offset is the value of previously inspected tickets on T. -/
private theorem local_sign (hf : OpenSum μ f) (T : SigmaSublocale X) (ht : IsComplemented T)
    (r : ℝ) :
    ∃ (x : L¹ₗ μ) (Z : SigmaSublocale X), Z ≤ T ∧ IsComplemented Z ∧
      (∀ V, x.integralOn V = f (T ⊓ openSub V) + r * subMass μ (T ⊓ openSub V)) ∧
      ‖x‖ ≤ 2 * (f Z + r * subMass μ Z) - (f T + r * subMass μ T) := by
  induction hf generalizing T r with
  | zero =>
    by_cases hr : 0 ≤ r
    · refine ⟨r • subEvent μ fit T, T, le_rfl, ht, ?_, ?_⟩
      · intro V; rw [integralOn_smul, integralOn_subEvent, zero_add]
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hr, norm_subEvent]
      linarith
    · refine ⟨r • subEvent μ fit T, ⊥, bot_le, ⟨⊤, isCompl_bot_top⟩, ?_, ?_⟩
      · intro V; rw [integralOn_smul, integralOn_subEvent, zero_add]
      rw [norm_smul, Real.norm_eq_abs, abs_of_neg (lt_of_not_ge hr), norm_subEvent, subMass.bot]
      linarith
  | @term f U c hf ih =>
    let A := T ⊓ openSub U
    let B := T ⊓ closedSub U
    have eq : A ⊔ B = T := by
      unfold A B
      rw [← inf_sup_left, openSub_sup_closedSub, inf_top_eq]
    have d : Disjoint A B := (openSub_isCompl_closedSub U).disjoint.mono inf_le_right inf_le_right
    obtain ⟨Q, hq⟩ := ht
    obtain ⟨x, Z, za, ⟨Z', cz⟩, hx, bx⟩ :=
      ih A ⟨_, hq.inf_sup (openSub_isCompl_closedSub U)⟩ (c + r)
    obtain ⟨y, W, wb, ⟨W', cw⟩, hy, by'⟩ :=
      ih B ⟨_, hq.inf_sup (closedSub_isCompl_openSub U)⟩ r
    let g := fun S => c * subMass μ (S ⊓ openSub U) + f S + r * subMass μ S
    have split {L R} (hl : L ≤ A) (hr : R ≤ B) :
        g (L ⊔ R) = (f L + (c + r) * subMass μ L) + (f R + r * subMass μ R) := by
      have de := d.mono hl hr
      have ld : L ⊓ openSub U = L := inf_eq_left.mpr (hl.trans inf_le_right)
      have rd : R ⊓ openSub U = ⊥ :=
        ((closedSub_isCompl_openSub U).disjoint.mono_left (hr.trans inf_le_right)).eq_bot
      unfold g
      rw [inf_sup_right, ld, rd, sup_bot_eq, hf.disjoint fit de, subMass.disjoint μ fit de]
      ring
    refine ⟨x+y, Z ⊔ W, (sup_le_sup za wb).trans eq.le, ⟨_, cz.sup_inf cw⟩, ?_, ?_⟩
    · intro V
      change (x+y).integralOn V = g (T ⊓ openSub V)
      rw [integralOn_add, hx, hy, ← eq, inf_sup_right,
        split (inf_le_left : A ⊓ openSub V ≤ A) (inf_le_left : B ⊓ openSub V ≤ B)]
    · change ‖x+y‖ ≤ 2 * g (Z ⊔ W) - g T
      have e := split (le_refl A) (le_refl B)
      rw [eq] at e
      rw [split za wb, e]
      linarith [norm_add_le x y]

include fit in
theorem realizes (hf : OpenSum μ f) : ∃ x : L¹ₗ μ, ∀ U, x.integralOn U = f (openSub U) := by
  obtain ⟨x, _, _, _, h, _⟩ := hf.local_sign fit ⊤ ⟨_, isCompl_top_bot⟩ 0
  exact ⟨x, fun U => by simpa using h U⟩

include fit in
theorem norm_test (hf : OpenSum μ f) {x : L¹ₗ μ} (hx : ∀ U, x.integralOn U = f (openSub U)) :
    ∃ Z, IsComplemented Z ∧ ‖x‖ ≤ 2 * f Z - f ⊤ := by
  obtain ⟨y, Z, _, hc, h, b⟩ := hf.local_sign fit ⊤ ⟨_, isCompl_top_bot⟩ 0
  have e : y = x := SignedLayer.ext fun U => by simpa [hx] using h U
  exact ⟨Z, hc, by simpa [e] using b⟩

end OpenSum
end
end LocaleLean.Integration
