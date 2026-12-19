/-
Copyright (c) 2026 LocaleLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LocaleLean contributors
-/

import LocaleLean.Integration.BoundedPrice

/-! # Countably many decisions in one bounded price

Use ternary digits 0 and 2 for the indicators. The gap between the
two possible leading digits reveals the first open. On either side
of the decision the remaining tail again has separated cuts.
-/

open scoped LocaleIntegral
namespace LocaleLean.Integration.Conditioning.Ternary
open SigmaCompleteLattice SigmaValuation LowerFunction
open SigmaSublocale (IsFitted WellInside)
noncomputable section
universe u v
variable {X : Type u} {Y : Type v} [SigmaFrame X] [SigmaFrame Y] (U : ℕ → X)

def scale (n : ℕ) : ℚ := 3⁻¹ ^ n

private theorem pos (n) : 0 < scale n := by unfold scale; positivity
private theorem third (n) : scale n = 3 * scale (n + 1) := by
  unfold scale
  rw [pow_succ]
  ring

/-- The first k payments starting at digit n. -/
def block (n : ℕ) : ℕ → 𝓛₊ X
  | 0 => 0
  | k + 1 => block (n + 1) k + LowerFunction.step (2 * scale (n + 1)) (U n)

def tail (n : ℕ) : 𝓛₊ X := supSeq (block U n)

theorem unfold_tail (n : ℕ) :
    tail U n = tail U (n + 1) + LowerFunction.step (2 * scale (n + 1)) (U n) := by
  unfold tail
  rw [supSeq_add]
  apply le_antisymm
  · apply supSeq_le
    rintro (_ | k)
    · exact bot_le
    exact le_supSeq (fun j => block U (n + 1) j + LowerFunction.step (2 * scale (n + 1)) (U n)) k
  · exact supSeq_le fun k => le_supSeq (block U n) (k + 1)

theorem upper (n : ℕ) {q : ℚ} (h : scale n ≤ q) : (tail U n).above q = ⊥ := by
  have bound (k i : ℕ) (r : ℚ) (hr : scale i ≤ r) : (block U i k).above r = ⊥ := by
    induction k generalizing i r with
    | zero =>
      rw [block, zero_above, ite_eq_right ((pos i).le.trans hr).not_gt]
    | succ k ih =>
      rw [block, add_step_above, ih _ r (by linarith [third i, pos (i + 1)]),
        ih _ _ (by linarith [third i]), inf_bot_eq, sup_bot_eq]
  rw [tail, supSeq_above]
  exact bot_unique (σSup_le _ _ fun k => (bound k n q h).le)

theorem bounded : tail U 0 ≤ 1 := by
  intro q
  change _ ≤ (indicator ⊤).above q
  rw [indicator_above]
  split_ifs with a h
  · exact le_top
  · exact le_top
  · exact (upper U 0 (by simpa [scale] using le_of_not_gt h)).le

theorem gap (n : ℕ) {q : ℚ} (a : scale (n + 1) ≤ q) (b : q < 2 * scale (n + 1)) :
    (tail U n).above q = U n := by
  rw [unfold_tail, add_step_above, upper _ _ a,
    (tail U _).negative _ (sub_neg.mpr b), inf_top_eq, bot_sup_eq]

variable (b : X →σ Y)

private theorem first (n : ℕ) (h : ((tail U n).pullback b).SeparatedCuts) :
    IsComplemented (b (U n)) := by
  have l : scale (n + 1) < 2 * scale (n + 1) := by linarith [pos (n + 1)]
  obtain ⟨q, lo, hi⟩ := exists_between l
  have w := h _ _ lo
  rw [pullback_above, pullback_above, gap _ _ lo.le hi, gap _ _ le_rfl l] at w
  obtain ⟨D, a, d⟩ := w
  exact ⟨D, IsCompl.of_eq a d⟩

/-- Peel one digit off a separated price by using the original cut
on the zero side and the translated cut on the two side. -/
private theorem next (n : ℕ) (h : ((tail U n).pullback b).SeparatedCuts) :
    ((tail U (n + 1)).pullback b).SeparatedCuts := by
  let c := 2 * scale (n + 1)
  let A := b (U n)
  let F := ((tail U n).pullback b).above
  let G := ((tail U (n + 1)).pullback b).above
  have e (q) : F q = G q ⊔ (A ⊓ G (q-c)) := by
    unfold F G A c
    rw [pullback_above, unfold_tail, add_step_above, b.map_sup, b.map_inf]
    rfl
  obtain ⟨D, comp⟩ := first U b n h
  change IsCompl A D at comp
  intro p q lt
  obtain ⟨R, a, d⟩ := h _ _ lt
  obtain ⟨S, f, g⟩ := h _ _ (add_lt_add_left lt c)
  change F q ⊓ R = ⊥ at a
  change F p ⊔ R = ⊤ at d
  change F (q+c) ⊓ S = ⊥ at f
  change F (p+c) ⊔ S = ⊤ at g
  change WellInside (G q) (G p)
  refine ⟨D ⊓ R ⊔ A ⊓ S, ?_, ?_⟩
  · have le : G q ≤ F q := by rw [e]; exact le_sup_left
    have ds : A ⊓ G q ≤ F (q+c) := by rw [e, add_sub_cancel_right]; exact le_sup_right
    have l : G q ⊓ R = ⊥ := bot_unique ((inf_le_inf_right _ le).trans a.le)
    have r : G q ⊓ A ⊓ S = ⊥ := by
      rw [inf_comm (G q)]
      exact bot_unique ((inf_le_inf_right _ ds).trans f.le)
    have z : G q ⊓ D ⊓ R = ⊥ := by rw [inf_right_comm, l, bot_inf_eq]
    rw [inf_sup_left, ← inf_assoc, ← inf_assoc (G q) A, z, r, sup_bot_eq]
  · apply top_unique
    rw [← comp.sup_eq_top]
    apply sup_le
    · have le : F (p+c) ≤ G p := by
        rw [e, add_sub_cancel_right]
        apply sup_le _ inf_le_right
        exact ((tail U (n + 1)).pullback b).antitone (le_add_of_nonneg_right
          (mul_nonneg (by norm_num) (pos _).le))
      calc
        A = A ⊓ (F (p+c) ⊔ S) := by rw [g, inf_top_eq]
        _ ≤ G p ⊔ (D ⊓ R ⊔ A ⊓ S) := by
          rw [inf_sup_left]
          exact sup_le_sup (inf_le_right.trans le) le_sup_right
    · have le : D ⊓ F p ≤ G p := by
        rw [e, inf_sup_left, ← inf_assoc D A, comp.symm.inf_eq_bot, bot_inf_eq, sup_bot_eq]
        exact inf_le_right
      calc
        D = D ⊓ (F p ⊔ R) := by rw [d, inf_top_eq]
        _ ≤ G p ⊔ (D ⊓ R ⊔ A ⊓ S) := by rw [inf_sup_left]; exact sup_le_sup le le_sup_left

theorem decisions (h : ((tail U 0).pullback b).SeparatedCuts) (n : ℕ) :
    IsComplemented (b (U n)) := by
  apply first
  induction n with
  | zero => exact h
  | succ n ih => exact next U b n ih

variable (μ : SigmaValuation X) [IsFiniteValuation μ] (fit : IsFitted X)

/-- Asking for this bounded continuous price decides every listed open. -/
theorem decides (n : ℕ) :
    IsComplemented (base fit (boundedPrice μ _ (bounded U)) (U n)) := by
  let s := boundedPrice μ _ (bounded U)
  let p : IntegrablePair μ := ⟨tail U 0, 0, ne_top_of_le_ne_top
    (by rw [layerIntegral_one]; exact μ.measure_ne_top _)
    (layerIntegral_mono μ (bounded U)), by simp⟩
  let q := p.pullback _ (law_base fit s)
  have rep := (readout_version fit s ()).represents fit (law_faithful fit s) p rfl
  exact decisions U _ (q.separated_of_rep (law_faithful fit s)
    (by simp [q, IntegrablePair.pullback, p]) rep) n

end
end LocaleLean.Integration.Conditioning.Ternary
