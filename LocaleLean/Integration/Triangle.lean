/-
Copyright (c) 2026 LocaleLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LocaleLean contributors
-/
import LocaleLean.Integration.Horizontal
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Horizontal area of the unit right triangle -/

namespace LocaleLean.Integration.Horizontal
open scoped ENNReal
variable {w : ℚ → ℝ≥0∞} (hw : ∀ q : ℚ, 0 ≤ q → w q = ENNReal.ofReal (1 - (q : ℝ)))

include hw

/-- Bound each strip by the difference of two triangular areas. -/
private theorem triangle_upper {l : List ℚ} {a : ℚ} (ha : 0 ≤ a)
    (hl : (a :: l).Pairwise (· ≤ ·)) :
    strips w a l ≤ ENNReal.ofReal (max (1 - (a : ℝ)) 0 ^ 2 / 2) := by
  induction l generalizing a with
  | nil => exact bot_le
  | cons b l ih =>
    obtain ⟨h, ht⟩ := List.pairwise_cons.mp hl
    have hab := h b (by simp)
    have hab' : (a : ℝ) ≤ b := by exact_mod_cast hab
    have hb := ha.trans hab
    rw [strips, hw b hb]
    refine (add_le_add le_rfl (ih hb ht)).trans ?_
    rcases le_total 1 (b : ℝ) with h1 | h1
    · simp [max_eq_right (sub_nonpos.mpr h1), ENNReal.ofReal_of_nonpos (sub_nonpos.mpr h1)]
    · rw [max_eq_left (sub_nonneg.mpr h1), max_eq_left (sub_nonneg.mpr (hab'.trans h1)),
        ← ENNReal.ofReal_mul (sub_nonneg.mpr hab'),
        ← ENNReal.ofReal_add (mul_nonneg (sub_nonneg.mpr hab') (sub_nonneg.mpr h1))
          (by positivity)]
      exact ENNReal.ofReal_le_ofReal (by nlinarith [sq_nonneg ((b : ℝ) - a)])

/-- With mesh d the missing area above a is at most (1-a)d/2. Stop as soon
as less than one full strip remains. -/
private theorem triangle_lower (d : ℚ) (hd : 0 < d) (n : ℕ) {a : ℚ}
    (ha : 0 ≤ a) (ha' : a ≤ 1) (hn : 1 ≤ a + n * d) :
    ∃ l : List ℚ, (a :: l).Pairwise (· ≤ ·) ∧
      ENNReal.ofReal ((1 - (a : ℝ)) * (1 - a - d) / 2) ≤ strips w a l := by
  induction n generalizing a with
  | zero =>
    have he : a = 1 := le_antisymm ha' (by simpa using hn)
    exact ⟨[], by simp, by simp [he, strips]⟩
  | succ n ih =>
    rcases le_total 1 (a + d) with h | h
    · refine ⟨[], by simp, ?_⟩
      have h₁ : (a : ℝ) ≤ 1 := by exact_mod_cast ha'
      have h₂ : (1 : ℝ) ≤ a + (d : ℝ) := by exact_mod_cast h
      rw [ENNReal.ofReal_of_nonpos (div_nonpos_of_nonpos_of_nonneg
        (mul_nonpos_of_nonneg_of_nonpos (by linarith) (by linarith)) (by norm_num))]
      exact bot_le
    · have hb := add_nonneg ha hd.le
      obtain ⟨l, hl, hlower⟩ := ih hb h (by push_cast at hn; linarith)
      refine ⟨(a + d) :: l, List.pairwise_cons.mpr ⟨?_, hl⟩, ?_⟩
      · intro b hmem
        rcases List.mem_cons.mp hmem with rfl | ht
        · exact le_add_of_nonneg_right hd.le
        · exact (le_add_of_nonneg_right hd.le).trans ((List.pairwise_cons.mp hl).1 b ht)
      · rw [strips, hw _ hb]
        refine le_trans ?_ (add_le_add le_rfl hlower)
        rw [← ENNReal.ofReal_mul (sub_nonneg.mpr (by exact_mod_cast
          (le_add_of_nonneg_right hd.le : a ≤ a + d)))]
        refine le_trans ?_ ENNReal.ofReal_add_le
        apply ENNReal.ofReal_le_ofReal
        push_cast
        exact le_of_eq (by ring)

/-- The area is 1/2, obtained solely from the rational strip sums. -/
theorem area_triangle : area w = ENNReal.ofReal (1 / 2) := by
  apply le_antisymm
  · apply iSup_le
    intro l
    simpa using triangle_upper hw (le_refl 0) l.property
  · by_contra! h
    have hf := ne_top_of_lt (h.trans_le le_top)
    have hs := (ENNReal.lt_ofReal_iff_toReal_lt hf).mp h
    obtain ⟨d, hd, hd'⟩ := exists_rat_btwn (show 0 < 1 - 2 * (area w).toReal by linarith)
    have hdQ : 0 < d := by exact_mod_cast hd
    obtain ⟨n, hn⟩ := exists_nat_gt (1 / d)
    obtain ⟨l, hl, hlo⟩ := triangle_lower hw d hdQ n le_rfl zero_le_one
      (by simpa using ((div_lt_iff₀ hdQ).mp hn).le)
    have he := (ENNReal.ofReal_le_iff_le_toReal hf).mp
      (hlo.trans (le_iSup (fun p : Levels => strips w 0 p.val) ⟨l, hl⟩))
    push_cast at he
    linarith

end LocaleLean.Integration.Horizontal
