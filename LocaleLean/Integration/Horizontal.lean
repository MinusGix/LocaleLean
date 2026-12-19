/-
Copyright (c) 2026 LocaleLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LocaleLean contributors
-/
import LocaleLean.Measure.SigmaValuation
import Mathlib.Data.List.Sort
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Algebra.Order.Archimedean.Real.Basic

/-! # Horizontal lower sums

For a decreasing width function w, sample at the upper edge of each strip.
Sorted lists can repeat a level since zero-height strips cost zero, even at
infinite width. Refinement increases the sum, so two width functions can
share a partition when computing the area of their sum.

Adapted from Steven Vickers, *A localic theory of lower and upper integrals*,
Definition 9, using classical extended nonnegative real values.
-/

namespace LocaleLean.Integration.Horizontal
open scoped ENNReal
noncomputable section

/-- Nondecreasing levels starting at zero (the initial zero is implicit). -/
abbrev Levels := {l : List ℚ // (0 :: l).Pairwise (· ≤ ·)}

/-- Sum over successive strips, starting at a. -/
def strips (w : ℚ → ℝ≥0∞) (a : ℚ) : List ℚ → ℝ≥0∞
  | [] => 0
  | b :: l => ENNReal.ofReal ((b : ℝ) - a) * w b + strips w b l

/-- Area under the width profile, approximated from below. -/
def area (w : ℚ → ℝ≥0∞) : ℝ≥0∞ := ⨆ l : Levels, strips w 0 l.val

variable {w v : ℚ → ℝ≥0∞}

theorem strips_mono (h : w ≤ v) (a : ℚ) (l : List ℚ) : strips w a l ≤ strips v a l := by
  induction l generalizing a with
  | nil => exact le_rfl
  | cons b l ih => exact add_le_add (mul_le_mul_right (h b) _) (ih b)

theorem area_mono (h : w ≤ v) : area w ≤ area v :=
  iSup_mono fun _ => strips_mono h _ _

private theorem insert_first (hw : Antitone w) {a b : ℚ} {l : List ℚ}
    (hab : a ≤ b) (hl : ∀ x ∈ l, b ≤ x) :
    strips w a l ≤ strips w a (b :: l) := by
  cases l with
  | nil => exact bot_le
  | cons c l =>
    have hbc := hl c (by simp)
    have e : (c : ℝ) - a = ((b : ℝ) - a) + (c - b) := (sub_add_sub_cancel _ _ _).symm.trans
      (by rw [add_comm])
    simp only [strips]
    rw [e, ENNReal.ofReal_add (sub_nonneg.mpr (by exact_mod_cast hab))
      (sub_nonneg.mpr (by exact_mod_cast hbc)), add_mul, add_assoc]
    exact add_le_add (mul_le_mul_right (hw hbc) _) le_rfl

theorem strips_refine (hw : Antitone w) {l m : List ℚ} (h : l.Sublist m)
    {a : ℚ} (hm : (a :: m).Pairwise (· ≤ ·)) : strips w a l ≤ strips w a m := by
  induction h generalizing a with
  | slnil => exact le_rfl
  | @cons l m b h ih =>
    obtain ⟨ha, hb⟩ := List.pairwise_cons.mp hm
    exact (insert_first hw (ha b (by simp))
      (fun x hx => (List.pairwise_cons.mp hb).1 x (h.subset hx))).trans
      (add_le_add le_rfl (ih hb))
  | cons_cons b _ ih => exact add_le_add le_rfl (ih (List.pairwise_cons.mp hm).2)

/-- Any two rational partitions admit a common refinement. -/
theorem common (l m : Levels) :
    ∃ k : Levels, l.val.Sublist k.val ∧ m.val.Sublist k.val := by
  obtain ⟨hl, sl⟩ := List.pairwise_cons.mp l.property
  obtain ⟨hm, sm⟩ := List.pairwise_cons.mp m.property
  let k := (l.val ++ m.val).insertionSort (· ≤ ·)
  have hk : (0 :: k).Pairwise (· ≤ ·) := by
    refine List.pairwise_cons.mpr ⟨?_, List.pairwise_insertionSort _ _⟩
    intro x hx
    rcases List.mem_append.mp ((List.mem_insertionSort _).mp hx) with h | h
    · exact hl x h
    · exact hm x h
  exact ⟨⟨k, hk⟩, List.sublist_insertionSort sl (List.sublist_append_left _ _),
    List.sublist_insertionSort sm (List.sublist_append_right _ _)⟩

private theorem strips_add (a : ℚ) (l : List ℚ) :
    strips (fun q => w q + v q) a l = strips w a l + strips v a l := by
  induction l generalizing a with
  | nil => simp [strips]
  | cons b l ih =>
    simp only [strips, mul_add, ih]
    ac_rfl

/-- Additivity in the widths, used for disjoint regions of the domain. -/
theorem area_add (hw : Antitone w) (hv : Antitone v) :
    area (fun q => w q + v q) = area w + area v := by
  unfold area
  simp_rw [strips_add]
  symm
  apply ENNReal.iSup_add_iSup
  intro l m
  obtain ⟨k, hl, hm⟩ := common l m
  exact ⟨k, add_le_add (strips_refine hw hl k.property) (strips_refine hv hm k.property)⟩

private theorem strips_iSup {f : ℕ → ℚ → ℝ≥0∞} (hf : Monotone f) (a : ℚ) (l : List ℚ) :
    strips (fun q => ⨆ n, f n q) a l = ⨆ n, strips (f n) a l := by
  induction l generalizing a with
  | nil => simp [strips]
  | cons b l ih =>
    simp only [strips, ENNReal.mul_iSup, ih]
    exact ENNReal.iSup_add_iSup_of_monotone
      (fun _ _ h => mul_le_mul_right (hf h b) _) (fun _ _ h => strips_mono (hf h) _ _)

/-- The finite sum uses a common sequence index, then two suprema commute. -/
theorem area_iSup {f : ℕ → ℚ → ℝ≥0∞} (hf : Monotone f) :
    area (fun q => ⨆ n, f n q) = ⨆ n, area (f n) := by
  unfold area
  simp_rw [strips_iSup hf]
  exact iSup_comm

private theorem strips_rectangle {c a : ℚ} {m : ℝ≥0∞}
    (hw : ∀ q, 0 ≤ q → w q = if q < c then m else 0)
    (ha : 0 ≤ a) {l : List ℚ} (hl : (a :: l).Pairwise (· ≤ ·)) :
    strips w a l ≤ ENNReal.ofReal ((c : ℝ) - a) * m := by
  induction l generalizing a with
  | nil => exact bot_le
  | cons b l ih =>
    obtain ⟨h, ht⟩ := List.pairwise_cons.mp hl
    have hab := h b (by simp)
    have hb := ha.trans hab
    rw [strips, hw b hb]
    refine (add_le_add le_rfl (ih hb ht)).trans ?_
    split
    next hbc =>
      rw [← add_mul, ← ENNReal.ofReal_add (sub_nonneg.mpr (by exact_mod_cast hab))
        (sub_nonneg.mpr (by exact_mod_cast hbc.le)), add_comm, sub_add_sub_cancel]
    next hbc =>
      have hcb : (c : ℝ) ≤ b := by exact_mod_cast le_of_not_gt hbc
      simp [ENNReal.ofReal_of_nonpos (sub_nonpos.mpr hcb)]

private theorem height_le (c : ℚ) : ENNReal.ofReal (c : ℝ) ≤
    ⨆ r : {q : ℚ // 0 ≤ q ∧ q < c}, ENNReal.ofReal (r.val : ℝ) := by
  by_contra! h
  obtain ⟨q, hq, hlo, hhi⟩ := ENNReal.lt_iff_exists_rat_btwn.mp h
  have hc : 0 < (c : ℝ) := ENNReal.ofReal_pos.mp (bot_le.trans_lt h)
  have hqc : q < c := by
    exact_mod_cast (ENNReal.ofReal_lt_ofReal_iff hc).mp hhi
  exact (not_le.mpr hlo) (le_iSup (fun r : {q : ℚ // 0 ≤ q ∧ q < c} =>
    ENNReal.ofReal (r.val : ℝ)) ⟨q, hq, hqc⟩)

/-- A rectangle of height c and width m. Strict tests force approximation
of the top edge from below. No finiteness assumption on m is used. -/
theorem area_rectangle {c : ℚ} {m : ℝ≥0∞}
    (hw : ∀ q, 0 ≤ q → w q = if q < c then m else 0) :
    area w = ENNReal.ofReal (c : ℝ) * m := by
  apply le_antisymm
  · exact iSup_le fun l => by simpa using strips_rectangle hw le_rfl l.property
  · refine (mul_le_mul_left (height_le c) m).trans ?_
    rw [ENNReal.iSup_mul]
    apply iSup_le
    rintro ⟨q, hq, hqc⟩
    refine le_iSup_of_le (⟨[q], by simp [hq]⟩ : Levels) ?_
    simp [strips, hw q hq, hqc]

/-! ### Raising the graph by a rational constant -/

/-- Translate a whole partition, including its starting level. -/
private theorem translate (w : ℚ → ℝ≥0∞) (c a : ℚ) (l : List ℚ) :
    strips (fun q => w (q - c)) a l =
      strips w (a - c) (l.map fun q => q - c) := by
  induction l generalizing a with
  | nil => rfl
  | cons b l ih =>
    simp only [strips, List.map_cons, ih, Rat.cast_sub, sub_sub_sub_cancel_right]

private theorem translate_le (w : ℚ → ℝ≥0∞) {c : ℚ} {l : List ℚ}
    (hl : (c :: l).Pairwise (· ≤ ·)) :
    strips (fun q => w (q - c)) c l ≤ area w := by
  have hs : ((c :: l).map fun q => q - c).Pairwise (· ≤ ·) :=
    List.pairwise_map.mpr (hl.imp fun h => sub_le_sub_right h c)
  simp only [List.map_cons, sub_self] at hs
  rw [translate, sub_self]
  exact le_iSup (fun k : Levels => strips w 0 k.val) ⟨_, hs⟩

private theorem prepend {x y : ℚ} {s : List ℚ} (hxy : x ≤ y) (hy : (y :: s).Pairwise (· ≤ ·)) :
    (x :: y :: s).Pairwise (· ≤ ·) := by
  refine List.pairwise_cons.mpr ⟨?_, hy⟩
  intro z hz
  rcases List.mem_cons.mp hz with rfl | hz
  · exact hxy
  · exact hxy.trans ((List.pairwise_cons.mp hy).1 _ hz)

/-- Strips up to c fit in the base rectangle. Split the first crossing strip at c. -/
private theorem shift_upper {m : ℝ≥0∞} (hw : ∀ q, w q ≤ m)
    {a c : ℚ} (ha : a ≤ c) {l : List ℚ} (hl : (a :: l).Pairwise (· ≤ ·)) :
    strips (fun q => w (q - c)) a l ≤ ENNReal.ofReal ((c : ℝ) - a) * m + area w := by
  induction l generalizing a with
  | nil => exact bot_le
  | cons b l ih =>
    obtain ⟨h, ht⟩ := List.pairwise_cons.mp hl
    have hab := h b (by simp)
    rw [strips]
    rcases le_total b c with hbc | hcb
    · refine (add_le_add (mul_le_mul_right (hw _) _) (ih hbc ht)).trans ?_
      rw [← add_assoc, ← add_mul, ← ENNReal.ofReal_add
        (sub_nonneg.mpr (by exact_mod_cast hab)) (sub_nonneg.mpr (by exact_mod_cast hbc)),
        add_comm ((b : ℝ) - a), sub_add_sub_cancel]
    · have hs := prepend hcb ht
      have e : (b : ℝ) - a = (c - a) + (b - c) := by
        rw [add_comm, sub_add_sub_cancel]
      rw [e, ENNReal.ofReal_add (sub_nonneg.mpr (by exact_mod_cast ha))
        (sub_nonneg.mpr (by exact_mod_cast hcb)), add_mul, add_assoc]
      exact add_le_add (mul_le_mul_right (hw _) _) (translate_le w hs)

/-- A width which equals m at every negative level gains a rectangle of
area c times m when shifted up by c. No finiteness is needed. -/
theorem area_shift {c : ℚ} (hc : 0 ≤ c) {m : ℝ≥0∞}
    (hw : ∀ q, w q ≤ m) (hneg : ∀ q, q < 0 → w q = m) :
    area (fun q => w (q - c)) = ENNReal.ofReal (c : ℝ) * m + area w := by
  apply le_antisymm
  · exact iSup_le fun l => by simpa using shift_upper hw hc l.property
  rcases hc.eq_or_lt with h | h
  · subst c; simp
  -- Approach the top edge of the base rectangle from below.
  let _ : Nonempty Levels := ⟨⟨[], by simp⟩⟩
  let _ : Nonempty {q : ℚ // 0 ≤ q ∧ q < c} := ⟨⟨0, le_rfl, h⟩⟩
  refine (add_le_add (mul_le_mul_left (height_le c) m) le_rfl).trans ?_
  rw [ENNReal.iSup_mul, ENNReal.iSup_add]
  apply iSup_le
  rintro ⟨r, hr, hrc⟩
  unfold area
  rw [ENNReal.add_iSup]
  apply iSup_le
  intro l
  let t := l.val.map (fun q => q + c)
  have ht : (c :: t).Pairwise (· ≤ ·) := by
    have hs : ((0 :: l.val).map (fun q => q + c)).Pairwise (· ≤ ·) :=
      List.pairwise_map.mpr (l.property.imp (fun h => add_le_add_left h _))
    simpa [t] using hs
  refine le_iSup_of_le (⟨r :: c :: t, prepend hr (prepend hrc.le ht)⟩ : Levels) ?_
  have he : strips (fun q => w (q - c)) c t = strips w 0 l.val := by
    rw [translate]
    simp [t, Function.comp_def]
  rw [strips, strips, he, hneg _ (sub_neg.mpr hrc)]
  simp only [Rat.cast_zero, sub_zero]
  exact add_le_add le_rfl (le_add_left le_rfl)

end
end LocaleLean.Integration.Horizontal
