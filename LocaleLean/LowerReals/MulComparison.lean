/-
Copyright (c) 2026 LocaleLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LocaleLean contributors
-/
import LocaleLean.LowerReals.Mul
import LocaleLean.LowerReals.Continuous
import LocaleLean.LowerReals.Spatial

/-! # Compatibility with two-sided and spatial multiplication -/

namespace LocaleLean
open SigmaCompleteLattice

namespace Integration.NonnegFunction
open Reals LowerFunction
variable {X : Type*} [SigmaFrame X]

private theorem gen_vanishes (f : NonnegFunction X) {a b : ℚ} (h : b ≤ 0) :
    f.toC (gen a b) = ⊥ := by
  apply bot_unique
  rw [gen_eq_upperRay_inf_lowerRay, f.toC.map_inf]
  refine (inf_le_right.trans (f.nonneg.2 b)).trans ?_
  rw [C.zero_def, C.ofReal_lowerRay, propEmbed_apply, ite_eq_right
    (not_lt.mpr (by exact_mod_cast h : (b : ℝ) ≤ 0))]

/-- It suffices to check nonempty rectangles whose upper endpoints are positive. -/
private theorem mul_gen_le (f g : NonnegFunction X) {p q : ℚ} {U : X}
    (h : ∀ a b c d : ℚ, a < b → c < d → 0 < b → 0 < d →
      MulCond (p, q) ((a, b), (c, d)) → f.toC (gen a b) ⊓ g.toC (gen c d) ≤ U) :
    (f.toC * g.toC) (gen p q) ≤ U := by
  classical
  rw [C.mul_def, C.mul_apply_gen]
  apply σiSup_cond_le
  rintro ⟨⟨a,b⟩,c,d⟩ hcond
  change f.toC (gen a b) ⊓ g.toC (gen c d) ≤ U
  rcases lt_or_ge a b with hab | hab
  swap
  · rw [gen_eq_bot_of_ge hab, f.toC.map_bot, bot_inf_eq]; exact bot_le
  rcases lt_or_ge c d with hcd | hcd
  swap
  · rw [gen_eq_bot_of_ge hcd, g.toC.map_bot, inf_bot_eq]; exact bot_le
  rcases lt_or_ge 0 b with hb | hb
  swap
  · rw [gen_vanishes f hb, bot_inf_eq]; exact bot_le
  rcases lt_or_ge 0 d with hd | hd
  swap
  · rw [gen_vanishes g hd, inf_bot_eq]; exact bot_le
  exact h a b c d hab hcd hb hd hcond

private theorem mul_lower (f g : NonnegFunction X) {q : ℚ} (hq : q ≤ 0) :
    (f.toC * g.toC) (lowerRay q) = ⊥ := by
  apply bot_unique
  rw [lowerRay, SigmaFrameHom.map_σSup]
  apply σSup_le
  intro n
  apply mul_gen_le
  intro a b c d hab hcd hb hd h
  have he : (b : ℝ) * d < (q : ℝ) :=
    (h b d (by exact_mod_cast hab.le) le_rfl (by exact_mod_cast hcd.le) le_rfl).2
  exact ((not_lt.mpr hq) ((mul_pos hb hd).trans (by exact_mod_cast he))).elim

/-- The two-sided product of nonnegative functions stays nonnegative. -/
noncomputable def mul (f g : NonnegFunction X) : NonnegFunction X where
  toC := f.toC * g.toC
  nonneg := by
    constructor
    · intro q
      rw [C.zero_def, C.ofReal_upperRay, propEmbed_apply]
      split
      next h =>
        have he := congrArg (f.toC * g.toC) (upperRay_sup_lowerRay_of_lt
          (show q < 0 by exact_mod_cast h))
        rw [SigmaFrameHom.map_sup, mul_lower f g le_rfl, sup_bot_eq, SigmaFrameHom.map_top] at he
        exact he.ge
      · exact bot_le
    · intro q
      rw [C.zero_def, C.ofReal_lowerRay, propEmbed_apply]
      split
      · exact le_top
      next h => exact (mul_lower f g (by exact_mod_cast le_of_not_gt h)).le

@[simp] theorem toC_mul (f g : NonnegFunction X) : (f.mul g).toC = f.toC * g.toC := rfl

private theorem rectangle_le (f g : NonnegFunction X) {a b c d q : ℚ}
    (ha : 0 < a) (hc : 0 < c) (h : q < a * c) :
    f.toC (gen a b) ⊓ g.toC (gen c d) ≤ (f.toC * g.toC) (upperRay q) := by
  classical
  obtain ⟨n, hn⟩ := exists_nat_gt ((b : ℝ) * d - q)
  rw [upperRay, SigmaFrameHom.map_σSup]
  refine le_trans ?_ (le_σSup _ n)
  rw [C.mul_def, C.mul_apply_gen]
  have hm : MulCond (q, q + n) ((a, b), (c, d)) := by
    intro x y hx hxb hy hyd
    change (a : ℝ) ≤ x at hx
    change (c : ℝ) ≤ y at hy
    change (q : ℝ) < x * y ∧ x * y < ((q + n : ℚ) : ℝ)
    have hx0 := (show 0 < (a : ℝ) by exact_mod_cast ha).le.trans hx
    have hy0 := (show 0 < (c : ℝ) by exact_mod_cast hc).le.trans hy
    constructor
    · exact lt_of_lt_of_le (by exact_mod_cast h : (q : ℝ) < (a : ℝ) * c)
        (mul_le_mul hx hy (by exact_mod_cast hc.le) hx0)
    · refine lt_of_le_of_lt (mul_le_mul hxb hyd hy0 (hx0.trans hxb)) ?_
      change (b : ℝ) * d < _
      push_cast
      linarith
  exact le_σiSup_of_cond (fun rs : RealGen × RealGen =>
    f.toC (gen rs.1.1 rs.1.2) ⊓ g.toC (gen rs.2.1 rs.2.2)) ((a, b), (c, d)) hm

/-- Forgetting the upper cut commutes with multiplication on any σ-frame. -/
@[simp] theorem toLower_mul (f g : NonnegFunction X) :
    (f.mul g).toLower = f.toLower * g.toLower := by
  ext q
  rcases lt_or_ge q 0 with hq | hq
  · rw [negative _ _ hq, negative _ _ hq]
  rw [toLower_above, toC_mul]
  apply le_antisymm
  · rw [upperRay, SigmaFrameHom.map_σSup]
    apply σSup_le
    intro n
    apply mul_gen_le
    intro a b c d hab hcd hb hd h
    have corner {x y : ℚ} (hax : a ≤ x) (hxb : x ≤ b) (hcy : c ≤ y) (hyd : y ≤ d) :
        q < x * y := by
      have ht : (q : ℝ) < (x : ℝ) * y := (h x y (by exact_mod_cast hax)
        (by exact_mod_cast hxb) (by exact_mod_cast hcy) (by exact_mod_cast hyd)).1
      exact_mod_cast ht
    have ha : 0 < a := pos_of_mul_pos_left (hq.trans_lt (corner le_rfl hab.le hcd.le le_rfl)) hd.le
    have hc : 0 < c := pos_of_mul_pos_right (hq.trans_lt (corner hab.le le_rfl le_rfl hcd.le)) hb.le
    rw [gen_eq_upperRay_inf_lowerRay, gen_eq_upperRay_inf_lowerRay, f.toC.map_inf, g.toC.map_inf]
    exact (inf_le_inf inf_le_left inf_le_left).trans
      (le_mul_above f.toLower g.toLower ha hc (corner le_rfl hab.le le_rfl hcd.le).le)
  · apply mul_above_le hq
    intro a b ha hb hab
    rw [f.toLower.rounded a, higher, σiSup_inf_eq]
    apply σiSup_le
    intro r
    split
    next hr =>
      rw [toLower_above, toLower_above, upperRay, upperRay, f.toC.map_σSup,
        g.toC.map_σSup, SigmaFrame.σSup_inf_eq]
      apply σSup_le
      intro i
      rw [SigmaFrame.inf_σSup_eq]
      apply σSup_le
      intro j
      exact rectangle_le f g (ha.trans hr) hb (hab.trans_lt (mul_lt_mul_of_pos_right hr hb))
    · simp

end Integration.NonnegFunction

namespace LowerFunction
open TopologicalSpace
open scoped ENNReal
variable {α : Type*} [TopologicalSpace α]

/-- At a point the product agrees with ordinary extended nonnegative multiplication. -/
@[simp] theorem evaluate_mul (f g : LowerFunction (Opens α)) (x : α) :
    (f * g).evaluate x = f.evaluate x * g.evaluate x := by
  apply le_antisymm
  · apply iSup_le
    intro q
    apply iSup_le
    intro hx
    rcases lt_or_ge q 0 with hq | hq
    · rw [ENNReal.ofReal_of_nonpos (by exact_mod_cast hq.le)]
      exact bot_le
    change Reals.C.opensPoint x ((f * g).above q) at hx
    rw [mul_above _ _ hq, SigmaFrameHom.map_σiSup_if, Point.σiSup_prop_iff] at hx
    obtain ⟨⟨a,b⟩, hm⟩ := hx
    split at hm
    next h =>
      obtain ⟨ha, hb, hab⟩ := h
      change x ∈ f.above a ∧ x ∈ g.above b at hm
      refine le_trans (ENNReal.ofReal_le_ofReal (by exact_mod_cast hab :
        (q : ℝ) ≤ (a : ℝ) * b)) ?_
      rw [ENNReal.ofReal_mul (by exact_mod_cast ha.le)]
      exact mul_le_mul' ((f.mem_above_iff x ha.le).mp hm.1).le
        ((g.mem_above_iff x hb.le).mp hm.2).le
    · exact False.elim hm
  · unfold evaluate
    rw [ENNReal.iSup_mul]
    apply iSup_le
    intro a
    rw [ENNReal.iSup_mul]
    apply iSup_le
    intro ha
    rw [ENNReal.mul_iSup]
    apply iSup_le
    intro b
    rw [ENNReal.mul_iSup]
    apply iSup_le
    intro hb
    rcases lt_or_ge 0 a with ha0 | ha0
    swap
    · simp [ENNReal.ofReal_of_nonpos (show (a : ℝ) ≤ 0 by exact_mod_cast ha0)]
    rcases lt_or_ge 0 b with hb0 | hb0
    swap
    · simp [ENNReal.ofReal_of_nonpos (show (b : ℝ) ≤ 0 by exact_mod_cast hb0)]
    have h : x ∈ (f * g).above (a * b) :=
      le_mul_above f g ha0 hb0 le_rfl (show x ∈ f.above a ⊓ g.above b from ⟨ha, hb⟩)
    refine le_iSup_of_le (a * b) (le_iSup_of_le h ?_)
    rw [Rat.cast_mul, ENNReal.ofReal_mul (by exact_mod_cast ha0.le)]

end LowerFunction
end LocaleLean
