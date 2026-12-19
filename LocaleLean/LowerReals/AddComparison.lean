/-
Copyright (c) 2026 LocaleLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LocaleLean contributors
-/
import LocaleLean.LowerReals.Add
import LocaleLean.LowerReals.Continuous
import LocaleLean.LowerReals.Spatial

/-! # Comparing addition with two-sided functions and spatial evaluation -/

namespace LocaleLean
open SigmaCompleteLattice

namespace Integration.NonnegFunction
open Reals LowerFunction
variable {X : Type*} [SigmaFrame X]

@[simp] theorem toLower_zero : (0 : NonnegFunction X).toLower = 0 := by
  ext q
  rw [toLower_above, toC_zero, C.zero_def, C.ofReal_upperRay, propEmbed_apply, zero_above]
  simp

/-- Forgetting the upper cuts commutes with the original pointfree addition. -/
@[simp] theorem toLower_add (f g : NonnegFunction X) :
    (f.add g).toLower = f.toLower + g.toLower := by
  ext q
  rw [toLower_above, toC_add, C.add_def]
  apply le_antisymm
  · rw [upperRay, SigmaFrameHom.map_σSup]
    apply σSup_le
    intro n
    rw [C.add_apply_gen]
    apply σiSup_cond_le
    intro rs h
    have bound (F : NonnegFunction X) (a b : ℚ) : F.toC (gen a b) ≤ F.toLower.above a := by
      rw [toLower_above, gen_eq_upperRay_inf_lowerRay, F.toC.map_inf]
      exact inf_le_left
    exact (inf_le_inf (bound f _ _) (bound g _ _)).trans (le_add_above _ _ h.1.le)
  · apply add_above_le
    intro a b hab
    rw [hab]
    exact C.add_upperRay_ge_inf f.toC g.toC a b

end Integration.NonnegFunction

namespace LowerFunction
open TopologicalSpace
open scoped ENNReal
variable {α : Type*} [TopologicalSpace α]

private theorem witnessed {f : LowerFunction (Opens α)} {x : α} {q : ℚ} (h : x ∈ f.above q) :
    ENNReal.ofReal (q : ℝ) ≤ f.evaluate x :=
  le_iSup_of_le q (le_iSup_of_le h le_rfl)

theorem evaluate_mono {f g : LowerFunction (Opens α)} (h : f ≤ g) (x : α) :
    f.evaluate x ≤ g.evaluate x :=
  iSup_le fun q => iSup_le fun hx => witnessed (h q hx)

/-- On ordinary spaces this is extended nonnegative real addition, including infinity. -/
@[simp] theorem evaluate_add (f g : LowerFunction (Opens α)) (x : α) :
    (f + g).evaluate x = f.evaluate x + g.evaluate x := by
  apply le_antisymm
  · apply iSup_le
    intro q
    apply iSup_le
    intro hx
    change Reals.C.opensPoint x ((f + g).above q) at hx
    rw [add_above, SigmaFrameHom.map_σiSup, Point.σiSup_prop_iff] at hx
    obtain ⟨a, ha⟩ := hx
    change x ∈ f.above a ∧ x ∈ g.above (q - a) at ha
    refine le_trans ?_ (add_le_add (witnessed ha.1) (witnessed ha.2))
    rw [Rat.cast_sub]
    exact (show ENNReal.ofReal (q : ℝ) = ENNReal.ofReal (a + ((q : ℝ) - a)) by
      rw [add_sub_cancel]).le.trans ENNReal.ofReal_add_le
  · have he (k : LowerFunction (Opens α)) :
        k.evaluate x = ⨆ q : {r : ℚ // x ∈ k.above r}, ENNReal.ofReal (q.val : ℝ) :=
      by rw [iSup_subtype]; rfl
    have ne (k : LowerFunction (Opens α)) : Nonempty {r : ℚ // x ∈ k.above r} :=
      ⟨⟨-1, by rw [k.negative _ (by decide)]; trivial⟩⟩
    let _ := ne f
    let _ := ne g
    rw [he f, he g, ENNReal.iSup_add]
    apply iSup_le
    rintro ⟨a, ha⟩
    rw [ENNReal.add_iSup]
    apply iSup_le
    rintro ⟨b, hb⟩
    change ENNReal.ofReal (a : ℝ) + ENNReal.ofReal (b : ℝ) ≤ _
    rcases le_total a 0 with h | h
    · rw [ENNReal.ofReal_of_nonpos (by exact_mod_cast h), zero_add]
      exact (witnessed hb).trans (evaluate_mono (by rw [add_comm]; exact le_add_self _ _) x)
    rcases le_total b 0 with h' | h'
    · rw [ENNReal.ofReal_of_nonpos (show (b : ℝ) ≤ 0 by exact_mod_cast h'), add_zero]
      exact (witnessed ha).trans (evaluate_mono (le_add_self _ _) x)
    rw [← ENNReal.ofReal_add (by exact_mod_cast h) (by exact_mod_cast h'), ← Rat.cast_add]
    exact witnessed (le_add_above f g le_rfl (show x ∈ f.above a ⊓ g.above b from ⟨ha, hb⟩))

end LowerFunction
end LocaleLean
