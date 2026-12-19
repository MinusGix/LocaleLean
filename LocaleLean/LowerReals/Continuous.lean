/-
Copyright (c) 2026 LocaleLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LocaleLean contributors
-/
import LocaleLean.LowerReals.Indicator
import LocaleLean.Integration.Nonnegative

/-! # Forgetting the upper cut of a nonnegative real function

The remaining tests reflect analytic order. The proof reconstructs comparison
on the missing rays by interpolation and the disjointness and cover laws.
-/

open SigmaCompleteLattice Reals
namespace LocaleLean
namespace Integration.NonnegFunction
universe u
variable {X : Type u} [SigmaFrame X]

private theorem upper_rounded (q : ℚ) : upperRay q = higher upperRay q := by
  apply le_antisymm
  · unfold upperRay at *
    apply σSup_le
    intro n
    rw [gen_eq_σiSup_interp]
    apply σiSup_le
    rintro ⟨a, b⟩
    split
    next h =>
      change gen a b ≤ higher upperRay q
      rw [gen_eq_upperRay_inf_lowerRay]
      exact inf_le_left.trans (le_higher upperRay h.1)
    · exact bot_le
  · apply higher_le
    intro r hr
    rw [upperRay]
    apply σSup_le
    intro n
    refine (gen_le_gen hr.le le_rfl).trans ?_
    rw [gen_eq_upperRay_inf_lowerRay]
    exact inf_le_left

/-- Forget the upper cut. No spatiality of X is required. -/
noncomputable def toLower (f : NonnegFunction X) : LowerFunction X where
  above q := f.toC (upperRay q)
  negative q hq := by
    apply top_le_iff.mp
    refine le_trans ?_ (f.nonneg.1 q)
    have h : (q : ℝ) < 0 := by exact_mod_cast hq
    rw [C.zero_def, C.ofReal_upperRay, propEmbed_apply, ite_eq_left h]
  rounded q := (congrArg f.toC (upper_rounded q)).trans (map_higher f.toC _ q)

@[simp] theorem toLower_above (f : NonnegFunction X) (q : ℚ) :
    f.toLower.above q = f.toC (upperRay q) := rfl

private theorem reverse_lower {F G : C X} (h : C.AnLE F G) (q : ℚ) :
    G (lowerRay q) ≤ F (lowerRay q) := by
  rw [lowerRay, G.map_σSup]
  apply σSup_le
  intro n
  rw [gen_eq_σiSup_interp, G.map_σiSup]
  apply σiSup_le
  rintro ⟨a, b⟩
  split
  next ht =>
    change G (gen a b) ≤ F (lowerRay q)
    have hc : F (upperRay b) ⊔ F (lowerRay q) = ⊤ := by
      rw [← F.map_sup, upperRay_sup_lowerRay_of_lt ht.2.2, F.map_top]
    have hd : G (gen a b) ⊓ F (upperRay b) ≤ ⊥ := by
      refine (inf_le_inf ((G.monotone) (show gen a b ≤ lowerRay b by
        rw [gen_eq_upperRay_inf_lowerRay]; exact inf_le_right)) (h b)).trans ?_
      rw [inf_comm, ← G.map_inf, upperRay_inf_lowerRay_of_le le_rfl, G.map_bot]
    calc G (gen a b) = G (gen a b) ⊓ (F (upperRay b) ⊔ F (lowerRay q)) := by rw [hc, inf_top_eq]
         _ ≤ F (lowerRay q) := by
           rw [inf_sup_left]
           exact sup_le (hd.trans bot_le) inf_le_right
  · rw [G.map_bot]; exact bot_le

@[simp] theorem toLower_le_iff {f g : NonnegFunction X} : f.toLower ≤ g.toLower ↔ f ≤ g :=
  ⟨fun h => ⟨h, reverse_lower h⟩, fun h => h.1⟩

/-- The threshold description embeds the old domain with its analytic order. -/
noncomputable def lowerEmbedding : NonnegFunction X ↪o LowerFunction X where
  toFun := toLower
  inj' := fun _ _ h => le_antisymm (toLower_le_iff.mp h.le) (toLower_le_iff.mp h.ge)
  map_rel_iff' := toLower_le_iff

open LowerFunction

/-- An old clopen indicator and a new open indicator have exactly the same tests. -/
@[simp] theorem toLower_char (S : Clopen X) :
    (char S).toLower = indicator S.elt := by
  ext q
  by_cases h : q < 0
  · rw [LowerFunction.negative _ q h, LowerFunction.negative _ q h]
  rw [toLower_above, toC_char, indicator_above, ite_eq_right h, upperRay, S.χ.map_σSup]
  simp only [Clopen.χ_gen, Clopen.charFun_apply, Clopen.partialChar, h, false_and,
    ite_false, sup_bot_eq]
  by_cases hq : q < 1
  · rw [ite_eq_left hq]
    apply le_antisymm
    · apply σSup_le
      intro n
      split <;> simp
    · refine le_trans ?_ (le_σSup _ 2)
      have ht : 1 < q + 2 := by linarith
      simp [hq, ht]
  · simp [hq]

end Integration.NonnegFunction
end LocaleLean
