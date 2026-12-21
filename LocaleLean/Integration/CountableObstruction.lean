/-
Copyright (c) 2026 LocaleLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LocaleLean contributors
-/
import LocaleLean.Integration.SurvivalCriterion
import LocaleLean.Integration.MeasuredSelection
import LocaleLean.Integration.ClearHitTests

/-! # A countability obstruction to realizing a survival pattern

Suppose every σ-ideal is principal, for example because some faithful
law exists. On a nonzero region countably many columns of region tests
cannot distinguish uncountably many labels by failure. Each label
must be forced to fail somewhere, with failures for distinct labels
in a given column incompatible on the region.
-/

open Order SigmaSublocale SigmaCompleteLattice
noncomputable section
namespace SigmaValuation.ExactChange
variable {X Y : Type*} [SigmaFrame X] [SigmaFrame Y] {ι : Type*}
local notation "L" => SigmaSublocale X

namespace Failures
variable (pr : SigmaFrame.HasPrincipalIdeals X) {w : X} {A : SigmaSublocale X}

include pr in
/-- The relative chain condition at an arbitrary lower bound. -/
theorem antichain (v : ι → X) (ne : ∀ i, ¬ v i ≤ w)
    (dis : ∀ i j, i ≠ j → v i ⊓ v j ≤ w) : Countable ι := by
  obtain ⟨T,s,c,u⟩ := pr.countable_upperBounds (Set.range v)
  have m (i) : v i ∈ T := by
    by_contra h
    obtain ⟨a,b⟩ := pr.implication (v i) w
    have k : a ∈ upperBounds T := by
      intro x l
      obtain ⟨j,rfl⟩ := s l
      exact (b _).mpr (dis j i fun e => h (e ▸ l))
    have e := (b _).mp (u k (Set.mem_range_self i))
    exact ne i (by rwa [inf_idem] at e)
  have inj : Function.Injective v := by
    intro i j e
    by_contra h
    have l := dis i j h
    exact ne j (by rwa [e,inf_idem] at l)
  exact Set.countable_univ_iff.mp ((c.preimage inj).mono fun i _ => m i)

theorem patch (z : ∀ a, A.rel ⊥ a ↔ a ≤ w) (ne : A ≠ ⊥)
    (U : ℕ → L) (kill : A ⊓ (⨅ n, U n) = ⊥) :
    ∃ n, ∃ v, ¬ v ≤ w ∧ Disjoint (A ⊓ openSub v) (U n) := by
  let D := clearCongr (SigmaIdeal.principal w)
  have d : D ≤ A := (clear_principal_le_iff w A).mpr fun a e =>
    le_sup_right.trans ((z _).mp (A.trans ((z _).mpr le_rfl) e))
  by_contra! h
  have k : D ≤ ⨅ n, U n := by
    apply _root_.le_iInf
    intro n
    apply (clearCongr_le_iff_isSaturated _ _).mpr
    have m (x y : X) (e : (U n).rel x y) (t : x ≤ w) : y ≤ w := by
      by_contra l
      apply h n y l
      intro H a b
      have r : H.rel ⊥ y := H.trans
        (a.trans inf_le_left _ _ ((z x).mpr t)) (b _ _ e)
      exact (openSub_isCompl_closedSub y).disjoint (a.trans inf_le_right)
        ((le_closedSub_iff_rel_bot _ _).mpr (H.symm r))
    exact fun x y e => ⟨m x y e,m y x ((U n).symm e)⟩
  have e : D = ⊥ := bot_unique ((le_inf d k).trans kill.le)
  have a (x) : A.rel ⊥ x :=
    (z x).mpr ((clearCongr_rel_bot (SigmaIdeal.principal w) x).mp
      (show D.rel ⊥ x by rw [e]; trivial))
  exact ne (bot_unique fun x y _ => A.trans (A.symm (a x)) (a y))

include pr in
theorem countable (ne : A ≠ ⊥) (U : ι → ℕ → L)
    (kill : ∀ i, A ⊓ (⨅ n, U i n) = ⊥)
    (sep : ∀ i j, i ≠ j → ∀ n, A ≤ U i n ⊔ U j n) : Countable ι := by
  obtain ⟨w,z⟩ := greatest_zero pr A
  choose n v h l using fun i => patch z ne (U i) (kill i)
  let fiber (k : ℕ) := {i | n i = k}
  have c (k) : (fiber k).Countable := by
    apply Set.countable_coe_iff.mp
    apply antichain pr (fun i : fiber k => v i.val) (fun i => h i.val)
    rintro ⟨i,hi⟩ ⟨j,hj⟩ d
    have a := l i
    have b := l j
    change n i = k at hi
    change n j = k at hj
    rw [hi] at a
    rw [hj] at b
    have e : A ≤ closedSub (v i ⊓ v j) := by
      rw [(openSub_isCompl_closedSub _).le_right_iff,openSub_inf]
      intro H t u
      exact ((a.mono_left (le_inf t (u.trans inf_le_left))).sup_right
        (b.mono_left (le_inf t (u.trans inf_le_right)))) le_rfl
        (t.trans (sep i j (fun e => d (Subtype.ext e)) k))
    exact (z _).mp (A.symm ((le_closedSub_iff_rel_bot _ _).mp e))
  exact Set.countable_univ_iff.mp ((Set.countable_iUnion c).mono fun i _ =>
    Set.mem_iUnion.mpr ⟨n i,rfl⟩)

end Failures

end SigmaValuation.ExactChange
end
