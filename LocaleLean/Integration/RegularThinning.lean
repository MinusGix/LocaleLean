/-
Copyright (c) 2026 LocaleLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LocaleLean contributors
-/
import LocaleLean.Integration.RegularMeets
import LocaleLean.Integration.SingularThinning
import LocaleLean.Integration.L1Random

/-! # Thinning inside a regular support

A nonempty countable meet of regular regions survives passing to a
subsequence of cheap clopens. Passing to a quotient is legitimate
when all factors lie below it, since then they stay regular.
-/

open Order SigmaCompleteLattice SigmaValuation SigmaSublocale LocaleLean.Integration
open scoped ENNReal
noncomputable section
namespace SigmaValuation.RegularAvoidance
variable {X : Type*} [SigmaFrame X] {μ : SigmaValuation X} [μ.IsFiniteValuation]
  (f : Random.IsFaithful μ) (g : ClopenGenerated X)
  (a : ∀ Y : SigmaSublocale X, ¬ IsAtom Y) (b : SigmaFrame.HasCountableBasis X)
local notation "L" => SigmaSublocale X
local notation "D" => (fun u : X => clearCongr (SigmaIdeal.principal u))


include f g b in
theorem avoid_sequence {Y : L} (r : RegularMeet ℕ Y) (m : Y ≠ ⊥)
    (C : ℕ → Clopen X) (cheap : ∀ n, ∀ ε : ℝ, 0 < ε →
      ∃ j ≥ n, (μ (C j).elt).toReal < ε) :
    ∃ v, (∀ i, ∃ j ≥ i, (C j).elt ≤ v) ∧ ¬ Y ≤ openSub v := by
  obtain ⟨R,k,rfl⟩ := r
  let P (i : ℕ) (w : X) := ∃ j ≥ i, (C j).elt ≤ w
  have up (i) : IsUpperSet {v | P i v} := by
    rintro x y l ⟨j,h,t⟩
    exact ⟨j,h,t.trans l⟩
  have dense (i v) (q : D v ≤ ⨅ i, R i) (s : ℝ) (p : (μ v).toReal < s) :
      ∃ w, v ≤ w ∧ D w ≤ (⨅ i, R i) ∧ (μ w).toReal < s ∧ P i w := by
    obtain ⟨j,l,c⟩ := cheap i _ (sub_pos.mpr p)
    refine ⟨v ⊔ (C j).elt,le_sup_left,clear_extend q ⟨_,(C j).isCompl'⟩,?_,
      j,l,le_sup_right⟩
    have t := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr
      ⟨μ.measure_ne_top _,μ.measure_ne_top _⟩) (μ.map_sup v (C j).elt)
    rw [ENNReal.toReal_add (μ.measure_ne_top _) (μ.measure_ne_top _)] at t
    exact t.trans_lt (lt_sub_iff_add_lt'.mp c)
  by_contra e
  apply m
  apply bot_unique
  apply le_of_clear_principal_le b
  intro u d
  rw [clear_bot_iff]
  by_contra n
  obtain ⟨v,l,h,t⟩ := meet_demands f g b R k P dense up u n d
  refine e ⟨v,h,fun z => l ?_⟩
  exact top_unique ((clear_open_iff _ _).mp (t.trans z) _ inf_le_right)

theorem regular_in {A W : L} (r : ￢￢A = A) (l : A ≤ W) :
    ￢￢(pullback (Quotient.mkHom W) A) = pullback (Quotient.mkHom W) A := by
  let F := pullback (Quotient.mkHom W)
  have m := coframe_pullback (Quotient.mkHom W)
  have h := comap_pullback W A
  rw [inf_eq_left.mpr l] at h
  refine le_antisymm hnot_hnot_le ((comap_le_comap_iff _ _ _).mp (h.le.trans ?_))
  refine r.ge.trans ?_
  rw [(basis_regions X).double]
  apply _root_.sSup_le
  rintro U ⟨⟨V,c⟩,u⟩
  have d : F U ≤ ￢￢(F A) := (double_le_iff ⟨_,m.isCompl c⟩).mpr (m.mono u)
  exact le_trans (le_inf le_rfl (u.trans l))
    ((comap_pullback W U).ge.trans (comap_mono W d))

theorem regular_meet_in {ι : Type*} [Countable ι] [Nonempty ι] {W : L}
    (R : ι → L) (k : ∀ i, ￢￢(R i) = R i) (l : ∀ i, R i ≤ W) :
    RegularMeet ℕ (pullback (Quotient.mkHom W) (⨅ i, R i)) :=
  RegularMeet.sequence (ι := ι)
    ⟨fun i => pullback (Quotient.mkHom W) (R i),fun i => regular_in (k i) (l i),
      (coframe_pullback _).map_iInf _⟩

end SigmaValuation.RegularAvoidance
end
