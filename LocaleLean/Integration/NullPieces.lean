/-
Copyright (c) 2026 LocaleLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LocaleLean contributors
-/
import LocaleLean.Integration.BorelCantelli
import LocaleLean.Integration.CountablePrices
import LocaleLean.Integration.IntrinsicNull
import LocaleLean.Integration.BoundedPrice
import LocaleLean.SigmaSublocale.QuotientEquiv

/-! # Null pieces distinguish every sublocale of the random coin space

Inside any sublocale, its smallest dense sublocale is null for the
ambient fair-coin law. Consequently every sublocale is the join of the
null pieces below it. Countable joins alone cannot do this.
-/

open scoped ENNReal
open SigmaCompleteLattice SigmaSublocale
namespace CantorSpace.NullPieces
open LocaleLean.Integration NoAlarm
noncomputable section
variable (Z : SigmaSublocale RandomOpens)

/-- The smallest dense sublocale of Z, viewed in the original space. -/
def part : SigmaSublocale RandomOpens := comap Z densestSub

theorem part_le : part Z ≤ Z := comap_le _ _

theorem part_rel_bot (U : RandomOpens) : (part Z).rel ⊥ U ↔ Z.rel ⊥ U := by
  refine ⟨fun h => ?_, part_le Z _ _⟩
  exact SigmaSublocale.Quotient.mk_eq_mk.mp (densestSub_isDense.eq_bot h).symm

theorem part_ne (h : Z ≠ ⊥) : part Z ≠ ⊥ := by
  intro e
  have r (U : RandomOpens) : Z.rel ⊥ U := (part_rel_bot Z U).mp (by rw [e]; trivial)
  exact h (bot_unique fun U V _ => Z.trans (Z.symm (r U)) (r V))

/-- Even if Z has no points or probability valuations, its nonzero tests
still contain restrictions of prefix cylinders. -/
theorem quotient_clopen_basis :
    ∃ D : ℕ → Clopen Z.Quotient, ∀ A : Z.Quotient, A ≠ ⊥ →
      ∃ n, (D n).elt ≤ A ∧ (D n).elt ≠ ⊥ := by
  classical
  let π := SigmaSublocale.Quotient.mkHom Z
  obtain ⟨e, he⟩ := exists_surjective_nat (Σ n : ℕ, Fin n → Bool)
  refine ⟨fun i => ((prefixCylinder (e i).2).map randomMap).map π, ?_⟩
  intro A
  induction A using SigmaSublocale.Quotient.inductionOn
  rename_i U
  change π U ≠ ⊥ → ∃ n, _ ≤ π U ∧ _
  obtain ⟨C, rfl, hc⟩ := random_prefix_cover U
  rw [π.map_σSup]
  intro h
  obtain ⟨n, hn⟩ := not_forall.mp (mt densest_σSup_eq_bot.mpr h)
  have le := le_σSup (fun i => π (C i).elt) n
  rcases hc n with a | ⟨k, w, a⟩
  · rw [a, show (⊥ : Clopen RandomOpens).elt = ⊥ from rfl, π.map_bot] at hn
    exact (hn rfl).elim
  obtain ⟨i, hi⟩ := he ⟨k, w⟩
  refine ⟨i, ?_⟩
  dsimp only
  rw [hi]
  rw [a] at hn le
  exact ⟨le, hn⟩

/-- A null region inside Z meets every nonempty relative open of Z. -/
theorem part_null : randomValuation.outerSub (part Z) = 0 := by
  by_contra bad
  have fin := ne_top_of_le_ne_top (randomValuation.measure_ne_top ⊤)
    (randomValuation.outerSub_le_top (part Z))
  let π := SigmaSublocale.Quotient.mkHom Z
  obtain ⟨D, hd⟩ := quotient_clopen_basis Z
  obtain ⟨U, small, dense⟩ :=
    CountablePrices.small_alarm_of_basis π (fun i => (D i).elt) hd (ENNReal.toReal_pos bad fin)
  have d : IsDense (openSub (π U)) := by
    intro a ha
    change ⊥ ⊓ π U = a ⊓ π U at ha
    rw [bot_inf_eq] at ha
    exact Classical.byContradiction fun ne => dense a ne ha.symm
  have sub : part Z ≤ openSub U := by
    intro a b e
    apply le_densestSub d
    change π a ⊓ π U = π b ⊓ π U
    rw [← π.map_inf, ← π.map_inf]
    exact congrArg π e
  exact small.not_ge (ENNReal.toReal_mono (randomValuation.measure_ne_top _)
    (randomValuation.outerSub_le_of_le sub))

theorem part_no_probability :
    ¬ ∃ ν : SigmaValuation (part Z).Quotient, ν.IsProbabilityValuation :=
  (Random.null_iff_no_probability _ random_fitted _ randomValuation_faithful).mp (part_null Z)

/-- Every failed inclusion admits a nonempty null witness. -/
theorem separates {A B : SigmaSublocale RandomOpens} (h : ¬ A ≤ B) :
    ∃ N, randomValuation.outerSub N = 0 ∧ N ≤ A ∧ ¬ N ≤ B := by
  rw [isFitted_le_iff random_fitted] at h
  push Not at h
  obtain ⟨U, hb, ha⟩ := h
  let T := A ⊓ closedSub U
  have ne : T ≠ ⊥ := fun e => ha ((openSub_isCompl_closedSub U).le_left_iff.mpr
    (disjoint_iff.mpr e))
  refine ⟨part T, part_null T, (part_le T).trans inf_le_left, fun le => part_ne T ne ?_⟩
  exact bot_unique ((le_inf (le.trans hb) ((part_le T).trans inf_le_right)).trans
    (openSub_inf_closedSub_eq_bot U).le)

/-- The collection of null sublocales below Z completely determines Z. -/
theorem join_null :
    SigmaSublocale.sSup {N | randomValuation.outerSub N = 0 ∧ N ≤ Z} = Z := by
  refine le_antisymm (SigmaSublocale.sSup_le fun _ h => h.2) ?_
  by_contra bad
  obtain ⟨N, null, le, h⟩ := separates bad
  exact h (SigmaSublocale.le_sSup ⟨null, le⟩)

theorem all_null_join_top :
    SigmaSublocale.sSup {N | randomValuation.outerSub N = 0} = ⊤ := by
  simpa using join_null ⊤

end
end CantorSpace.NullPieces

namespace SigmaValuation
open LocaleLean.Integration
variable {X : Type*} [SigmaFrame X] {μ : SigmaValuation X}

/-- Countable subadditivity of outer mass on arbitrary σ-sublocales.
Summable errors in the open neighborhoods suffice even at infinite total mass. -/
theorem outerSub_countable_subadditive (μ : SigmaValuation X) (Z : ℕ → SigmaSublocale X) :
    μ.outerSub (SigmaSublocale.iSup Z) ≤ ∑' i, μ.outerSub (Z i) := by
  apply ENNReal.le_of_forall_pos_le_add
  intro ε pos fin
  obtain ⟨δ, hd, small⟩ := ENNReal.exists_pos_sum_of_countable' (ENNReal.coe_pos.mpr pos).ne' ℕ
  have pick (i : ℕ) : ∃ U, Z i ≤ openSub U ∧ μ U ≤ μ.outerSub (Z i) + δ i := by
    have lt := ENNReal.lt_add_right (ne_top_of_tsum_ne_top fin.ne i) (hd i).ne'
    obtain ⟨U, h⟩ := iInf_lt_iff.mp lt
    obtain ⟨le, hu⟩ := iInf_lt_iff.mp h
    exact ⟨U, le, hu.le⟩
  choose U le cost using pick
  have cov := SigmaSublocale.iSup_le Z (openSub (σSup U)) fun i =>
    (le i).trans (openSub_mono (le_σSup U i))
  refine (μ.outerSub_le_of_le cov).trans ((TailLaw.countable_subadditive _ μ).trans
    ((tsum_le_tsum cost).trans ?_))
  rw [tsum_add]
  exact add_le_add le_rfl small.le

/-- Countable joins of null sublocales remain null. This contrasts with
the join of all null pieces on the random coin space. -/
theorem outerSub_iSup_null {Z : ℕ → SigmaSublocale X} (h : ∀ i, μ.outerSub (Z i) = 0) :
    μ.outerSub (SigmaSublocale.iSup Z) = 0 :=
  le_zero_iff.mp ((μ.outerSub_countable_subadditive Z).trans (by simp [h]))

end SigmaValuation
