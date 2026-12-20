/-
Copyright (c) 2026 LocaleLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LocaleLean contributors
-/
import LocaleLean.Integration.AtomicProbability
import LocaleLean.Integration.LowerRays

/-! # The lower sets of the rationals

The evaluation points are complemented atoms and cover the whole.
There is also a distinct σ-point at the cut immediately above zero,
invisible to every finite σ-valuation on the region lattice.
-/

open scoped ENNReal
open SigmaValuation SigmaCompleteLattice
namespace RationalRays
noncomputable section
open SigmaSublocale (openSub kernel)

abbrev Opens := LowerSet ℚ
abbrev Region := SigmaSublocale Opens

def atRat (q : ℚ) : Point Opens where
  toFun a := q ∈ a
  map_bot' := rfl
  map_top' := rfl
  map_inf' _ _ := rfl
  map_σSup' f := by
    change (q ∈ ((⨆ n, f n) : Opens)) = _
    apply propext
    rw [Point.σSup_prop_iff]
    exact (SetLike.mem_coe.symm.trans (by rw [LowerSet.coe_iSup]; exact Set.mem_iUnion))

theorem basis : SigmaFrame.HasCountableBasis Opens := by
  obtain ⟨f,h⟩ := exists_surjective_nat ℚ
  refine ⟨fun i => LowerSet.Iic (f i),?_⟩
  intro a b l q m
  obtain ⟨i,rfl⟩ := h q
  exact LowerSet.Iic_le.mp (l i (LowerSet.Iic_le.mpr m))

def atom (q : ℚ) : Region := kernel (atRat q)

theorem covers {A : Region} (h : ∀ q, atom q ≤ A) : A = ⊤ := by
  apply top_unique
  intro a b e
  exact SetLike.ext fun q => (show (q ∈ a) = (q ∈ b) from h q a b e).to_iff

theorem complemented (q : ℚ) : IsComplemented (atom q) := by
  let W := SigmaSublocale.principalCongr (LowerSet.Iio q) (LowerSet.Iic q)
  have top : atom q ⊔ W = ⊤ := by
    apply covers
    intro r
    by_cases e : r = q
    · rw [e]; exact le_sup_left
    refine le_sup_of_le_right (SigmaSublocale.le_principalCongr_iff.mpr ?_)
    exact propext (show r < q ↔ r ≤ q from ⟨le_of_lt,fun l => lt_of_le_of_ne l e⟩)
  have miss : ¬ atom q ≤ W := by
    intro l
    have e : (q < q) = (q ≤ q) := SigmaSublocale.le_principalCongr_iff.mp l
    exact lt_irrefl _ (e.mpr le_rfl)
  exact ⟨W,IsCompl.of_eq (((atRat q).kernel_atom.le_iff.mp inf_le_left).resolve_right
    fun e => miss (e.ge.trans inf_le_right)) top⟩

def cut : Point Opens :=
  SigmaSublocale.cutPoint le_total (LowerSet.Iic 0)
    (fun h => (show ¬ (1 : ℚ) ≤ 0 by norm_num)
      (show (1 : ℚ) ∈ LowerSet.Iic 0 from h.symm ▸ (show (1 : ℚ) ∈ (⊤ : Opens) from trivial)))

theorem cut_at (q : ℚ) : cut (LowerSet.Iic q) ↔ 0 < q := by
  change ¬ LowerSet.Iic q ≤ LowerSet.Iic 0 ↔ _
  rw [LowerSet.Iic_le]
  exact (not_le : ¬ q ≤ 0 ↔ 0 < q)

theorem missed (q : ℚ) : ¬ atom q ≤ kernel cut := by
  intro h
  have k := (atRat q).kernel_atom
  have e : atom q = kernel cut :=
    (cut.kernel_atom.le_iff.mp h).resolve_left k.ne_bot
  have test (r : ℚ) : q ≤ r ↔ 0 < r := by
    rw [← cut_at,← cut.kernel_le_open_iff,← e]
    exact ((atRat q).kernel_le_open_iff (LowerSet.Iic r)).symm
  have pos := (test q).mp le_rfl
  exact (not_le_of_gt (half_lt_self pos)) ((test _).mpr (half_pos pos))

theorem rare_cut : Order.IsRare (kernel cut) := by
  intro B cov
  exact (covers fun q => ((atom_or (atRat q).kernel_atom).mp
    (le_top.trans cov)).resolve_left (missed q)).ge

def listQ := (exists_surjective_nat ℚ).choose

theorem enumerates : Function.Surjective listQ := (exists_surjective_nat ℚ).choose_spec

def coins (n : ℕ) : SigmaValuation Region :=
  atAtom (atRat (listQ n)).kernel_atom (complemented _)

instance (n : ℕ) : (coins n).IsProbabilityValuation := by
  classical
  exact ⟨show (if atom (listQ n) ≤ ⊤ then (1 : ℝ≥0∞) else 0) = 1 from by simp⟩

def atomic : SigmaValuation Region := geometric coins

instance : atomic.IsProbabilityValuation := by unfold atomic; infer_instance

theorem point_formula (n : ℕ) : (coins n).onOpens = dirac (atRat (listQ n)) := atPoint _ _

theorem strict : Random.IsFaithful atomic.onOpens := by
  intro a b l e
  refine le_antisymm l ?_
  intro q h
  by_contra bad
  obtain ⟨i,rfl⟩ := enumerates q
  have t : (coins i).onOpens a < (coins i).onOpens b := by
    rw [point_formula,dirac_apply,dirac_apply,ite_eq_right (show ¬ atRat (listQ i) a from bad),
      ite_eq_left (show atRat (listQ i) b from h)]
    exact zero_lt_one
  exact (geometric_strict coins (SigmaSublocale.openSub_mono l) i t).ne e

instance : atomic.onOpens.IsProbabilityValuation :=
  ⟨by rw [onOpens_top,IsProbabilityValuation.measure_top]⟩

theorem positive_zero : 0 < atomic.onOpens (LowerSet.Iic 0) := by
  by_contra! n
  have e := strict ⊥ _ bot_le (atomic.onOpens.map_bot.trans (bot_unique n).symm)
  exact (show (0 : ℚ) ∉ (⊥ : Opens) from id)
    (show (0 : ℚ) ∈ (⊥ : Opens) by rw [e]; exact (le_rfl : (0 : ℚ) ≤ 0))

end
end RationalRays
