/-
Copyright (c) 2026 LocaleLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LocaleLean contributors
-/

import LocaleLean.Integration.CauchyCriterion
import LocaleLean.Integration.LocalDeadlines
import LocaleLean.Integration.ClopenLimits

/-! # One-jump martingales turn an open test into a convergence task

Once a quote is nonzero it stays fixed. Assume a uniform positive
lower bound on nonzero magnitudes. Then every swing open below the
gap is precisely a late first payment. Divergence is empty. Obtaining
any such deadline is equivalent to deciding whether payment ever occurs.
-/

open scoped LocaleIntegral
namespace LocaleLean.Integration.ObservationFiltration
open SigmaValuation SigmaCompleteLattice TailLaw
open SigmaSublocale (openSub)
noncomputable section
universe u
variable {X Y : Type u} [SigmaFrame X] [SigmaFrame Y] {μ : SigmaValuation X}
    [IsFiniteValuation μ]

/-- Once a nonzero quote appears, the account stops changing.
An initial nonzero value is allowed. -/
structure OneJump (F : ObservationFiltration μ) (s : ℕ → L¹ₗ μ) (δ : ℝ) : Prop where
  mart : F.Martingale s
  pos : 0 < δ
  gap : ∀ n i, (F.atTime n).quote (s n) i ≠ 0 → δ ≤ |(F.atTime n).quote (s n) i|
  fixed : ∀ {n m : ℕ}, n ≤ m → ∀ i, (F.atTime m).quote (s n) i ≠ 0 →
    (F.atTime m).quote (s m) i = (F.atTime m).quote (s n) i

namespace OneJump
variable {F : ObservationFiltration μ} {s : ℕ → L¹ₗ μ} {δ t : ℝ}
    (h : F.OneJump s δ)

def paid (F : ObservationFiltration μ) (s : ℕ → L¹ₗ μ) (n : ℕ) : Clopen X :=
  let p := ((F.atTime n).decides_large (s n) 0).isComplemented
  ⟨_, p.choose, p.choose_spec⟩

def ever (F : ObservationFiltration μ) (s : ℕ → L¹ₗ μ) : X :=
  σSup fun n => (paid F s n).elt

include h

theorem paid_on {n m : ℕ} (le : n ≤ m) {i} (nz : (F.atTime m).quote (s n) i ≠ 0) :
    (F.atTime m).cell i ≤ (paid F s n).elt := by
  rw [h.mart.quote_parent le] at nz
  exact ((F.refine le).le_parent i).trans
    ((F.atTime n).cell_le_large _ _ _ (abs_pos.mpr nz))

theorem quiet_on {n m : ℕ} (le : n ≤ m) {i} (z : (F.atTime m).quote (s n) i = 0) :
    (F.atTime m).cell i ≤ (paid F s n).compl := by
  rw [h.mart.quote_parent le] at z
  exact (paid F s n).isCompl'.disjoint_left_iff.mp
    (((F.atTime n).disjoint_large (s n) 0 _ (by rw [z, abs_zero])).mono_left
      ((F.refine le).le_parent i))

theorem paid_mono : Monotone (paid F s) := by
  intro n m le
  change (paid F s n).elt ≤ (paid F s m).elt
  rw [← top_inf_eq (paid F s n).elt, ← (F.atTime m).cover, Finset.sup_inf_distrib_right]
  apply Finset.sup_le
  intro i _
  by_cases z : (F.atTime m).quote (s n) i = 0
  · exact (inf_le_inf_right _ (h.quiet_on le z)).trans
      ((paid F s n).isCompl'.symm.inf_eq_bot.le.trans bot_le)
  exact inf_le_left.trans (h.paid_on le_rfl (by rw [h.fixed le _ z]; exact z))

omit h [IsFiniteValuation μ] in
private theorem quote_sub (P : Observation μ) (x y : L¹ₗ μ) (i : P.Index) :
    P.quote (x - y) i = P.quote x i - P.quote y i := by
  unfold Observation.quote
  rw [← SignedLayer.integralOnL_apply, map_sub, sub_div]
  rfl

theorem swings_le (ht : 0 ≤ t) (N : ℕ) :
    F.swings s t N ≤ late (ever F s) (paid F s) N := by
  apply σSup_le
  intro i
  apply σSup_le
  intro j
  let n := N+i
  let m := n+j
  have a : N ≤ n := Nat.le_add_right _ _
  have l : n ≤ m := Nat.le_add_right _ _
  apply Finset.sup_le
  intro w mem
  have big : t < |(F.atTime m).quote (s m - s n) w| := (Finset.mem_filter.mp mem).2
  rw [quote_sub] at big
  have z : (F.atTime m).quote (s n) w = 0 := by
    by_contra ne
    rw [h.fixed l _ ne, sub_self, abs_zero] at big
    exact ht.not_gt big
  rw [z, sub_zero] at big
  have nz := abs_pos.mp (ht.trans_lt big)
  exact le_inf ((h.paid_on le_rfl nz).trans (le_σSup (fun k => (paid F s k).elt) m))
    ((h.quiet_on l z).trans ((paid F s N).isCompl'.Antitone
      (paid F s n).isCompl' (h.paid_mono a)))

theorem late_le_swings (lt : t < δ) (N : ℕ) :
    late (ever F s) (paid F s) N ≤ F.swings s t N := by
  rw [late, ever, SigmaFrame.σSup_inf_eq]
  apply σSup_le
  intro m
  rcases le_total m N with le | le
  · exact (inf_le_inf_right _ (show (paid F s m).elt ≤ (paid F s N).elt from
      h.paid_mono le)).trans ((paid F s N).isCompl'.inf_eq_bot.le.trans bot_le)
  have sub : (F.atTime m).large (s m - s N) t ≤ F.swings s t N := by
    obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le le
    unfold swings
    apply le_trans _ (le_σSup _ 0)
    apply le_trans _ (le_σSup _ j)
    exact le_rfl
  change (F.atTime m).large (s m) 0 ⊓ _ ≤ _
  rw [Observation.large, Finset.sup_inf_distrib_right]
  apply Finset.sup_le
  intro i mem
  by_cases z : (F.atTime m).quote (s N) i = 0
  · apply inf_le_left.trans
    apply le_trans _ sub
    apply Observation.cell_le_large
    rw [quote_sub, z, sub_zero]
    exact lt.trans_le (h.gap _ _ (abs_pos.mp (Finset.mem_filter.mp mem).2))
  exact (inf_le_inf_right _ (h.paid_on le z)).trans
    ((paid F s N).isCompl'.inf_eq_bot.le.trans bot_le)

theorem swings_eq (ht : 0 ≤ t) (lt : t < δ) :
    F.swings s t = late (ever F s) (paid F s) :=
  funext fun N => le_antisymm (h.swings_le ht N) (h.late_le_swings lt N)

theorem empty : F.divergence s = ⊥ := by
  apply bot_unique
  apply SigmaSublocale.iSup_le
  intro k
  apply le_trans _ (late_empty (C := paid F s) (U := ever F s) rfl).le
  apply SigmaSublocale.le_iInf
  intro n
  exact (SigmaSublocale.iInf_le _ n).trans
    (SigmaSublocale.openSub_mono (h.swings_le (by positivity) n))

theorem deadlines_iff (b : X →σ Y) (ht : 0 ≤ t) (lt : t < δ) :
    Deadlines b (F.swings s t) ↔ IsComplemented (b (ever F s)) := by
  rw [h.swings_eq ht lt]
  exact deadlines_iff_complement b rfl

/-- One deadline works simultaneously for every positive tolerance
on each of the covering reports. -/
theorem exact_cover_iff (b : X →σ Y) :
    (∃ W : ℕ → Y, σSup W = ⊤ ∧ ∀ i, ∃ n, b (F.swings s 0 n) ⊓ W i = ⊥) ↔
      IsComplemented (b (ever F s)) :=
  h.deadlines_iff b le_rfl h.pos

theorem locally_iff (b : X →σ Y) :
    F.LocallyCauchy s b ↔ IsComplemented (b (ever F s)) := by
  constructor
  · intro ok
    obtain ⟨k, lt⟩ := exists_nat_one_div_lt h.pos
    exact (h.deadlines_iff b (by positivity) lt).mp (ok k)
  intro comp k
  obtain ⟨W, cov, done⟩ :=
    (deadlines_iff_complement b (C := paid F s) (U := ever F s) rfl).mpr comp
  refine ⟨W, cov, fun i => ?_⟩
  obtain ⟨n, off⟩ := done i
  exact ⟨n, bot_unique ((inf_le_inf_right _ (b.monotone (h.swings_le (by positivity) n))).trans
    off.le)⟩

theorem common_iff (b : X →σ Y) :
    (∃ W : ℕ → Y, σSup W = ⊤ ∧ ∀ i, On (fun k => F.swings s (1 / (k+1 : ℝ))) b (W i))
      ↔ IsComplemented (b (ever F s)) := by
  constructor
  · rintro ⟨W, cov, ok⟩
    exact (h.locally_iff b).mp fun k => ⟨W, cov, fun i => ok i k⟩
  intro comp
  obtain ⟨W, cov, done⟩ :=
    (deadlines_iff_complement b (C := paid F s) (U := ever F s) rfl).mpr comp
  refine ⟨W, cov, fun i k => ?_⟩
  obtain ⟨n, off⟩ := done i
  exact ⟨n, bot_unique ((inf_le_inf_right _ (b.monotone (h.swings_le (by positivity) n))).trans
    off.le)⟩

end OneJump
end
end LocaleLean.Integration.ObservationFiltration
