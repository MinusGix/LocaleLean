/-
Copyright (c) 2026 LocaleLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LocaleLean contributors
-/

import LocaleLean.Integration.StakeInformation
import LocaleLean.Integration.LocalDeadlines
import LocaleLean.Integration.ClopenLimits

/-! # A single fair bet after the first alarm

Given any old open U, bet on the next toss once the current prefix certifies U.
The account changes at most once. On any refinement, local Cauchy deadlines
for this game are equivalent to decidability of the transported open.
-/

open scoped LocaleIntegral Topology
namespace CantorSpace.DelayedBet
open LocaleLean.Integration ObservationFiltration SigmaCompleteLattice Filter
open NoAlarm (child quote_children)
open Stake (word cell cell_anti pad pad_eq)
noncomputable section
variable (U : RandomOpens)

open Classical in
def value (x : ℕ → Bool) : ℕ → ℝ
  | 0 => 0
  | n + 1 => if value x n = 0 ∧ cell x n ≤ U then
      (if x n then 1 else -1) else value x n

theorem bounded (x : ℕ → Bool) (n : ℕ) :
    value U x n = 0 ∨ |value U x n| = 1 := by
  induction n with
  | zero => exact Or.inl rfl
  | succ n ih =>
    rw [value]
    split
    · right; split <;> norm_num
    · exact ih

theorem frozen (x : ℕ → Bool) {i j : ℕ} (ij : i ≤ j) (ne : value U x i ≠ 0) :
    value U x j = value U x i := by
  induction j, ij using Nat.le_induction with
  | base => rfl
  | succ j _ ih => simp [value, ih, ne]

theorem paid_le (x : ℕ → Bool) (n : ℕ) (ne : value U x n ≠ 0) : cell x n ≤ U := by
  induction n with
  | zero => exact (ne rfl).elim
  | succ n ih =>
    apply (cell_anti x (Nat.le_succ n)).trans
    rw [value] at ne
    split at ne
    · exact ‹_ ∧ _›.2
    · exact ih ne

theorem paid_next (x : ℕ → Bool) (n : ℕ) (h : cell x n ≤ U) :
    value U x (n + 1) ≠ 0 := by
  by_cases z : value U x n = 0
  · cases e : x n <;> simp [value, z, h, e]
  · rwa [frozen U x (Nat.le_succ n) z]

private theorem same {x y : ℕ → Bool} {n : ℕ} (h : ∀ i < n, x i = y i) :
    cell x n = cell y n := congrArg (prefixObservation n).cell
      (show word x n = word y n from funext fun i => h i i.isLt)

theorem depends {x y : ℕ → Bool} {n : ℕ} (h : ∀ i < n, x i = y i) :
    value U x n = value U y n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have e : ∀ i < n, x i = y i := fun i hi => h i (by omega)
    rw [value, value, ih e, same e, h n (Nat.lt_succ_self _)]

def prices (n : ℕ) (w : (prefixObservation n).Index) := value U (pad w) n

def account (n : ℕ) : L¹ₗ randomValuation := (prefixObservation n).table (prices U n)

open Classical in
private theorem child_price (n : ℕ) (w : Fin n → Bool) (b : Bool) :
    prices U (n + 1) (child w b) =
      if prices U n w = 0 ∧ cell (pad w) n ≤ U then
        (if b then 1 else -1) else prices U n w := by
  have eq : ∀ i < n, pad (child w b) i = pad w i := by
    intro i hi
    change pad (child w b) (⟨i, hi⟩ : Fin n).castSucc = pad w (⟨i, hi⟩ : Fin n)
    have same (j : Fin n) : child w b j.castSucc = w j := by simp [child]
    rw [pad_eq, pad_eq]
    exact same ⟨i, hi⟩
  have e : pad (child w b) n = b := by
    change pad (child w b) (Fin.last n) = b
    rw [pad_eq]
    simp [child]
  unfold prices
  rw [value, e, depends U eq, same eq]

theorem fair : coinReports.Martingale (account U) := by
  have step (n : ℕ) : (prefixObservation n).condExp (account U (n + 1)) = account U n := by
    rw [Observation.condExp_apply]
    apply congrArg (prefixObservation n).table
    funext w
    change Fin n → Bool at w
    rw [quote_children, account, Observation.quote_table, child_price, child_price]
    split
    · rename_i h
      norm_num [h.1]
    · ring
  intro i j ij
  induction j, ij using Nat.le_induction with
  | base => exact (prefixObservation i).condExp_table (prices U i)
  | succ j h ih =>
    rw [← (coinReports.refine h).coarse_fine]
    exact (congrArg (coinReports.atTime i).condExp (step j)).trans ih

theorem converges :
    ∃ x : L¹ₗ randomValuation, Tendsto (account U) atTop (𝓝 x) ∧
      coinReports.prices x = account U := by
  apply (fair U).converges
  intro ε he
  refine ⟨1, zero_le_one, fun n => ?_⟩
  change dist (account U n) ((prefixObservation n).capped 1 (account U n)) < ε
  rw [Observation.capped, account, Observation.quote_table]
  have h (w : (prefixObservation n).Index) : Observation.clip 1 (prices U n w) = prices U n w := by
    apply Observation.clip_eq
    rcases bounded U (pad w) n with e | e
    · simp [prices, e]
    · exact e.le
  simp_rw [h]
  rwa [dist_self]

theorem quoted (x : ℕ → Bool) {n m : ℕ} (le : n ≤ m) :
    (prefixObservation m).quote (account U n) (word x m) = value U x n := by
  have h : ∀ i < n, pad (word x n) i = x i := fun i hi => pad_eq _ ⟨i, hi⟩
  have sub : (prefixObservation m).cell (word x m) ≤ (prefixObservation n).cell (word x n) :=
    cell_anti x le
  unfold Observation.quote account
  rw [(prefixObservation n).table_on (prices U n) (word x n) sub]
  exact (mul_div_cancel_right₀ _ ((prefixObservation m).weight_pos (word x m)).ne').trans
    (depends U h)

/-- The clopen report that the bet has already paid. -/
def paid (n : ℕ) : Clopen RandomOpens :=
  let h := ((prefixObservation n).decides_large (account U n) (1 / 2)).isComplemented
  ⟨_, h.choose, h.choose_spec⟩

private theorem words (n : ℕ) (w : (prefixObservation n).Index) :
    ∃ x, word x n = w := ⟨pad w, funext (pad_eq w)⟩

theorem paid_on (x : ℕ → Bool) (n : ℕ) (ne : value U x n ≠ 0) :
    cell x n ≤ (paid U n).elt := by
  apply (prefixObservation n).cell_le_large (account U n) (1 / 2) (word x n)
  rw [quoted U x le_rfl, (bounded U x n).resolve_left ne]
  norm_num

theorem paid_off (x : ℕ → Bool) (n : ℕ) (z : value U x n = 0) :
    cell x n ≤ (paid U n).compl := by
  apply (paid U n).isCompl'.le_right_iff.mpr
  apply Finset.disjoint_sup_right.mpr
  intro w hw
  apply (prefixObservation n).disjoint
  intro e
  have gt := (Finset.mem_filter.mp hw).2
  rw [← e, quoted U x le_rfl, z] at gt
  norm_num at gt


/-- It suffices to test a containment on the prefixes certifying U at
arbitrarily late stages. Ordinary streams only index the finite words. -/
private theorem cover {V : RandomOpens} (N : ℕ)
    (h : ∀ n ≥ N, ∀ x, cell x n ≤ U → cell x (n + 1) ≤ V) : U ≤ V := by
  obtain ⟨D, eq, dec⟩ := coinReports_generate U
  rw [← eq]
  apply σSup_le
  intro i
  obtain ⟨k, hk⟩ := dec i
  let n := max k N
  have d := hk.mono (coinReports.refine (show k ≤ n from le_max_left _ _))
  have a : D i ≤ U := (le_σSup D i).trans eq.le
  have c := (prefixObservation (n + 1)).cover
  calc
    D i = D i ⊓ Finset.univ.sup (prefixObservation (n + 1)).cell := by rw [c, inf_top_eq]
    _ ≤ V := by
      rw [Finset.sup_inf_distrib_left]
      apply Finset.sup_le
      intro w _
      obtain ⟨x, rfl⟩ := words (n + 1) w
      rcases d (word x n) with le | off
      · exact inf_le_right.trans (h n (le_max_right _ _) x (le.trans a))
      · exact (off.mono_left (cell_anti x (Nat.le_succ n))).symm.le_bot.trans bot_le

theorem paid_cover : σSup (fun n => (paid U n).elt) = U := by
  apply le_antisymm
  · apply σSup_le
    intro n
    apply Finset.sup_le
    intro w hw
    obtain ⟨x, rfl⟩ := words n w
    apply paid_le U x n
    intro z
    have gt := (Finset.mem_filter.mp hw).2
    rw [quoted U x le_rfl, z] at gt
    norm_num at gt
  · apply cover U 0
    intro n _ x le
    exact (paid_on U x _ (paid_next U x n le)).trans
      (le_σSup (fun j => (paid U j).elt) (n + 1))

open TailLaw

private theorem swing_le {t : ℝ} (ht : 0 ≤ t) (N : ℕ) :
    coinReports.swings (account U) t N ≤ late U (paid U) N := by
  apply σSup_le
  intro i
  apply σSup_le
  intro j
  let m := N + i + j
  let P := prefixObservation m
  apply Finset.sup_le
  intro w hw
  obtain ⟨x, rfl⟩ := words m w
  have gt : t < |P.quote (account U m - account U (N + i)) (word x m)| :=
    (Finset.mem_filter.mp hw).2
  have diff : P.quote (account U m - account U (N + i)) (word x m) =
      P.quote (account U m) (word x m) - P.quote (account U (N + i)) (word x m) := by
    unfold Observation.quote
    rw [← SignedLayer.integralOnL_apply, map_sub, sub_div]
    rfl
  rw [diff, quoted U x le_rfl, quoted U x (Nat.le_add_right _ _)] at gt
  have ne : value U x m ≠ value U x (N + i) := fun e => by
    rw [e, sub_self, abs_zero] at gt
    exact ht.not_gt gt
  have z : value U x (N + i) = 0 := by
    by_contra h
    exact ne (frozen U x (Nat.le_add_right _ _) h)
  have z' : value U x N = 0 := by
    by_contra h
    exact h ((frozen U x (Nat.le_add_right N i) h).symm.trans z)
  exact le_inf (paid_le U x m (z ▸ ne))
    ((cell_anti x (show N ≤ m by unfold m; omega)).trans (paid_off U x N z'))

private theorem late_le {t : ℝ} (ht : t < 1) (N : ℕ) :
    late U (paid U) N ≤ coinReports.swings (account U) t N := by
  have h : U ≤ (paid U N).elt ⊔ coinReports.swings (account U) t N := by
    apply cover U N
    intro n hn x hU
    by_cases z : value U x N = 0
    · apply le_sup_of_le_right
      unfold swings
      obtain ⟨j, hj⟩ := Nat.exists_eq_add_of_le (hn.trans (Nat.le_succ n))
      refine le_trans ?_ (le_σSup _ 0)
      rw [Nat.add_zero]
      refine le_trans ?_ (le_σSup _ j)
      change cell x (n + 1) ≤ (prefixObservation (N + j)).large
        (account U (N + j) - account U N) t
      rw [← hj]
      let P := prefixObservation (n + 1)
      apply P.cell_le_large _ _ (word x (n + 1))
      have diff : P.quote (account U (n + 1) - account U N) (word x (n + 1)) =
          P.quote (account U (n + 1)) (word x (n + 1)) -
          P.quote (account U N) (word x (n + 1)) := by
        unfold Observation.quote
        rw [← SignedLayer.integralOnL_apply, map_sub, sub_div]
        rfl
      rw [diff, quoted U x le_rfl, quoted U x (hn.trans (Nat.le_succ n)), z, sub_zero,
        (bounded U x _).resolve_left (paid_next U x n hU)]
      exact ht
    exact ((cell_anti x (hn.trans (Nat.le_succ n))).trans (paid_on U x N z)).trans le_sup_left
  unfold late
  refine (inf_le_inf_right _ h).trans ?_
  rw [inf_sup_right, (paid U N).isCompl'.inf_eq_bot, bot_sup_eq]
  exact inf_le_left

/-- The failure of a half-unit bound is exactly an unpaid future alarm. -/
theorem swings_half :
    coinReports.swings (account U) (1 / 2) = late U (paid U) :=
  funext fun N => le_antisymm (swing_le U (by norm_num) N) (late_le U (by norm_num) N)

theorem empty_divergence : coinReports.divergence (account U) = ⊥ := by
  apply bot_unique
  apply SigmaSublocale.iSup_le
  intro k
  refine le_trans ?_ (late_empty (paid_cover U)).le
  apply SigmaSublocale.le_iInf
  intro N
  exact (SigmaSublocale.iInf_le _ N).trans (SigmaSublocale.openSub_mono
    (swing_le U (by positivity) N))

variable {Y : Type} [SigmaFrame Y] (b : RandomOpens →σ Y)

theorem half_iff : Deadlines b (coinReports.swings (account U) (1 / 2)) ↔
    IsComplemented (b U) := by
  rw [swings_half, deadlines_iff_complement b (paid_cover U)]

theorem local_iff : coinReports.LocallyCauchy (account U) b ↔ IsComplemented (b U) := by
  constructor
  · intro h
    apply (half_iff U b).mp
    have d := h 1
    rw [show (1 / ((1 : ℕ) + 1 : ℝ)) = 1 / 2 by norm_num] at d
    exact d
  · intro h k
    obtain ⟨W, cov, good⟩ := (deadlines_iff_complement b (paid_cover U)).mpr h
    refine ⟨W, cov, fun i => ?_⟩
    obtain ⟨N, e⟩ := good i
    exact ⟨N, bot_unique ((inf_le_inf_right _ (b.monotone
      (swing_le U (by positivity) N))).trans e.le)⟩

theorem no_half_deadline :
    ¬ Deadlines SigmaFrameHom.id (coinReports.swings (account NoAlarm.alarm) (1 / 2)) :=
  fun h => NoAlarm.no_complement ((half_iff _ _).mp h)

open Conditioning NoAlarm

/-- Local deadlines for just these one-bet martingales test full conditioning. -/
theorem full_iff {ι : Type*} (s : ι → L¹ₗ randomValuation) :
    Function.Bijective (incl random_fitted s) ↔
      ∀ V, coinReports.LocallyCauchy (account V) (base random_fitted s) := by
  simp only [local_iff, incl_bijective_iff]

/-- Even among martingales bounded by one and having empty divergence,
universal local Cauchy deadlines characterize the full refinement. -/
theorem full_iff_bounded {ι : Type*} (s : ι → L¹ₗ randomValuation) :
    Function.Bijective (incl random_fitted s) ↔
      ∀ M, coinReports.Martingale M →
        (∀ n w, |(prefixObservation n).quote (M n) w| ≤ 1) →
        coinReports.divergence M = ⊥ →
        coinReports.LocallyCauchy M (base random_fitted s) := by
  constructor
  · intro full M _ _ empty k
    apply (full_iff_empty_deadlines random_fitted s random_clopen_cover).mp full _
      (swings_antitone _ _ _)
    exact bot_unique ((SigmaSublocale.le_iSup _ k).trans empty.le)
  · intro h
    apply (full_iff s).mpr
    intro V
    apply h _ (fair V) _ (empty_divergence V)
    intro n w
    obtain ⟨x, rfl⟩ := words n w
    rw [quoted V x le_rfl]
    rcases bounded V x n with e | e
    · simp [e]
    · exact e.le

theorem countable_misses {ι : Type*} [Countable ι] (s : ι → L¹ₗ randomValuation) :
    ∃ V, ¬ coinReports.LocallyCauchy (account V) (base random_fitted s) := by
  exact not_forall.mp fun h => CountablePrices.countable_never_full s ((full_iff s).mpr h)

end
end CantorSpace.DelayedBet
