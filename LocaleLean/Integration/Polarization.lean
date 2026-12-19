/-
Copyright (c) 2026 LocaleLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LocaleLean contributors
-/
import LocaleLean.Integration.SplitEvent
import LocaleLean.Integration.HighQuotes
import LocaleLean.Integration.ExactConvergence

/-! # A bounded martingale with dense divergence after countably many prices

Choose the displays first. An event splitting every refined report has
finite-prefix prices arbitrarily close to one and subsequently arbitrarily
close to zero inside every such report. The divergence sublocale remains
dense while the prices converge in L¹.
-/

open scoped LocaleIntegral ENNReal Topology
namespace CantorSpace.CountablePrices
open LocaleLean.Integration LocaleLean.Integration.Conditioning
open SigmaValuation SigmaCompleteLattice NoAlarm Filter
open SigmaSublocale (openSub)
noncomputable section

local notation "H" => Hull randomValuation random_fitted
private abbrev measure := mass randomValuation random_fitted
private abbrev obs := embed randomValuation random_fitted

/-- The Boolean event is priced on the original finite-prefix reports. -/
def experiment : Experiment randomValuation measure :=
  ⟨coinReports, coinReports_generate, obs, mass_embed _ _⟩

private theorem high {E : H} (ne : E ≠ ⊥) (N : ℕ) {t : ℝ} (ht : t < 1) :
    ∃ n ≥ N, ∃ i, t < (coinReports.atTime n).quote (experiment.density E) i := by
  have pos : measure E ≠ 0 := fun e => ne
    ((faithful _ _ _ _ bot_le (measure.map_bot.trans e.symm)).symm)
  apply ObservationFiltration.high_quote coinReports_generate
    (ENNReal.toReal_pos pos (measure.measure_ne_top _)) _ N ht
  intro ε he
  obtain ⟨W, cheap, U, le, small⟩ := (hull_covers random_fitted).outer
    (faithful randomValuation random_fitted) (complemented _ _) E ε he
  refine ⟨U, ?_, ?_⟩
  · rw [← mass_embed randomValuation random_fitted U]
    have b := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr
      ⟨measure.measure_ne_top E, measure.measure_ne_top W⟩)
      ((measure.mono small).trans (measure.map_sup E W))
    rw [ENNReal.toReal_add (measure.measure_ne_top _) (measure.measure_ne_top _)] at b
    exact b.trans_lt (by exact add_lt_add_right cheap _)
  · rw [Experiment.density_on]
    change (measure (E ⊓ obs U)).toReal = _
    rw [inf_eq_left.mpr le]

private theorem sum_quotes {E F : H} (c : IsCompl E F) (n) (i : (coinReports.atTime n).Index) :
    (coinReports.atTime n).quote (experiment.density E) i +
      (coinReports.atTime n).quote (experiment.density F) i = 1 := by
  let P := coinReports.atTime n
  let C := obs (P.cell i)
  have e := measure.map_sup_of_Disjoint (c.disjoint.mono
    (inf_le_left : E ⊓ C ≤ E) (inf_le_left : F ⊓ C ≤ F))
  rw [← inf_sup_right, c.sup_eq_top, top_inf_eq] at e
  rw [Observation.quote, Observation.quote, ← add_div, Experiment.density_on,
    Experiment.density_on,
    ← ENNReal.toReal_add (measure.measure_ne_top _) (measure.measure_ne_top _)]
  change (measure (E ⊓ C) + measure (F ⊓ C)).toReal / P.weight i = 1
  rw [← e, show measure C = randomValuation (P.cell i) from mass_embed _ _ _]
  exact div_self (P.weight_pos i).ne'

variable {ι : Type*} (s : ι → L¹ₗ randomValuation)
local notation "Y" => Space random_fitted s
local notation "J" => incl random_fitted s
local notation "b" => base random_fitted s

private theorem high_in {A : Y} {E : H} (h : J A ⊓ E ≠ ⊥) (N : ℕ)
    {t : ℝ} (p : 0 < t) (ht : t < 1) :
    ∃ n ≥ N, ∃ i, A ⊓ b ((coinReports.atTime n).cell i) ≠ ⊥ ∧
      t < (coinReports.atTime n).quote (experiment.density E) i := by
  obtain ⟨n, hn, i, gt⟩ := high h N ht
  let P := coinReports.atTime n
  let C := P.cell i
  rw [Observation.quote, Experiment.density_on] at gt
  refine ⟨n, hn, i, ?_, gt.trans_le ?_⟩
  · intro eq
    have z : J A ⊓ obs C = ⊥ := (congrArg J eq).trans (J).map_bot
    change t < (measure (J A ⊓ E ⊓ obs C)).toReal / P.weight i at gt
    rw [inf_right_comm, z, bot_inf_eq, measure.map_bot, ENNReal.toReal_zero, zero_div] at gt
    exact p.not_gt gt
  · rw [Observation.quote, Experiment.density_on]
    exact div_le_div_of_nonneg_right (ENNReal.toReal_mono (measure.measure_ne_top _)
      (measure.mono (inf_le_inf_right _ inf_le_right))) (P.weight_pos i).le

/-- Finite reports for a high price followed by a low one, both
compatible with A. The later cell refines the earlier cell. -/
theorem reversal {E F : H} (c : IsCompl E F)
    (split : ∀ A : Y, A ≠ ⊥ → J A ⊓ E ≠ ⊥ ∧ J A ⊓ F ≠ ⊥)
    (A : Y) (ha : A ≠ ⊥) (N : ℕ) {t : ℝ} (p : 0 < t) (ht : t < 1) :
    ∃ n ≥ N, ∃ m > n, ∃ i j,
      (coinReports.atTime m).cell j ≤ (coinReports.atTime n).cell i ∧
      A ⊓ b ((coinReports.atTime m).cell j) ≠ ⊥ ∧
      t < (coinReports.atTime n).quote (experiment.density E) i ∧
      (coinReports.atTime m).quote (experiment.density E) j < 1 - t := by
  obtain ⟨n, hn, i, ne, hi⟩ := high_in s (split A ha).1 N p ht
  obtain ⟨m, hm, j, ok, hj⟩ := high_in s (split _ ne).2 (n + 1) p ht
  let P := coinReports.atTime n
  let Q := coinReports.atTime m
  have sub : Q.cell j ≤ P.cell i := by
    obtain ⟨k, le⟩ := coinReports.refine (show n ≤ m by omega) j
    by_cases e : k = i
    · exact e ▸ le
    have d : P.cell i ⊓ Q.cell j = ⊥ := ((P.disjoint (Ne.symm e)).mono_right le).eq_bot
    apply False.elim
    apply ok
    rw [inf_assoc, ← (b).map_inf, d, (b).map_bot, inf_bot_eq]
  refine ⟨n, hn, m, hm, i, j, sub, ?_, hi, ?_⟩
  · exact fun e => ok (bot_unique ((inf_le_inf_right _ inf_le_left).trans e.le))
  · linarith only [sum_quotes c m j, hj]

theorem swings_hit {E F : H} (c : IsCompl E F)
    (split : ∀ A : Y, A ≠ ⊥ → J A ⊓ E ≠ ⊥ ∧ J A ⊓ F ≠ ⊥)
    (A : Y) (ha : A ≠ ⊥) (N : ℕ) {t : ℝ} (p : 0 < t) (ht : t < 1) :
    A ⊓ b (coinReports.swings (coinReports.prices (experiment.density E)) t N) ≠ ⊥ := by
  obtain ⟨n, hn, m, hm, i, j, sub, ok, hi, lo⟩ := reversal s c split A ha N
    (show 0 < (1 + t) / 2 by linarith) (by linarith)
  let x := experiment.density E
  let P := coinReports.atTime n
  let Q := coinReports.atTime m
  have eq : Q.quote (coinReports.prices x n) j = P.quote x i := by
    unfold ObservationFiltration.prices
    rw [Observation.condExp_apply, Observation.quote, P.table_on _ i sub]
    exact mul_div_cancel_right₀ _ (Q.weight_pos j).ne'
  have gt : t < |Q.quote (coinReports.prices x m - coinReports.prices x n) j| := by
    have e : ∀ y z, Q.quote (y - z) j = Q.quote y j - Q.quote z j := by
      intro y z
      unfold Observation.quote
      rw [← SignedLayer.integralOnL_apply, map_sub, sub_div]
      rfl
    rw [e, eq, ObservationFiltration.prices, Observation.quote_condExp]
    apply lt_of_lt_of_le _ (neg_le_abs _)
    change _ < -(Q.quote (experiment.density E) j - P.quote (experiment.density E) i)
    linarith only [hi, lo]
  have le : Q.cell j ≤ coinReports.swings (coinReports.prices x) t N := by
    apply le_trans (Q.cell_le_large _ _ j gt)
    let a := coinReports.prices x
    change (coinReports.atTime m).large (a m - a n) t ≤ _
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hn
    obtain ⟨l, rfl⟩ := Nat.exists_eq_add_of_le hm.le
    unfold ObservationFiltration.swings
    exact (le_σSup (fun l => (coinReports.atTime (N + k + l)).large
      (a (N + k + l) - a (N + k)) t) l).trans (le_σSup (fun i => σSup fun r =>
      (coinReports.atTime (N + i + r)).large (a (N + i + r) - a (N + i)) t) k)
  exact fun h => ok (bot_unique ((inf_le_inf_left _ ((b).monotone le)).trans h.le))

/-- Every tail of swings at every threshold strictly below one is dense. -/
def SwingsEverywhere (x : L¹ₗ randomValuation) : Prop :=
  ∀ t : ℝ, 0 < t → t < 1 → ∀ N (A : Y), A ≠ ⊥ →
    A ⊓ b (coinReports.swings (coinReports.prices x) t N) ≠ ⊥

theorem dense_divergence {x : L¹ₗ randomValuation} (h : SwingsEverywhere s x) :
    IsDense (SigmaSublocale.pullback b (coinReports.divergence (coinReports.prices x))) := by
  let D (k : ℕ) := SigmaSublocale.iInf fun N =>
    openSub (coinReports.swings (coinReports.prices x) (1 / (k + 1 : ℝ)) N)
  apply IsDense.mono (SigmaSublocale.pullback_mono b (SigmaSublocale.le_iSup D 1))
  apply IsDense.mono _ densestSub_isDense
  unfold D
  rw [SigmaSublocale.iInf_eq_sInf]
  change densestSub ≤ SigmaSublocale.pullback b (InfSet.sInf _)
  rw [SigmaSublocale.pullback_sInf]
  apply SigmaSublocale.le_sInf
  rintro _ ⟨_, ⟨n, rfl⟩, rfl⟩
  rw [SigmaSublocale.pullback_openSub]
  apply le_densestSub
  intro A a
  change ⊥ ⊓ _ = A ⊓ _ at a
  rw [bot_inf_eq] at a
  exact Classical.byContradiction fun ne =>
    h _ (by positivity) (by norm_num) n A ne a.symm

theorem dense_ne_empty {D : SigmaSublocale Y} (h : IsDense D) : D ≠ ⊥ := by
  intro e
  rw [e] at h
  have eq := h ⊤ trivial
  exact top_ne_bot (base_injective random_fitted s randomValuation_faithful
    (by rw [SigmaFrameHom.map_top, SigmaFrameHom.map_bot]; exact eq))

theorem quotes_bounded (E : H) (n : ℕ) (i : (coinReports.atTime n).Index) :
    (coinReports.atTime n).quote (experiment.density E) i ∈ Set.Icc (0 : ℝ) 1 := by
  let P := coinReports.atTime n
  rw [Observation.quote, Experiment.density_on]
  refine ⟨div_nonneg ENNReal.toReal_nonneg (P.weight_pos i).le, ?_⟩
  rw [div_le_iff₀ (P.weight_pos i), one_mul]
  exact ENNReal.toReal_mono (randomValuation.measure_ne_top _)
    ((measure.mono inf_le_right).trans (experiment.marginal _).le)

/-- Choose the countable observer first. One bounded price martingale
converges in mean but has a dense, nonempty, null divergence sublocale
after this observer's refinement. -/
theorem polarizing [Countable ι] :
    ∃ x : L¹ₗ randomValuation,
      coinReports.Martingale (coinReports.prices x) ∧
      (∀ n i, (coinReports.atTime n).quote x i ∈ Set.Icc (0 : ℝ) 1) ∧
      Tendsto (coinReports.prices x) atTop (𝓝 x) ∧
      SwingsEverywhere s x ∧
      randomValuation.outerSub (coinReports.divergence (coinReports.prices x)) = 0 ∧
      IsDense (SigmaSublocale.pullback b (coinReports.divergence (coinReports.prices x))) ∧
      SigmaSublocale.pullback b (coinReports.divergence (coinReports.prices x)) ≠ ⊥ := by
  obtain ⟨E, F, c, split⟩ := split_event s
  let x := experiment.density E
  have h : SwingsEverywhere s x := fun _ p ht N A ha => swings_hit s c split A ha N p ht
  exact ⟨x, coinReports.martingale_prices x, quotes_bounded E, tendsto_coinPrices x, h,
    (coinReports.prices_almostUniformly x).outerSub_divergence, dense_divergence s h,
    dense_ne_empty s (dense_divergence s h)⟩

end
end CantorSpace.CountablePrices
