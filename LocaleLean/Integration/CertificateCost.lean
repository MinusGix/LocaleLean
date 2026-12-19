/-
Copyright (c) 2026 LocaleLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LocaleLean contributors
-/
import LocaleLean.Integration.LabelDecisions
import LocaleLean.Integration.DiscreteCost

/-! # The cost of a sufficient integer

For a hereditary task P compare the best attainable expected label
with the sum of the optimal uncovered masses at each finite list size.
The lists need not be consistent. Concatenating lists of dyadic sizes
costs at most a factor four in the infimum.
-/

open scoped ENNReal
namespace LocaleLean.Integration.EventTask
open SigmaValuation SigmaCompleteLattice ReportFamily
noncomputable section
universe u
variable {B : Type u} [SigmaFrame B] (ν : SigmaValuation B) (P : LowerSet B)

/-- The infimum of the mass left uncovered by n sufficient regions.
A list can be padded with bottom when the task is nonempty. -/
def remaining (n : ℕ) : ℝ≥0∞ :=
  ⨅ (W : ℕ → B) (_ : ∀ i, W i ∈ P) (D : B) (_ : partialSup W n ⊔ D = ⊤), ν D

/-- Sum of the best possible tail costs with zero-based labels. -/
def profile : ℝ≥0∞ := ∑' n : ℕ, remaining ν P (n+1)

/-- A label is sufficient if each value by itself gives a good region. -/
def Sufficient (a : Set ℕ →σ B) := ∀ i, cells a i ∈ P

/-- Cost refers to the integer, with its first value numbered zero. -/
def bestMean : ℝ≥0∞ :=
  ⨅ (a : Set ℕ →σ B) (_ : Sufficient P a), Search.mean ν a

theorem remaining_le {W : ℕ → B} (good : ∀ i, W i ∈ P) {D : B} {n}
    (cov : partialSup W n ⊔ D = ⊤) : remaining ν P n ≤ ν D :=
  iInf_le_of_le W (iInf_le_of_le good (iInf_le_of_le D (iInf_le _ cov)))

theorem remaining_lt_iff (n : ℕ) (x : ℝ≥0∞) :
    remaining ν P n < x ↔
      ∃ (W : ℕ → B), (∀ i, W i ∈ P) ∧ ∃ D, partialSup W n ⊔ D = ⊤ ∧ ν D < x := by
  simp only [remaining, iInf_lt_iff, exists_prop]

theorem remaining_anti : Antitone (remaining ν P) := by
  intro n m le
  apply le_iInf
  intro W
  refine le_iInf fun ok => le_iInf fun D => le_iInf fun full => remaining_le ν P ok ?_
  exact top_unique (full.ge.trans (sup_le_sup_right (partialSup_mono W le) D))

theorem remaining_ne_top [IsFiniteValuation ν] (bot : ⊥ ∈ P) (n : ℕ) :
    remaining ν P n ≠ ∞ :=
  ne_top_of_le_ne_top (ν.measure_ne_top ⊤)
    (remaining_le ν P (fun _ => bot) (sup_top_eq _))

theorem cell_prefix (a : Set ℕ →σ B) (n : ℕ) :
    partialSup (cells a) n = a (Set.Iio n) := by
  induction n with
  | zero =>
    rw [partialSup_zero, show Set.Iio (0 : ℕ) = ⊥ by ext i; simp, a.map_bot]
  | succ n ih =>
    rw [partialSup_succ, ih, cells, ← a.map_sup]
    congr 1
    ext i
    change i = n ∨ i < n ↔ i < n + 1
    omega

theorem cell_tail (a : Set ℕ →σ B) (n : ℕ) :
    IsCompl (partialSup (cells a) (n+1)) (a (Set.Ioi n)) := by
  rw [cell_prefix, show Set.Iio (n+1) = Set.Iic n by ext; simp, ← Set.compl_Iic]
  exact IsCompl.of_eq (by rw [← a.map_inf, inf_compl_eq_bot, a.map_bot])
    (by rw [← a.map_sup, sup_compl_eq_top, a.map_top])

theorem profile_le_mean {a : Set ℕ →σ B} (good : Sufficient P a) :
    profile ν P ≤ Search.mean ν a := by
  rw [Search.mean_eq_sum_tails]
  exact tsum_le_tsum fun n => remaining_le ν P good (cell_tail a n).sup_eq_top

theorem profile_le_best : profile ν P ≤ bestMean ν P :=
  le_iInf fun _ => le_iInf fun good => profile_le_mean ν P good

/-- Taking the first success preserves every finite prefix of a cover. -/
theorem first_prefix (C : ℕ → Clopen B) (cov : σSup (fun i => (C i).elt) = ⊤) (n : ℕ) :
    partialSup (cells (Search.firstAnswer C cov)) n = partialSup (fun i => (C i).elt) n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [partialSup_succ, partialSup_succ, ih, cells, Search.firstAnswer_eq,
      Search.first, ← Search.seen_eq, sup_inf_right, (Search.seen C n).isCompl'.symm.sup_eq_top,
      inf_top_eq]

/-- Even with inconsistent choices of good lists, the prefix of
length m+1 contains a whole list of length at least ⌊m/4⌋+1. -/
def blocks (A : ℕ → ℕ → B) (i : ℕ) : B :=
  let p := 2 ^ Nat.log 2 (i+1)
  A (p-1) (i+1-p)

omit [SigmaFrame B] in
theorem blocks_eq (A : ℕ → ℕ → B) (k : ℕ) {j : ℕ} (lt : j < 2 ^ k) :
    blocks A (2 ^ k-1+j) = A (2 ^ k-1) j := by
  have pos : 0 < 2 ^ k := by positivity
  have log : Nat.log 2 (2 ^ k-1+j+1) = k :=
    Nat.log_eq_of_pow_le_of_lt_pow (by omega) (by rw [pow_succ]; omega)
  dsimp only [blocks]
  rw [log, show 2 ^ k-1+j+1-2 ^ k = j by omega]

theorem block_prefix (A : ℕ → ℕ → B) (m : ℕ) :
    ∃ n, m / 4 ≤ n ∧ partialSup (A n) (n+1) ≤ partialSup (blocks A) (m+1) := by
  let k := Nat.clog 2 (m/4+1)
  have lo : m/4+1 ≤ 2 ^ k := Nat.le_pow_clog (by decide) _
  have hi : 2 ^ k ≤ 2*(m/4)+1 := by
    by_cases eq : k = 0
    · rw [eq, pow_zero]; omega
    have gt : 1 < m/4 + 1 := by
      by_contra! le
      have zero : m/4 = 0 := by omega
      exact eq (by simp [k, zero])
    have h : 2 ^ (k-1) < m/4+1 := Nat.pow_pred_clog_lt_self 2 gt
    rw [show k = k-1+1 by omega, pow_succ]
    omega
  refine ⟨2 ^ k-1, by omega, ?_⟩
  apply Finset.sup_le
  intro j hj
  have lt : j < 2 ^ k := by have := Finset.mem_range.mp hj; omega
  rw [← blocks_eq A k lt]
  exact le_partialSup _ (by omega)

private theorem fourfold (r : ℕ → ℝ≥0∞) : (∑' m, r (m / 4)) ≤ 4 * ∑' n, r n := by
  have finite (k : ℕ) :
      ∑ m ∈ Finset.range (4*k), r (m / 4) = 4 * ∑ n ∈ Finset.range k, r n := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Nat.mul_succ, Finset.sum_range_add, ih, Finset.sum_range_succ r k, mul_add]
      congr 1
      have const (j : ℕ) (h : j ∈ Finset.range 4) : r ((4*k+j)/4) = r k := by
        rw [Nat.mul_add_div (by decide), Nat.div_eq_of_lt (Finset.mem_range.mp h), add_zero]
      rw [Finset.sum_congr rfl const, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      norm_num
  rw [ENNReal.tsum_eq_iSup_nat]
  refine iSup_le fun k => le_trans ?_ (le_trans (finite k).le
    (mul_le_mul_right (sum_le_tsum _) _))
  exact Finset.sum_le_sum_of_subset (Finset.range_mono (by omega))

variable {ν P}
  (faith : Random.IsFaithful ν) (bool : ComplementedLattice B)

include faith bool in
/-- Convert any summable decreasing bound for n+1 good alternatives
to a single zero-based label and a simultaneous bound on all its tails. -/
theorem label_of_lists {r : ℕ → ℝ≥0∞} (anti : Antitone r) (fin : ∑' n, r n ≠ ∞)
    (lists : ∀ n : ℕ, ∃ W : ℕ → B, (∀ i, W i ∈ P) ∧
      ∃ D, partialSup W (n+1) ⊔ D = ⊤ ∧ ν D ≤ r n) :
    ∃ a : Set ℕ →σ B, Sufficient P a ∧
      (∀ m : ℕ, ν (a (Set.Ioi m)) ≤ r (m/4)) ∧ Search.mean ν a ≤ 4 * ∑' n, r n := by
  choose A good D full cost using lists
  let W := blocks A
  have tail {m : ℕ} {K : B} (c : IsCompl (partialSup W (m+1)) K) : ν K ≤ r (m/4) := by
    obtain ⟨n, lo, le⟩ := block_prefix A m
    have cov : partialSup W (m+1) ⊔ D n = ⊤ := top_unique
      ((full n).ge.trans (sup_le_sup_right le (D n)))
    have sub := c.symm.inf_left_le_of_le_sup_right (a := ⊤)
      (show ⊤ ≤ D n ⊔ partialSup W (m+1) by rw [sup_comm, cov])
    rw [top_inf_eq] at sub
    exact (ν.mono sub).trans ((cost n).trans (anti lo))
  have cov : σSup W = ⊤ := by
    obtain ⟨K, c⟩ := bool.exists_isCompl (σSup W)
    have sub (i : ℕ) : ν K ≤ r (i/4) := by
      obtain ⟨L, d⟩ := bool.exists_isCompl (partialSup W (i+1))
      exact (ν.mono (d.Antitone c (partialSup_le_σSup W _))).trans (tail d)
    have zero : ν K = 0 := by
      by_contra ne
      obtain ⟨k, big⟩ := ENNReal.exists_nat_mul_gt ne
        (ne_top_of_le_ne_top (ENNReal.mul_ne_top (by norm_num) fin) (fourfold r))
      apply big.not_ge
      simpa using (Finset.sum_le_sum (fun i (_ : i ∈ Finset.range k) => sub i)).trans
        (sum_le_tsum _)
    have bot : K = ⊥ := (faith _ _ bot_le (ν.map_bot.trans zero.symm)).symm
    simpa [bot] using c.sup_eq_top
  choose K c using fun n => bool.exists_isCompl (W n)
  let C := fun i => (⟨W i, K i, c i⟩ : Clopen B)
  let a := Search.firstAnswer C cov
  have bound (m : ℕ) : ν (a (Set.Ioi m)) ≤ r (m/4) := by
    have comp := cell_tail a m
    rw [show partialSup (cells a) (m+1) = partialSup W (m+1) from first_prefix C cov _] at comp
    exact tail comp
  refine ⟨a, fun i => ?_, bound, ?_⟩
  · dsimp only [cells, a]
    rw [Search.firstAnswer_eq]
    exact P.lower (show Search.first C i ≤ W i from inf_le_left) (good _ _)
  rw [Search.mean_eq_sum_tails]
  exact (tsum_le_tsum bound).trans (fourfold r)

theorem bestMean_lt_iff (x : ℝ≥0∞) :
    bestMean ν P < x ↔ ∃ a, Sufficient P a ∧ Search.mean ν a < x := by
  simp only [bestMean, iInf_lt_iff, exists_prop]

include faith bool in
theorem best_le_four_profile (P : LowerSet B) :
    bestMean ν P ≤ 4 * profile ν P := by
  by_cases inf : profile ν P = ∞
  · simp [inf]
  apply ENNReal.le_of_forall_pos_le_add
  intro ε pos _
  let d : ℝ≥0∞ := ε / (8 : ℝ≥0∞)
  have small : d ≠ ∞ := ENNReal.div_ne_top ENNReal.coe_ne_top (by norm_num)
  have nz : 0 < d := ENNReal.div_pos (ENNReal.coe_pos.mpr pos).ne' (by norm_num)
  let r := fun n : ℕ => remaining ν P (n+1) + d * (2⁻¹ : ℝ≥0∞)^n
  have anti : Antitone r := by
    intro i j le
    exact add_le_add (remaining_anti ν P (Nat.succ_le_succ le))
      (mul_le_mul_right (pow_le_pow_of_le_one bot_le (by norm_num) le) d)
  have total : ∑' n, r n = profile ν P + d * 2 := by
    unfold r
    rw [tsum_add, ENNReal.tsum_mul_left, ENNReal.tsum_geometric_two]
    rfl
  have fin : ∑' n, r n ≠ ∞ := by
    rw [total]
    exact ENNReal.add_ne_top.mpr ⟨inf, ENNReal.mul_ne_top small (by norm_num)⟩
  have near (n : ℕ) : remaining ν P (n+1) < r n := by
    have h := ne_top_of_le_ne_top inf (le_tsum (fun k => remaining ν P (k+1)) n)
    exact ENNReal.lt_add_right h (mul_ne_zero nz.ne' (pow_ne_zero _ (by norm_num)))
  obtain ⟨a, good, _, bound⟩ := label_of_lists (P := P) faith bool anti fin (fun n => by
    obtain ⟨W, ok, D, cov, cost⟩ := (remaining_lt_iff ν P _ _).mp (near n)
    exact ⟨W, ok, D, cov, cost.le⟩)
  have eq : 4 * (d * 2) = ε := by
    rw [show 4 * (d * 2) = 8 * d by ring]
    exact ENNReal.mul_div_cancel (by norm_num) (by norm_num)
  rw [total, mul_add, eq] at bound
  exact (iInf_le_of_le a (iInf_le _ good) : bestMean ν P ≤ Search.mean ν a).trans bound

include faith bool in
theorem finite_mean_iff (P : LowerSet B) :
    (∃ a, Sufficient P a ∧ Search.mean ν a < ∞) ↔ profile ν P < ∞ := by
  rw [← bestMean_lt_iff]
  exact ⟨fun h => (profile_le_best ν P).trans_lt h,
    fun h => (best_le_four_profile faith bool P).trans_lt
      (lt_top_iff_ne_top.mpr (ENNReal.mul_ne_top (by norm_num) h.ne))⟩

include faith bool in
theorem bestMean_zero_iff (P : LowerSet B) :
    bestMean ν P = 0 ↔ remaining ν P 1 = 0 := by
  constructor
  · intro e
    exact bot_unique ((le_tsum (fun k => remaining ν P (k+1)) 0).trans
      ((profile_le_best ν P).trans e.le))
  intro e
  have z : profile ν P = 0 := tsum_eq_zero_iff.mpr fun n =>
    bot_unique ((remaining_anti ν P (Nat.succ_pos n)).trans e.le)
  exact bot_unique ((best_le_four_profile faith bool P).trans (by rw [z, mul_zero]; rfl))

include faith in
theorem attained_zero_iff (P : LowerSet B) :
    (∃ a, Sufficient P a ∧ Search.mean ν a = 0) ↔ ⊤ ∈ P := by
  constructor
  · rintro ⟨a, good, z⟩
    rw [Search.mean_eq_sum_tails, tsum_eq_zero_iff] at z
    have bot : a (Set.Ioi 0) = ⊥ := (faith _ _ bot_le (ν.map_bot.trans (z 0).symm)).symm
    have full := (cell_tail a 0).sup_eq_top
    rw [bot, sup_bot_eq, partialSup_succ, partialSup_zero, sup_bot_eq] at full
    exact full ▸ good 0
  intro full
  let C := fun _ : ℕ => (⊤ : Clopen B)
  have cov : σSup (fun i => (C i).elt) = ⊤ := σSup_const _
  refine ⟨Search.firstAnswer C cov, fun _ => P.lower le_top full, ?_⟩
  rw [Search.mean_eq_sum_tails, tsum_eq_zero_iff]
  intro n
  rw [Search.firstAnswer_tail C cov (monotone_const)]
  exact ν.map_bot

include faith bool in
theorem cheap_iff (P : LowerSet B) :
    (∀ ε : ℝ≥0∞, 0 < ε → ∃ a, Sufficient P a ∧ Search.mean ν a < ε) ↔
      ∀ ε : ℝ≥0∞, 0 < ε → ∃ A ∈ P, ∃ D, A ⊔ D = ⊤ ∧ ν D < ε := by
  have eq (b : ℝ≥0∞) : (∀ ε : ℝ≥0∞, 0 < ε → b < ε) ↔ b = 0 := by
    refine ⟨fun h => ?_, fun e ε pos => e.symm ▸ pos⟩
    by_contra nz
    exact (h b (pos_iff_ne_zero.mpr nz)).false
  simp_rw [← bestMean_lt_iff]
  rw [eq, bestMean_zero_iff faith bool, ← eq]
  refine forall_congr' fun ε => forall_congr' fun _ => ?_
  rw [remaining_lt_iff]
  simp only [partialSup_succ, partialSup_zero, sup_bot_eq]
  exact ⟨fun ⟨W, good, h⟩ => ⟨W 0, good 0, h⟩,
    fun ⟨A, good, h⟩ => ⟨fun _ => A, fun _ => good, h⟩⟩

include faith bool in
/-- For tasks closed under finite unions, feasibility alone suffices
for arbitrarily small mean. -/
theorem cheap_of_union [IsFiniteValuation ν] (add : ∀ A ∈ P, ∀ D ∈ P, D ⊔ A ∈ P)
    (ok : Solves (P : Set B) Set.univ) :
    bestMean ν P = 0 := by
  obtain ⟨W, cov, good⟩ := ok
  rw [bestMean_zero_iff faith bool]
  by_contra nz
  have near : ν ⊤ < (⨆ i, ν (partialSup W i)) + remaining ν P 1 := by
    rw [← ν.σcontinuous (partialSup_mono W), ← σSup_eq_σSup_partialSup, cov]
    exact ENNReal.lt_add_right (ν.measure_ne_top _) nz
  rw [ENNReal.iSup_add, lt_iSup_iff] at near
  obtain ⟨n, lt⟩ := near
  have mem (i) : partialSup W i ∈ P := by
    induction i with
    | zero => rw [partialSup_zero]; exact P.lower bot_le (good 0).2
    | succ i ih => rw [partialSup_succ]; exact add _ ih _ (good i).2
  obtain ⟨D, c⟩ := bool.exists_isCompl (partialSup W n)
  have low : remaining ν P 1 ≤ ν D := remaining_le ν P (fun _ => mem n)
    (by rw [partialSup_succ, partialSup_zero, sup_bot_eq, c.sup_eq_top])
  have pair := ν.map_sup_of_Disjoint c.disjoint
  rw [c.sup_eq_top] at pair
  exact lt.not_ge ((add_le_add le_rfl low).trans pair.ge)

end
end LocaleLean.Integration.EventTask
