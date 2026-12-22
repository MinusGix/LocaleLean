/-
Copyright (c) 2026 LocaleLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LocaleLean contributors
-/
import Mathlib.Topology.UnitInterval
import Mathlib.Topology.Algebra.InfiniteSum.ENNReal
import Mathlib.Data.List.Induction
import Mathlib.Analysis.SpecificLimits.Basic

/-! # Traders against a yes-or-no market

Each round a price in `[0, 1]` is posted, traders bet having seen it, and then the
answer is revealed. A trader is any causal rule that never goes into debt. A set of
histories is *caught* when one trader becomes infinitely rich on all of it.

A single history is caught exactly when the prices of what happened multiply to zero
(`caught_singleton_iff`).
-/

open unitInterval ENNReal Finset

namespace Game

/-- A posted price and the answer. -/
abbrev Round := I × Bool

/-- A complete run of the market. -/
abbrev History := ℕ → Round

/-- What a price of `p` for `true` charges for the answer `y`. -/
noncomputable def chance (p : I) (y : Bool) : ℝ≥0∞ :=
  if y then .ofReal p else .ofReal (1 - p)

theorem chance_add (p : I) : chance p true + chance p false = 1 := by
  simp only [chance, ite_true, Bool.false_eq_true, ite_false]
  rw [← ENNReal.ofReal_add p.2.1 (sub_nonneg.mpr p.2.2)]
  simp

theorem chance_le_one (p : I) (y : Bool) : chance p y ≤ 1 := by
  rw [← chance_add p]
  cases y
  · exact le_add_self
  · exact le_self_add

theorem chance_ne_top (p : I) (y : Bool) : chance p y ≠ ∞ :=
  ne_top_of_le_ne_top one_ne_top (chance_le_one p y)

/-- The first `n` rounds. -/
def past (π : History) (n : ℕ) : List Round := (List.range n).map π

@[simp] theorem past_zero (π : History) : past π 0 = [] := rfl

theorem past_succ (π : History) (n : ℕ) : past π (n + 1) = past π n ++ [π n] := by
  simp [past, List.range_succ]

@[simp] theorem length_past (π : History) (n : ℕ) : (past π n).length = n := by simp [past]

theorem past_congr {π ρ : History} {n : ℕ} : past π n = past ρ n ↔ ∀ i < n, π i = ρ i := by
  simp [past]

/-- A trader's money after each finite history. Buying and selling at the posted price keeps
the average unchanged, and money may be thrown away. Infinitely many units may be bought at a
price of zero. See `caught_iff_bettors` for traders holding real amounts. -/
structure Trader where
  money : List Round → ℝ≥0∞
  start : money [] ≤ 1
  fair (h : List Round) (p : I) :
    chance p true * money (h ++ [(p, true)]) + chance p false * money (h ++ [(p, false)]) ≤
      money h

/-- One trader has unbounded money on every history of `E`. -/
def Caught (E : Set History) : Prop :=
  ∃ T : Trader, ∀ π ∈ E, ⨆ n, T.money (past π n) = ∞

theorem Caught.mono {E F : Set History} (h : Caught F) (le : E ⊆ F) : Caught E :=
  h.imp fun _ ht π hπ => ht π (le hπ)

theorem weights : ∑' i : ℕ, (2⁻¹ : ℝ≥0∞) ^ (i + 1) = 1 := by
  simp_rw [pow_succ, ENNReal.tsum_mul_right, ENNReal.tsum_geometric, ENNReal.one_sub_inv_two,
    inv_inv]
  exact ENNReal.mul_inv_cancel two_ne_zero ofNat_ne_top

/-- Split the money among countably many traders. -/
noncomputable def pool (T : ℕ → Trader) : Trader where
  money h := ∑' i, 2⁻¹ ^ (i + 1) * (T i).money h
  start := (tsum_le_tsum fun i => mul_le_of_le_one_right' (T i).start).trans weights.le
  fair h p := by
    rw [← ENNReal.tsum_mul_left, ← ENNReal.tsum_mul_left, ← tsum_add]
    refine tsum_le_tsum fun i => ?_
    calc _ = 2⁻¹ ^ (i + 1) * (chance p true * (T i).money (h ++ [(p, true)]) +
          chance p false * (T i).money (h ++ [(p, false)])) := by ring
      _ ≤ _ := by gcongr; exact (T i).fair h p

theorem le_pool (T : ℕ → Trader) (i : ℕ) (h : List Round) :
    2⁻¹ ^ (i + 1) * (T i).money h ≤ (pool T).money h :=
  le_tsum (fun i => 2⁻¹ ^ (i + 1) * (T i).money h) i

theorem half_pow_ne_zero (n : ℕ) : (2⁻¹ : ℝ≥0∞) ^ n ≠ 0 := by simp

theorem Caught.iUnion {E : ℕ → Set History} (h : ∀ i, Caught (E i)) : Caught (⋃ i, E i) := by
  choose T hT using h
  refine ⟨pool T, fun π hπ => ?_⟩
  obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hπ
  refine top_unique ?_
  calc ∞ = 2⁻¹ ^ (i + 1) * ⨆ n, (T i).money (past π n) := by
        rw [hT i π hi, ENNReal.mul_top (half_pow_ne_zero _)]
    _ = ⨆ n, 2⁻¹ ^ (i + 1) * (T i).money (past π n) := ENNReal.mul_iSup ..
    _ ≤ _ := iSup_mono fun n => le_pool T i _

theorem Caught.union {E F : Set History} (h : Caught E) (k : Caught F) : Caught (E ∪ F) := by
  refine (Caught.iUnion (E := fun i => if i = 0 then E else F) fun i => ?_).mono ?_
  · split
    exacts [h, k]
  · rintro π (hπ | hπ)
    exacts [Set.mem_iUnion.mpr ⟨0, hπ⟩, Set.mem_iUnion.mpr ⟨1, hπ⟩]

/-- It suffices to reach each finite level, with a trader that may depend on the level. -/
theorem caught_of_levels {E : Set History}
    (h : ∀ M : ℕ, ∃ T : Trader, ∀ π ∈ E, ∃ n, (M : ℝ≥0∞) ≤ T.money (past π n)) : Caught E := by
  choose T hT using fun i : ℕ => h (4 ^ (i + 1))
  refine ⟨pool T, fun π hπ => top_unique ?_⟩
  refine ENNReal.le_of_forall_nnreal_lt fun r _ => ?_
  obtain ⟨i, hi⟩ := exists_nat_ge r
  obtain ⟨n, hn⟩ := hT i π hπ
  refine le_iSup_of_le n (le_trans ?_ (le_pool T i _))
  calc (r : ℝ≥0∞) ≤ (i : ℕ) := by exact_mod_cast hi
    _ ≤ (2 ^ (i + 1) : ℕ) := by exact_mod_cast (Nat.lt_two_pow_self.le.trans
        (Nat.pow_le_pow_right two_pos i.le_succ))
    _ = 2⁻¹ ^ (i + 1) * ((4 ^ (i + 1) : ℕ) : ℝ≥0∞) := by
        push_cast
        rw [← mul_pow]
        congr 1
        rw [show (4 : ℝ≥0∞) = 2 * 2 by norm_num, ← mul_assoc,
          ENNReal.inv_mul_cancel two_ne_zero ofNat_ne_top, one_mul]
    _ ≤ _ := by gcongr

/-! ### Surprise and points -/

/-- The product of the prices charged for what happened. -/
noncomputable def luck (h : List Round) : ℝ≥0∞ := (h.map fun r => chance r.1 r.2).prod

@[simp] theorem luck_nil : luck [] = 1 := rfl

@[simp] theorem luck_snoc (h : List Round) (r : Round) :
    luck (h ++ [r]) = luck h * chance r.1 r.2 := by
  simp [luck]

theorem luck_ne_top (h : List Round) : luck h ≠ ∞ := by
  induction h using List.reverseRecOn with
  | nil => simp
  | append_singleton h r ih => rw [luck_snoc]; exact ENNReal.mul_ne_top ih (chance_ne_top _ _)

/-- Total surprise is infinite when the prices of what happened multiply to zero. -/
def Surprising (π : History) : Prop := ⨅ n, luck (past π n) = 0

theorem Trader.money_mul_luck (T : Trader) (h : List Round) : T.money h * luck h ≤ 1 := by
  induction h using List.reverseRecOn with
  | nil => simpa using T.start
  | append_singleton h r ih =>
    rw [luck_snoc]
    calc _ = (chance r.1 r.2 * T.money (h ++ [r])) * luck h := by ring
      _ ≤ T.money h * luck h := by
        gcongr
        obtain ⟨p, y⟩ := r
        refine le_trans ?_ (T.fair h p)
        cases y
        · exact le_add_self
        · exact le_self_add
      _ ≤ 1 := ih

/-- Nobody becomes infinitely rich on a history of finite surprise. -/
theorem Caught.surprising {E : Set History} (h : Caught E) {π : History} (hπ : π ∈ E) :
    Surprising π := by
  obtain ⟨T, hT⟩ := h
  by_contra pos
  have bound (n) : T.money (past π n) ≤ (⨅ n, luck (past π n))⁻¹ := by
    rw [ENNReal.le_inv_iff_mul_le]
    exact (mul_le_mul_right (iInf_le _ n) _).trans (T.money_mul_luck _)
  exact ENNReal.inv_ne_top.mpr pos (top_unique (hT π hπ ▸ iSup_le bound))

/-- Bet everything, every day, on a fixed sequence of answers. -/
noncomputable def knower (ω : ℕ → Bool) : Trader where
  money h := if h.map Prod.snd = (List.range h.length).map ω then (luck h)⁻¹ else 0
  start := by simp
  fair h p := by
    have step (y : Bool) : (h ++ [(p, y)]).map Prod.snd =
        (List.range (h ++ [(p, y)]).length).map ω ↔
        h.map Prod.snd = (List.range h.length).map ω ∧ y = ω h.length := by
      simp [List.range_succ]
    have pay (y : Bool) : chance p y * (luck (h ++ [(p, y)]))⁻¹ ≤ (luck h)⁻¹ := by
      rw [luck_snoc, ENNReal.mul_inv (.inr (chance_ne_top _ _)) (.inl (luck_ne_top _))]
      calc _ = (luck h)⁻¹ * (chance p y * (chance p y)⁻¹) := by ring
        _ ≤ (luck h)⁻¹ := mul_le_of_le_one_right' (ENNReal.mul_inv_le_one _)
    simp only [step]
    by_cases good : h.map Prod.snd = (List.range h.length).map ω
    · cases e : ω h.length
      · simpa [good, e] using pay false
      · simpa [good, e] using pay true
    · simp [good]

/-- Someone who knows the answers catches every surprising history with those answers. -/
theorem caught_of_answers (ω : ℕ → Bool) : Caught {π | (∀ n, (π n).2 = ω n) ∧ Surprising π} := by
  refine ⟨knower ω, fun π ⟨ans, sur⟩ => ?_⟩
  have m (n) : (knower ω).money (past π n) = (luck (past π n))⁻¹ := by
    have : (past π n).map Prod.snd = (List.range (past π n).length).map ω := by
      simp [past, ans]
    exact ite_eq_left_of_eq_true _ _ (eq_true this)
  simp_rw [m]
  rw [← ENNReal.inv_iInf, sur, ENNReal.inv_zero]

/-- **The points.** One history is caught exactly when its surprise is infinite. -/
theorem caught_singleton_iff (π : History) : Caught {π} ↔ Surprising π :=
  ⟨fun h => h.surprising rfl, fun h => (caught_of_answers fun n => (π n).2).mono
    (Set.singleton_subset_iff.mpr ⟨fun _ => rfl, h⟩)⟩

/-! ### Stopping, and traders with real money -/

/-- The money has reached `M` at some earlier time. -/
def Trader.Reached (T : Trader) (M : ℝ≥0∞) (h : List Round) : Prop :=
  ∃ g, g <+: h ∧ M ≤ T.money g

theorem Trader.reached_snoc {T : Trader} {M : ℝ≥0∞} {h : List Round} {r : Round} :
    T.Reached M (h ++ [r]) ↔ T.Reached M h ∨ M ≤ T.money (h ++ [r]) := by
  simp only [Reached, List.prefix_concat_iff, or_and_right, exists_or, exists_eq_left]
  exact or_comm

open scoped Classical in
/-- Stop as soon as the money reaches `M`, and keep exactly `M`. -/
noncomputable def Trader.stop (T : Trader) (M : ℝ≥0∞) : Trader where
  money h := if T.Reached M h then M else T.money h
  start := by
    split
    · next h =>
      obtain ⟨g, hg, le⟩ := h
      rw [List.prefix_nil.mp hg] at le
      exact le.trans T.start
    · exact T.start
  fair h p := by
    by_cases r : T.Reached M h
    · simp only [reached_snoc, r, true_or, ite_true]
      rw [← add_mul, chance_add, one_mul]
    · simp only [reached_snoc, r, false_or, ite_false]
      refine le_trans ?_ (T.fair h p)
      gcongr <;> split <;> first | assumption | rfl

theorem Trader.stop_of_reached {T : Trader} {M : ℝ≥0∞} {h : List Round} (r : T.Reached M h) :
    (T.stop M).money h = M := by
  simp only [stop, r, ite_true]

theorem Trader.stop_le (T : Trader) (M : ℝ≥0∞) (h : List Round) : (T.stop M).money h ≤ M := by
  unfold stop
  dsimp only
  split
  · rfl
  · next r => exact (not_le.mp fun le => r ⟨h, List.prefix_rfl, le⟩).le

/-- A bettor holds a real amount of money, chooses a real stake after seeing the price, and is
never in debt. -/
structure Bettor where
  stake : List Round → I → ℝ
  wealth : List Round → ℝ
  start : wealth [] = 1
  step (h : List Round) (p : I) (y : Bool) :
    wealth (h ++ [(p, y)]) = wealth h + stake h p * ((if y then 1 else 0) - p)
  solvent (h : List Round) : 0 ≤ wealth h

noncomputable def Bettor.trader (B : Bettor) : Trader where
  money h := .ofReal (B.wealth h)
  start := by simp [B.start]
  fair h p := by
    simp only [chance, ite_true, Bool.false_eq_true, ite_false]
    rw [← ENNReal.ofReal_mul p.2.1, ← ENNReal.ofReal_mul (sub_nonneg.mpr p.2.2),
      ← ENNReal.ofReal_add (mul_nonneg p.2.1 (B.solvent _))
        (mul_nonneg (sub_nonneg.mpr p.2.2) (B.solvent _)), B.step, B.step]
    apply ENNReal.ofReal_le_ofReal
    simp only [ite_true, Bool.false_eq_true, ite_false]
    linarith

/-- A trader with bounded money is matched by a bettor. -/
theorem Trader.exists_bettor (T : Trader) (fin : ∀ h, T.money h ≠ ∞) :
    ∃ B : Bettor, ∀ h, (T.money h).toReal ≤ B.wealth h := by
  let stake (h : List Round) (p : I) : ℝ :=
    (T.money (h ++ [(p, true)])).toReal - (T.money (h ++ [(p, false)])).toReal
  let wealth (h : List Round) : ℝ := h.reverseRecOn 1 fun h r w =>
    w + stake h r.1 * ((if r.2 then 1 else 0) - r.1)
  have step (h : List Round) (p : I) (y : Bool) :
      wealth (h ++ [(p, y)]) = wealth h + stake h p * ((if y then 1 else 0) - p) :=
    List.reverseRecOn_concat ..
  have le (h) : (T.money h).toReal ≤ wealth h := by
    induction h using List.reverseRecOn with
    | nil =>
      have : wealth [] = 1 := List.reverseRecOn_nil ..
      rw [this]
      exact ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using T.start)
    | append_singleton h r ih =>
      obtain ⟨p, y⟩ := r
      have f := ENNReal.toReal_mono (fin h) (T.fair h p)
      rw [ENNReal.toReal_add (ENNReal.mul_ne_top (chance_ne_top _ _) (fin _))
        (ENNReal.mul_ne_top (chance_ne_top _ _) (fin _)), ENNReal.toReal_mul,
        ENNReal.toReal_mul] at f
      simp only [chance, ite_true, Bool.false_eq_true, ite_false, ENNReal.toReal_ofReal p.2.1,
        ENNReal.toReal_ofReal (sub_nonneg.mpr p.2.2)] at f
      rw [step]
      cases y <;> simp only [stake, ite_true, Bool.false_eq_true, ite_false] <;> linarith
  exact ⟨⟨stake, wealth, List.reverseRecOn_nil .., step,
    fun h => ENNReal.toReal_nonneg.trans (le h)⟩, le⟩

/-- **Traders with real money.** A set is caught exactly when, for every target, some bettor
starting with one unit and never in debt reaches the target on all of the set.

The bettor may depend on the target. One bettor is not always enough: if an event priced at
zero happens and nothing is ever uncertain again, each bettor's gain is finite. -/
theorem caught_iff_bettors {E : Set History} :
    Caught E ↔ ∀ M : ℕ, ∃ B : Bettor, ∀ π ∈ E, ∃ n, (M : ℝ) ≤ B.wealth (past π n) := by
  constructor
  · rintro ⟨T, hT⟩ M
    have fin (h) : (T.stop M).money h ≠ ∞ := ne_top_of_le_ne_top (natCast_ne_top M) (T.stop_le M h)
    obtain ⟨B, hB⟩ := (T.stop M).exists_bettor fin
    refine ⟨B, fun π hπ => ?_⟩
    obtain ⟨n, hn⟩ := lt_iSup_iff.mp (hT π hπ ▸ natCast_lt_top M)
    refine ⟨n, le_trans ?_ (hB _)⟩
    rw [Trader.stop_of_reached ⟨_, List.prefix_rfl, hn.le⟩, ENNReal.toReal_natCast]
  · refine fun h => caught_of_levels fun M => ?_
    obtain ⟨B, hB⟩ := h M
    refine ⟨B.trader, fun π hπ => ?_⟩
    obtain ⟨n, hn⟩ := hB π hπ
    exact ⟨n, by rw [← ENNReal.ofReal_natCast]; exact ENNReal.ofReal_le_ofReal hn⟩

end Game
