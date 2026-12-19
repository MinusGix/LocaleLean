/-
Copyright (c) 2026 LocaleLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LocaleLean contributors
-/
import LocaleLean.Integration.RandomCantorPoint

/-! # The parity of the first heads

Tosses are numbered from one. After n tails, a head occurs on toss n + 1.
The two parity events miss exactly the all-tails sequence. On the random
quotient they are complementary, even though neither can be decided by any
finite observation around all tails.
-/

namespace CantorSpace
open LocaleLean.Integration TopologicalSpace SigmaCompleteLattice
open scoped ENNReal

/-- Exactly n initial tails followed by a head. -/
def firstHeads (n : ℕ) : Clopen (Opens (ℕ → Bool)) :=
  cylinder (Finset.range (n + 1)) (fun i => decide (i = n))

theorem mem_firstHeads {n : ℕ} {x : ℕ → Bool} :
    x ∈ (firstHeads n).elt ↔ x n = true ∧ ∀ i < n, x i = false := by
  simp only [firstHeads, mem_cylinder, Finset.mem_range]
  constructor
  · intro h
    exact ⟨by simpa using h n (by omega), fun i hi => by simpa [hi.ne] using h i (by omega)⟩
  · rintro ⟨hn, ht⟩ i hi
    by_cases h : i = n
    · simp [h, hn]
    · simp [h, ht i (by omega)]

theorem firstHeads_probability (n : ℕ) :
    cantorValuation (firstHeads n).elt = (2⁻¹ : ℝ≥0∞) ^ (n + 1) := by
  rw [firstHeads, cylinder_probability, Finset.card_range]

theorem firstHeads_disjoint {m n : ℕ} (h : m ≠ n) :
    Disjoint (firstHeads m).elt (firstHeads n).elt := by
  apply disjoint_iff.mpr
  apply eq_bot_iff.mpr
  intro x hx
  obtain ⟨hm, tm⟩ := mem_firstHeads.mp hx.1
  obtain ⟨hn, tn⟩ := mem_firstHeads.mp hx.2
  rcases lt_or_gt_of_ne h with hl | hl
  · exact absurd (hm.symm.trans (tn m hl)) (by decide)
  · exact absurd (hn.symm.trans (tm n hl)) (by decide)

/-- First head after an even number of tails. -/
noncomputable def oddHeads : Opens (ℕ → Bool) := σSup fun k => (firstHeads (2 * k)).elt

/-- First head after an odd number of tails. -/
noncomputable def evenHeads : Opens (ℕ → Bool) := σSup fun k => (firstHeads (2 * k + 1)).elt

theorem parity_disjoint : Disjoint oddHeads evenHeads := by
  change Disjoint (⨆ k, (firstHeads (2 * k)).elt) (⨆ k, (firstHeads (2 * k + 1)).elt)
  exact disjoint_iSup_iff.mpr fun j =>
    iSup_disjoint_iff.mpr fun i => firstHeads_disjoint (by omega)

theorem parity_cover : oddHeads ⊔ evenHeads = openCompl (fun _ : ℕ => false) := by
  classical
  change (⨆ k, (firstHeads (2 * k)).elt) ⊔ (⨆ k, (firstHeads (2 * k + 1)).elt) = _
  apply SetLike.ext
  intro x
  change (_ ∨ _) ↔ x ≠ (fun _ => false)
  rw [Opens.coe_iSup, Opens.coe_iSup, Set.mem_iUnion, Set.mem_iUnion, Function.ne_iff]
  simp only [ne_eq, Bool.not_eq_false]
  constructor
  · rintro (⟨k, h⟩ | ⟨k, h⟩) <;> exact ⟨_, (mem_firstHeads.mp h).1⟩
  · intro h
    have hx : x ∈ (firstHeads (Nat.find h)).elt :=
      mem_firstHeads.mpr ⟨Nat.find_spec h, fun i hi =>
        Bool.eq_false_iff.mpr (Nat.find_min h hi)⟩
    by_cases he : Nat.find h % 2 = 0
    · exact .inl ⟨Nat.find h / 2, by rwa [show 2 * (Nat.find h / 2) = Nat.find h by omega]⟩
    · exact .inr ⟨Nat.find h / 2, by rwa [show 2 * (Nat.find h / 2) + 1 = Nat.find h by omega]⟩

/-- The missing singleton vanishes on the quotient. -/
noncomputable def randomOddHeads : Clopen RandomOpens where
  elt := randomMap oddHeads
  compl := randomMap evenHeads
  isCompl' := ⟨disjoint_iff.mpr (by rw [← randomMap.map_inf, parity_disjoint.eq_bot,
    randomMap.map_bot]), codisjoint_iff.mpr (by rw [← randomMap.map_sup, parity_cover,
    randomMap_openCompl])⟩

theorem randomOddHeads_probability :
    randomValuation randomOddHeads.elt = ENNReal.ofReal (2 / 3) := by
  apply (ENNReal.toReal_eq_toReal_iff' (SigmaValuation.measure_ne_top randomValuation _)
    ENNReal.ofReal_ne_top).mp
  change (cantorValuation oddHeads).toReal = _
  unfold oddHeads
  rw [cantorValuation.countably_additive (fun i j h => firstHeads_disjoint (by omega))]
  simp_rw [firstHeads_probability, pow_succ, pow_mul]
  rw [ENNReal.tsum_mul_right, ENNReal.tsum_geometric]
  have h : (2⁻¹ : ℝ≥0∞) ^ 2 ≤ 1 :=
    pow_le_one₀ bot_le (ENNReal.inv_le_one.mpr (by norm_num))
  rw [ENNReal.toReal_mul, ENNReal.toReal_inv, ENNReal.toReal_sub_of_le h ENNReal.one_ne_top,
    ENNReal.toReal_ofReal (by norm_num)]
  norm_num

/-- The signed simple expectation is intrinsic to the quotient. -/
theorem randomOddHeads_expectation :
    signedSimpleIntegral randomValuation randomOddHeads.χ (IsSimple.char _).integrable =
      (2 / 3 : ℝ) := by
  rw [signedSimpleIntegral_eq_nonneg _ _ (IsNonnegSimple.char _), simpleIntegral_char,
    randomOddHeads_probability, ENNReal.toReal_ofReal (by norm_num)]

/-- Every neighbourhood of all tails contains every sufficiently late first-head cylinder. -/
theorem eventually_firstHeads_le (U : Opens (ℕ → Bool)) (h : (fun _ => false) ∈ U) :
    ∃ N : ℕ, ∀ n ≥ N, (firstHeads n).elt ≤ U := by
  obtain ⟨s, u, hu, hs⟩ := isOpen_pi_iff.mp U.isOpen _ h
  refine ⟨s.sup id + 1, fun n hn x hx => hs ?_⟩
  intro i hi
  have hi' : i ≤ s.sup id := Finset.le_sup (f := id) hi
  rw [(mem_firstHeads.mp hx).2 i (by omega)]
  exact (hu i hi).2

private theorem late_head_contradiction (U V : Opens (ℕ → Bool))
    (hu : (fun _ => false) ∈ U) (hd : Disjoint (randomMap U) (randomMap V))
    (offset : ℕ) (hv : ∀ k : ℕ, (firstHeads (2 * k + offset)).elt ≤ V) : False := by
  obtain ⟨N, hN⟩ := eventually_firstHeads_le U hu
  let n := 2 * N + offset
  have hz : randomMap (firstHeads n).elt = ⊥ :=
    hd (SigmaFrameHomClass.monotone randomMap (hN n (by unfold n; omega)))
       (SigmaFrameHomClass.monotone randomMap (hv N)) |>.antisymm bot_le
  have he := congrArg randomValuation hz
  rw [randomValuation_map, randomValuation.map_bot, firstHeads_probability] at he
  exact (pow_ne_zero _ (ENNReal.inv_ne_zero.mpr (by simp))) he

/-- A new clopen on the quotient. No clopen of the original Cantor space maps to it. -/
theorem randomOddHeads_no_lift (S : Clopen (Opens (ℕ → Bool))) :
    S.map randomMap ≠ randomOddHeads := by
  intro he
  have ht : (fun _ : ℕ => false) ∈ S.elt ⊔ S.compl := by
    rw [S.isCompl'.codisjoint.eq_top]
    trivial
  have hd := (S.map randomMap).isCompl'.disjoint
  rcases (show (fun _ : ℕ => false) ∈ S.elt ∨ (fun _ : ℕ => false) ∈ S.compl from ht) with h | h
  · rw [show (S.map randomMap).compl = randomMap evenHeads from congrArg Clopen.compl he] at hd
    exact late_head_contradiction S.elt evenHeads h hd 1
      (le_σSup (fun k => (firstHeads (2 * k + 1)).elt))
  · rw [show (S.map randomMap).elt = randomMap oddHeads from congrArg Clopen.elt he] at hd
    exact late_head_contradiction S.compl oddHeads h hd.symm 0
      (le_σSup (fun k => (firstHeads (2 * k)).elt))

end CantorSpace
