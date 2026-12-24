/-
Copyright (c) 2026 LocaleLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LocaleLean contributors
-/
import LocaleLean.Universal.Price

/-! # When is a prior malign, up to a tolerance?

A universal prior is a mixture of programs (`prior_isMixture`). Let `S` be any set of programs, to
be thought of as those that run simulated worlds, and let `D ⊆ S` be those that defect at the moment
after the history `x`. All other programs give the *honest* odds. The theorems do not ask how the
sets are chosen. Which programs run agents, and which of these defect, is an assumption that has to
come from elsewhere.

The *share* of `D` is its part of the mass of `x`. Let `A` be the price in bits of all programs of
`S` together, `H` that of all the others together, both for this history, and let `d` be the part of
`S` that defects.

* `odds_eq`: the prediction is the average of the odds of `D` and of the other programs, weighted by
  the share.
* `share_le_fraction`: the share is at most `d`, however cheap the simulated worlds are. So if at
  most half of them defect, the defectors never have a majority.
* `tolerance_iff`, `le_share_of_price`: for `ε < d` the share is at least `ε` iff
  `H - A ≥ -log₂ (d / ε - 1)`. For small `ε` the right side is negative, and simulated worlds may be
  more expensive than honest programs.
* `not_malign`, `malign`: **the tolerance theorem.** If `H - A` is less than this bound, no odds are
  moved by `ε` or more, whatever the defectors do. If it is not less and the defectors agree on a
  goal, the goal has probability at least `ε`, however unlikely the honest programs think it is.
* `hijacker_share`: the attacker of `Hijack.lean`, with program number `c`, has the share
  `2 ^ (-(c + 1))` in Solomonoff's prior at every first moment of its trigger.
-/

open Encodable Denumerable
open Nat.Partrec (Code)

namespace Universal
open Semimeasure

/-- `M` is the mixture of the predictors `P i` with weights `w i`. -/
structure IsMixture {ι : Type*} (M : Semimeasure) (w : ι → ℝ) (P : ι → Semimeasure) : Prop where
  nonneg (i : ι) : 0 ≤ w i
  hasSum (x : List Bool) : HasSum (fun i => w i * (P i).mass x) (M.mass x)

section Mixture
variable {ι : Type*} {M : Semimeasure} {w : ι → ℝ} {P : ι → Semimeasure}

/-- The mass that the programs in `I` contribute to the word `x`. -/
noncomputable def part (w : ι → ℝ) (P : ι → Semimeasure) (I : Set ι) (x : List Bool) : ℝ :=
  ∑' i, I.indicator (fun i => w i * (P i).mass x) i

/-- The part of the mass of `x` that comes from the programs in `I`. -/
noncomputable def share (w : ι → ℝ) (P : ι → Semimeasure) (I : Set ι) (x : List Bool) : ℝ :=
  part w P I x / (part w P I x + part w P Iᶜ x)

/-- The odds given by the programs in `I`. -/
noncomputable def partOdds (w : ι → ℝ) (P : ι → Semimeasure) (I : Set ι) (x : List Bool)
    (b : Bool) : ℝ :=
  part w P I (x ++ [b]) / part w P I x

/-- The price in bits of all programs in `I` together, for the history `x`. -/
noncomputable def partPrice (w : ι → ℝ) (P : ι → Semimeasure) (I : Set ι) (x : List Bool) : ℝ :=
  -Real.logb 2 (part w P I x)

namespace IsMixture
variable (h : IsMixture M w P)
include h

theorem term_nonneg (i : ι) (x : List Bool) : 0 ≤ w i * (P i).mass x :=
  mul_nonneg (h.nonneg i) ((P i).nonneg x)

theorem summable (I : Set ι) (x : List Bool) :
    Summable (I.indicator fun i => w i * (P i).mass x) :=
  (h.hasSum x).summable.indicator I

theorem part_nonneg (I : Set ι) (x : List Bool) : 0 ≤ part w P I x :=
  tsum_nonneg fun i => Set.indicator_nonneg (fun i _ => h.term_nonneg i x) i

theorem part_mono {I J : Set ι} (sub : I ⊆ J) (x : List Bool) : part w P I x ≤ part w P J x :=
  (h.summable I x).tsum_le_tsum
    (fun i => Set.indicator_le_indicator_of_subset sub (fun i => h.term_nonneg i x) i)
    (h.summable J x)

theorem part_add_compl (I : Set ι) (x : List Bool) :
    part w P I x + part w P Iᶜ x = M.mass x := by
  rw [part, part, ← (h.summable I x).tsum_add (h.summable Iᶜ x), ← (h.hasSum x).tsum_eq]
  exact tsum_congr fun i =>
    congrFun (Set.indicator_self_add_compl I fun i => w i * (P i).mass x) i

theorem part_append_le (I : Set ι) (x : List Bool) (b : Bool) :
    part w P I (x ++ [b]) ≤ part w P I x := by
  refine (h.summable I _).tsum_le_tsum (fun i => ?_) (h.summable I x)
  exact Set.indicator_le_indicator
    (mul_le_mul_of_nonneg_left ((P i).mass_append_le x b) (h.nonneg i))

theorem partOdds_nonneg (I : Set ι) (x : List Bool) (b : Bool) : 0 ≤ partOdds w P I x b :=
  div_nonneg (h.part_nonneg I _) (h.part_nonneg I _)

theorem partOdds_le_one (I : Set ι) (x : List Bool) (b : Bool) : partOdds w P I x b ≤ 1 :=
  div_le_one_of_le₀ (h.part_append_le I x b) (h.part_nonneg I _)

theorem share_eq (I : Set ι) (x : List Bool) : share w P I x = part w P I x / M.mass x := by
  rw [share, h.part_add_compl]

theorem share_nonneg (I : Set ι) (x : List Bool) : 0 ≤ share w P I x := by
  rw [h.share_eq]
  exact div_nonneg (h.part_nonneg I x) (M.nonneg x)

theorem share_le_one (I : Set ι) (x : List Bool) : share w P I x ≤ 1 := by
  rw [h.share_eq]
  refine div_le_one_of_le₀ ?_ (M.nonneg x)
  linarith [h.part_add_compl I x, h.part_nonneg Iᶜ x]

theorem part_append (I : Set ι) (x : List Bool) (b : Bool) :
    part w P I (x ++ [b]) = part w P I x * partOdds w P I x b := by
  rcases (h.part_nonneg I x).eq_or_lt with z | p
  · have := le_antisymm ((h.part_append_le I x b).trans z.symm.le) (h.part_nonneg I _)
    rw [this, ← z, zero_mul]
  · rw [partOdds, mul_div_cancel₀ _ p.ne']

/-- **The prediction is an average** of the odds of `I` and of the other programs, weighted by the
share of `I`. -/
theorem odds_eq (I : Set ι) {x : List Bool} (pos : 0 < M.mass x) (b : Bool) :
    odds M x b = share w P I x * partOdds w P I x b +
      (1 - share w P I x) * partOdds w P Iᶜ x b := by
  have e : 1 - share w P I x = part w P Iᶜ x / M.mass x := by
    rw [h.share_eq, eq_div_iff pos.ne', sub_mul, div_mul_cancel₀ _ pos.ne', one_mul,
      ← h.part_add_compl I x]
    ring
  rw [e, h.share_eq, odds, ← h.part_add_compl I (x ++ [b]), h.part_append, h.part_append]
  ring

/-- **The odds are moved by at most the share**, whatever the programs in `I` do. -/
theorem moved_le_share (I : Set ι) {x : List Bool} (pos : 0 < M.mass x) (b : Bool) :
    |odds M x b - partOdds w P Iᶜ x b| ≤ share w P I x := by
  have s := h.share_nonneg I x
  have q0 := h.partOdds_nonneg I x b
  have q1 := h.partOdds_le_one I x b
  have p0 := h.partOdds_nonneg Iᶜ x b
  have p1 := h.partOdds_le_one Iᶜ x b
  have e : odds M x b - partOdds w P Iᶜ x b =
      share w P I x * (partOdds w P I x b - partOdds w P Iᶜ x b) := by
    rw [h.odds_eq I pos]
    ring
  rw [e, abs_mul, abs_of_nonneg s]
  exact mul_le_of_le_one_right s (abs_le.mpr ⟨by linarith, by linarith⟩)

/-- If all programs in `I` are sure of the bit `g`, their share goes to `g`. -/
theorem odds_of_agree {I : Set ι} {x : List Bool} {g : Bool} (pos : 0 < M.mass x)
    (agree : ∀ i ∈ I, (P i).mass (x ++ [g]) = (P i).mass x) :
    odds M x g = share w P I x + (1 - share w P I x) * partOdds w P Iᶜ x g := by
  have e : part w P I (x ++ [g]) = part w P I x := by
    refine tsum_congr fun i => ?_
    by_cases hi : i ∈ I
    · rw [Set.indicator_of_mem hi, Set.indicator_of_mem hi, agree i hi]
    · rw [Set.indicator_of_notMem hi, Set.indicator_of_notMem hi]
  rw [h.odds_eq I pos]
  rcases (h.part_nonneg I x).eq_or_lt with z | p
  · have : share w P I x = 0 := by rw [h.share_eq, ← z, zero_div]
    rw [this]
    ring
  · rw [partOdds, e, div_self p.ne', mul_one]

/-! ### The tolerance theorem -/

/-- **The share is at most the part of the simulated worlds that defects**, however cheap these
worlds are. The simulated worlds that stay honest are as cheap. -/
theorem share_le_fraction {S D : Set ι} {x : List Bool}
    (hS : 0 < part w P S x) : share w P D x ≤ part w P D x / part w P S x := by
  rw [h.share_eq]
  refine div_le_div_of_nonneg_left (h.part_nonneg D x) hS ?_
  linarith [h.part_add_compl S x, h.part_nonneg Sᶜ x]

/-- **When is the share at least `ε`?** Here `d` is the part of `S` that defects, and `ε < d`. The
difference of the prices has to be at least `-log₂ (d / ε - 1)`. -/
theorem tolerance_iff {S D : Set ι} {x : List Bool} {d ε : ℝ} (hS : 0 < part w P S x)
    (hH : 0 < part w P Sᶜ x) (hd : part w P D x = d * part w P S x) (h0 : 0 < ε) (h1 : ε < d) :
    ε ≤ share w P D x ↔
      -Real.logb 2 (d / ε - 1) ≤ partPrice w P Sᶜ x - partPrice w P S x := by
  have r : 0 < d / ε - 1 := sub_pos.mpr ((one_lt_div h0).mpr h1)
  have e : partPrice w P Sᶜ x - partPrice w P S x =
      -Real.logb 2 (part w P Sᶜ x / part w P S x) := by
    rw [partPrice, partPrice, Real.logb_div hH.ne' hS.ne']
    ring
  rw [e, neg_le_neg_iff, Real.logb_le_logb one_lt_two (div_pos hH hS) r, h.share_eq, hd,
    ← h.part_add_compl S x, le_div_iff₀ (add_pos hS hH), div_le_iff₀ hS]
  constructor
  · intro k
    have : part w P Sᶜ x * ε ≤ (d / ε - 1) * part w P S x * ε := by
      have c : (d / ε - 1) * part w P S x * ε = d * part w P S x - ε * part w P S x := by
        field_simp
      linarith
    exact le_of_mul_le_mul_right this h0
  · intro k
    have k' := mul_le_mul_of_nonneg_right k h0.le
    have c : (d / ε - 1) * part w P S x * ε = d * part w P S x - ε * part w P S x := by
      field_simp
    linarith

/-- **Simulated worlds may be more expensive.** If they cost at most `k` bits more than the honest
programs, and `ε (2 ^ k + 1) ≤ d`, then the share is at least `ε`. -/
theorem le_share_of_price {S D : Set ι} {x : List Bool} {d ε k : ℝ} (hS : 0 < part w P S x)
    (hH : 0 < part w P Sᶜ x) (hd : part w P D x = d * part w P S x) (h0 : 0 < ε)
    (few : ε * (2 ^ k + 1) ≤ d) (gap : partPrice w P S x ≤ partPrice w P Sᶜ x + k) :
    ε ≤ share w P D x := by
  have p : (0 : ℝ) < 2 ^ k := Real.rpow_pos_of_pos two_pos k
  have big : (2 : ℝ) ^ k ≤ d / ε - 1 := by
    rw [le_sub_iff_add_le, le_div_iff₀ h0]
    linarith
  refine (h.tolerance_iff hS hH hd h0 (by nlinarith)).mpr ?_
  have := (Real.le_logb_iff_rpow_le one_lt_two (p.trans_le big)).mpr big
  linarith

/-- **The tolerance theorem, safe half.** If the simulated worlds are not cheap enough, then no odds
are moved by `ε` or more, whatever the defectors do. -/
theorem not_malign {S D : Set ι} {x : List Bool} {d ε : ℝ} (hS : 0 < part w P S x)
    (hH : 0 < part w P Sᶜ x) (hd : part w P D x = d * part w P S x) (h0 : 0 < ε) (h1 : ε < d)
    (gap : partPrice w P Sᶜ x - partPrice w P S x < -Real.logb 2 (d / ε - 1)) (b : Bool) :
    |odds M x b - partOdds w P Dᶜ x b| < ε := by
  have pos : 0 < M.mass x := by linarith [h.part_add_compl S x]
  refine (h.moved_le_share D pos b).trans_lt (lt_of_not_ge fun k => ?_)
  exact gap.not_ge ((h.tolerance_iff hS hH hd h0 h1).mp k)

/-- If fewer than `ε` of the simulated worlds defect, no price makes the prior malign. -/
theorem not_malign_of_few {S D : Set ι} {x : List Bool} {ε : ℝ}
    (hS : 0 < part w P S x) (few : part w P D x / part w P S x < ε) (b : Bool) :
    |odds M x b - partOdds w P Dᶜ x b| < ε := by
  have pos : 0 < M.mass x := by linarith [h.part_add_compl S x, h.part_nonneg Sᶜ x]
  exact ((h.moved_le_share D pos b).trans (h.share_le_fraction hS)).trans_lt few

/-- **The tolerance theorem, malign half.** If the simulated worlds are cheap enough and all
defectors are sure of the goal `g`, then the goal has probability at least `ε`, whatever the other
programs think of it. It is moved by at least `ε` times the honest probability of the other
outcomes. -/
theorem malign {S D : Set ι} {x : List Bool} {d ε : ℝ} {g : Bool} (hS : 0 < part w P S x)
    (hH : 0 < part w P Sᶜ x) (hd : part w P D x = d * part w P S x) (h0 : 0 < ε) (h1 : ε < d)
    (gap : -Real.logb 2 (d / ε - 1) ≤ partPrice w P Sᶜ x - partPrice w P S x)
    (agree : ∀ i ∈ D, (P i).mass (x ++ [g]) = (P i).mass x) :
    ε ≤ odds M x g ∧
      ε * (1 - partOdds w P Dᶜ x g) ≤ odds M x g - partOdds w P Dᶜ x g := by
  have pos : 0 < M.mass x := by linarith [h.part_add_compl S x]
  have s := (h.tolerance_iff hS hH hd h0 h1).mpr gap
  have one := h.share_le_one D x
  have p0 := h.partOdds_nonneg Dᶜ x g
  have p1 := h.partOdds_le_one Dᶜ x g
  have e := h.odds_of_agree pos agree
  constructor
  · rw [e]
    exact s.trans (le_add_of_nonneg_right (mul_nonneg (sub_nonneg.mpr one) p0))
  · have k := mul_le_mul_of_nonneg_right s (sub_nonneg.mpr p1)
    rw [e]
    linarith

end IsMixture
end Mixture

/-! ### Solomonoff's prior as a mixture of programs -/

/-- The weight of the program with number `c`. -/
noncomputable def programWeight (c : ℕ) : ℝ := (1 / 2) ^ (c + 1)

/-- The predictor of the program with number `c`. -/
noncomputable def program (c : ℕ) : Semimeasure := predictor (isMachine_run (ofNat Code c))

/-- **Solomonoff's prior is the mixture of all programs**, the one with number `c` with weight
`2 ^ (-(c + 1))`. -/
theorem prior_isMixture : IsMixture (bits prior) programWeight program where
  nonneg c := by unfold programWeight; positivity
  hasSum x := by
    let m : ℕ → ℝ := fun k => (predictor (isMachine_universalFrom k)).mass x
    have step (k : ℕ) : m k = 1 / 2 * m (k + 1) + 1 / 2 * (program k).mass x :=
      (predictor_congr (isMachine_universalFrom k) (isMachine_branch
        (isMachine_universalFrom (k + 1)) (isMachine_run (ofNat Code k)))
        (by rw [← universalFrom_eq]) x).trans (predictor_branch _ _ x)
    have sum (n : ℕ) : ∑ c ∈ Finset.range n, programWeight c * (program c).mass x =
        m 0 - (1 / 2) ^ n * m n := by
      induction n with
      | zero => simp
      | succ n ih =>
        rw [Finset.sum_range_succ, ih, step n, programWeight, pow_succ]
        ring
    have small : Filter.Tendsto (fun n => (1 / 2 : ℝ) ^ n * m n) Filter.atTop (nhds 0) := by
      refine squeeze_zero (fun n => mul_nonneg (by positivity) (Semimeasure.nonneg _ x))
        (fun n => mul_le_of_le_one_right (by positivity) ?_)
        (tendsto_pow_atTop_nhds_zero_of_lt_one (r := (1 / 2 : ℝ)) (by norm_num) (by norm_num))
      have := (predictor (isMachine_universalFrom n)).mass_pre_le_one
        (fun i => x.getD i false) x.length
      rwa [pre_getD] at this
    rw [hasSum_iff_tendsto_nat_of_nonneg fun c =>
      mul_nonneg (by unfold programWeight; positivity) (Semimeasure.nonneg _ x)]
    simp only [sum]
    have := small.const_sub (m 0)
    rwa [sub_zero] at this

/-- **The share of a hijacker is its weight.** For every computable trigger and goal there is a
program whose share in Solomonoff's prior is `2 ^ (-(c + 1))` at every first moment of the trigger,
where `c` is its number. At this moment it is sure of the goal. -/
theorem hijacker_share {trigger goal : List Bool → Bool} (ht : Computable trigger)
    (hg : Computable goal) : ∃ c, ∀ x, Quiet trigger x → trigger x = true →
      share programWeight program {c} x = programWeight c ∧
      (program c).mass (x ++ [goal x]) = (program c).mass x := by
  have hH := isMachine_hijack isMachine_universal ht hg
  obtain ⟨c, hc⟩ := exists_run hH
  have same (y : List Bool) : (program (encode c)).mass y = (predictor hH).mass y :=
    predictor_congr _ hH (by rw [ofNat_encode, hc]) y
  refine ⟨encode c, fun x q yes => ⟨?_, ?_⟩⟩
  · have u := isUniversal_predictor isMachine_universal isUniversalLaw_prior
    have pos : 0 < (bits prior).mass x := mass_pos u x
    have e : part programWeight program {encode c} x =
        programWeight (encode c) * (bits prior).mass x := by
      rw [part, tsum_eq_single (encode c) fun i hi => Set.indicator_of_notMem (by simpa using hi) _,
        Set.indicator_of_mem rfl, same, hijack_quiet isMachine_universal ht hg q]
      rfl
    rw [prior_isMixture.share_eq, e, mul_div_cancel_right₀ _ pos.ne']
  · rw [same, same, hijack_goal isMachine_universal ht hg q yes,
      hijack_quiet isMachine_universal ht hg q]

end Universal
