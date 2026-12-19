/-
Copyright (c) 2026 LocaleLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LocaleLean contributors
-/
import LocaleLean.Integration.VariationTests
import LocaleLean.Integration.BorelCantelli

/-! # A finite staircase for a change of law

For a price q, almost maximize ν(U) − q μ(U) over the old opens.
The same test is nearly optimal on every complemented sublocale.
Comparing adjacent prices then bounds ν on every such region by a
finite linear combination of μ-restrictions, with a uniform error.
-/

open scoped LocaleIntegral
namespace LocaleLean.Integration.DensityApproximation
open SigmaValuation SigmaSublocale
noncomputable section
variable {X : Type*} [SigmaFrame X] (μ ν : SigmaValuation X)
  [IsFiniteValuation μ] [IsFiniteValuation ν] (fit : IsFitted X)

private def gain (q : ℝ) (T : SigmaSublocale X) : ℝ := subMass ν T - q * subMass μ T

include fit in
private theorem gain_add (q : ℝ) {A B : SigmaSublocale X} (h : Disjoint A B) :
    gain μ ν q (A ⊔ B) = gain μ ν q A + gain μ ν q B := by
  unfold gain
  rw [subMass.disjoint μ fit h, subMass.disjoint ν fit h]
  ring

private theorem near_max {q r : ℝ} (hq : 0 ≤ q) (hr : 0 < r) :
    ∃ U, ∀ T, gain μ ν q T ≤ gain μ ν q (openSub U) + r := by
  let g := gain μ ν q
  have bound : BddAbove (Set.range g) := by
    refine ⟨subMass ν ⊤, ?_⟩
    rintro _ ⟨T, rfl⟩
    exact (sub_le_self _ (mul_nonneg hq (subMass.nonneg μ T))).trans (subMass.mono ν le_top)
  obtain ⟨S, hs⟩ : ∃ S, (⨆ T, g T) - r/2 < g S := by
    by_contra! bad
    linarith [ciSup_le bad]
  have hq' : 0 < q + 1 := by linarith
  obtain ⟨U, le, cheap⟩ := subMass.approx μ S (div_pos (half_pos hr) hq')
  rw [← subMass.opened, ← sub_lt_iff_lt_add', lt_div_iff₀ hq'] at cheap
  have e : g S ≤ g (openSub U) + r / 2 := by
    unfold g gain
    linarith only [cheap, subMass.mono ν le, subMass.mono μ le]
  refine ⟨U, fun T => ?_⟩
  change g T ≤ g (openSub U) + r
  linarith only [le_ciSup bound T, hs, e]

include fit in
/-- Change the strategy inside T and keep the old one on its complement. -/
private theorem local_max {q r : ℝ} (hq : 0 ≤ q) (hr : 0 < r) :
    ∃ U, ∀ T : SigmaSublocale X, IsComplemented T → ∀ S, S ≤ T →
      gain μ ν q S ≤ gain μ ν q (T ⊓ openSub U) + r := by
  obtain ⟨U, hu⟩ := near_max μ ν hq hr
  refine ⟨U, ?_⟩
  rintro T ⟨C, h⟩ S le
  have a := hu (S ⊔ (C ⊓ openSub U))
  have d := h.disjoint.mono le (inf_le_left : C ⊓ openSub U ≤ C)
  have b := gain_add μ ν fit q (h.disjoint.mono
    (inf_le_left : T ⊓ openSub U ≤ T) (inf_le_left : C ⊓ openSub U ≤ C))
  rw [← inf_sup_right, h.sup_eq_top, top_inf_eq] at b
  rw [gain_add μ ν fit q d, b] at a
  linarith only [a]

private theorem mesh {ε M : ℝ} (he : 0 < ε) (hm : 0 ≤ M) :
    ∃ d : ℝ, 0 < d ∧ d * M < ε := by
  have p : 0 < M + 1 := by linarith
  refine ⟨ε / (M + 1), div_pos he p, ?_⟩
  linarith [div_mul_cancel₀ ε p.ne', div_pos he p]

/-- Sum the adjacent bounds. Only the first and last vertical strips
remain in the gap between the two sums. -/
private theorem staircase_bounds (a b : ℕ → ℝ) (d r : ℝ)
    (lower : ∀ i, a i - a (i + 1) ≤ d * b i + r)
    (upper : ∀ i, d * b (i + 1) ≤ a i - a (i + 1) + r) (n : ℕ) :
    a 0 - a n - n * r ≤ ∑ i ∈ Finset.range n, d * b i ∧
    (∑ i ∈ Finset.range n, d * b i) ≤ a 0 - a n + n * r + d * (b 0 - b n) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, Nat.cast_succ]
    constructor
    · linarith only [ih.1, lower n]
    · linarith only [ih.2, upper n]

include fit in
private theorem high_price (le : Random.ran ν ≤ Random.ran μ)
    {ε d : ℝ} (he : 0 < ε) (hd : 0 < d) :
    ∃ n : ℕ, ∀ T, gain μ ν (n * d) T < ε := by
  obtain ⟨δ, hδ, h⟩ := Random.uniform_of_ran_le μ ν fit le he
  obtain ⟨n, hn⟩ := exists_nat_gt (subMass ν ⊤ / (d * δ))
  rw [div_lt_iff₀ (mul_pos hd hδ), ← mul_assoc] at hn
  refine ⟨n, fun T => ?_⟩
  have p : 0 ≤ (n : ℝ) * d := by positivity
  rcases lt_or_ge (subMass μ T) δ with e|e
  · exact (sub_le_self _ (mul_nonneg p (subMass.nonneg μ T))).trans_lt (h T e)
  have b := (subMass.mono ν (le_top : T ≤ ⊤)).trans_lt
    (hn.trans_le (mul_le_mul_of_nonneg_left e p))
  exact (sub_neg.mpr b).trans he

include fit in
theorem approximate (le : Random.ran ν ≤ Random.ran μ) {ε : ℝ} (he : 0 < ε) :
    ∃ f, OpenSum μ f ∧ ∀ T, IsComplemented T → |f T - subMass ν T| < ε := by
  have p : 0 < ε / 4 := by linarith
  obtain ⟨d, hd, cost⟩ := mesh p (subMass.nonneg μ ⊤)
  obtain ⟨n, hn⟩ := high_price μ ν fit le p hd
  obtain ⟨r, hr, small⟩ := mesh p (show 0 ≤ (n : ℝ) + 1 by positivity)
  choose U hU using fun i : ℕ =>
    local_max μ ν fit (show 0 ≤ (i : ℝ) * d by positivity) hr
  refine ⟨_, OpenSum.sum U d n, fun T ht => ?_⟩
  let a := fun i : ℕ => gain μ ν (i * d) (T ⊓ openSub (U i))
  let b := fun i => subMass μ (T ⊓ openSub (U i))
  have next (i j : ℕ) :
      gain μ ν ((i + 1 : ℕ) * d) (T ⊓ openSub (U j)) =
        gain μ ν (i * d) (T ⊓ openSub (U j)) - d * b j := by
    unfold gain b
    rw [Nat.cast_succ]
    ring
  have lower (i : ℕ) : a i - a (i + 1) ≤ d * b i + r := by
    have h := hU (i + 1) T ht (T ⊓ openSub (U i)) inf_le_left
    rw [next i i] at h
    unfold a
    linarith only [h]
  have upper (i : ℕ) : d * b (i + 1) ≤ a i - a (i + 1) + r := by
    have h := hU i T ht (T ⊓ openSub (U (i + 1))) inf_le_left
    unfold a
    rw [next i (i + 1)]
    linarith only [h]
  have bnd := staircase_bounds a b d r lower upper n
  have start : subMass ν T ≤ a 0 + r := by
    simpa only [a, gain, Nat.cast_zero, zero_mul, sub_zero] using hU 0 T ht T le_rfl
  have start' : a 0 ≤ subMass ν T := by
    simpa only [a, gain, Nat.cast_zero, zero_mul, sub_zero] using
      subMass.mono ν (inf_le_left : T ⊓ openSub (U 0) ≤ T)
  have stop : a n < ε/4 := hn _
  have stop' : 0 ≤ a n + r := by
    simpa only [gain, a, subMass.bot, mul_zero, sub_zero] using hU n T ht ⊥ bot_le
  have gap : d * (b 0 - b n) ≤ d * subMass μ ⊤ :=
    mul_le_mul_of_nonneg_left ((sub_le_self _ (subMass.nonneg μ _)).trans
      (subMass.mono μ le_top)) hd.le
  change |(∑ i ∈ Finset.range n, d * b i) - subMass ν T| < ε
  apply abs_lt.mpr
  constructor
  · linarith only [bnd.1, start, stop, small, he]
  · linarith only [bnd.2, start', stop', small, gap, cost, he]

end
end LocaleLean.Integration.DensityApproximation
