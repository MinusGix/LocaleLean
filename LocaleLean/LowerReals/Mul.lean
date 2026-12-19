/-
Copyright (c) 2026 LocaleLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LocaleLean contributors
-/
import LocaleLean.LowerReals.Add

/-! # Products of nonnegative extended lower-real functions

At a nonnegative threshold q, use two strictly positive rational lower bounds
whose product is at least q. Requiring positive bounds also at q = 0 ensures
that zero times infinity is zero.
-/

namespace LocaleLean.LowerFunction
open SigmaCompleteLattice
noncomputable section
universe u v
variable {X : Type u} {Y : Type v} [SigmaFrame X] [SigmaFrame Y]

private def productTest (f g : LowerFunction X) (q : ℚ) : X :=
  if q < 0 then ⊤ else σiSup fun p : ℚ × ℚ =>
    if 0 < p.1 ∧ 0 < p.2 ∧ q ≤ p.1 * p.2 then f.above p.1 ⊓ g.above p.2 else ⊥

private theorem le_productTest (f g : LowerFunction X) {a b q : ℚ}
    (ha : 0 < a) (hb : 0 < b) (h : q ≤ a * b) :
    f.above a ⊓ g.above b ≤ productTest f g q := by
  unfold productTest
  split
  · exact le_top
  · exact le_σiSup_of_cond (fun p : ℚ × ℚ => f.above p.1 ⊓ g.above p.2)
      (a, b) ⟨ha, hb, h⟩

private theorem productTest_le {f g : LowerFunction X} {q : ℚ} (hq : 0 ≤ q) {U : X}
    (h : ∀ a b : ℚ, 0 < a → 0 < b → q ≤ a * b → f.above a ⊓ g.above b ≤ U) :
    productTest f g q ≤ U := by
  rw [productTest, ite_eq_right (not_lt.mpr hq)]
  apply σiSup_cond_le
  exact fun p hp => h _ _ hp.1 hp.2.1 hp.2.2

instance : Mul (LowerFunction X) where
  mul f g := {
    above := productTest f g
    negative := fun q hq => by simp [productTest, hq]
    rounded := fun q => by
      by_cases hq : q < 0
      · obtain ⟨r, hr, hr0⟩ := exists_between hq
        apply le_antisymm
        · exact le_trans (by simp [productTest, hr0]) (le_higher _ hr)
        · simp [productTest, hq]
      have h0 := le_of_not_gt hq
      apply le_antisymm
      · apply productTest_le h0
        intro a b ha hb h
        rw [f.rounded a, higher, σiSup_inf_eq]
        apply σiSup_le
        intro r
        split
        next hr =>
          exact (le_productTest f g (ha.trans hr) hb le_rfl).trans
            (le_higher _ (h.trans_lt (mul_lt_mul_of_pos_right hr hb)))
        · simp
      · apply higher_le
        intro r hr
        exact productTest_le (h0.trans hr.le) fun _ _ ha hb h =>
          le_productTest f g ha hb (hr.le.trans h)
  }

theorem mul_above (f g : LowerFunction X) {q : ℚ} (hq : 0 ≤ q) :
    (f * g).above q = σiSup fun p : ℚ × ℚ =>
      if 0 < p.1 ∧ 0 < p.2 ∧ q ≤ p.1 * p.2 then f.above p.1 ⊓ g.above p.2 else ⊥ :=
  ite_eq_right (not_lt.mpr hq)

theorem le_mul_above (f g : LowerFunction X) {a b q : ℚ}
    (ha : 0 < a) (hb : 0 < b) (h : q ≤ a * b) :
    f.above a ⊓ g.above b ≤ (f * g).above q :=
  le_productTest f g ha hb h

theorem mul_above_le {f g : LowerFunction X} {q : ℚ} (hq : 0 ≤ q) {U : X}
    (h : ∀ a b : ℚ, 0 < a → 0 < b → q ≤ a * b → f.above a ⊓ g.above b ≤ U) :
    (f * g).above q ≤ U :=
  productTest_le hq h

/-- Eliminate a product test in the presence of an extra open W. -/
private theorem mul_above_inf_le {f g : LowerFunction X} {q : ℚ} (hq : 0 ≤ q) {W U : X}
    (h : ∀ a b : ℚ, 0 < a → 0 < b → q ≤ a * b → (f.above a ⊓ g.above b) ⊓ W ≤ U) :
    (f * g).above q ⊓ W ≤ U := by
  rw [mul_above _ _ hq, σiSup_inf_eq]
  apply σiSup_le
  intro p
  split
  next hp => exact h _ _ hp.1 hp.2.1 hp.2.2
  · simp

theorem mul_mono {f g k l : LowerFunction X} (hf : f ≤ g) (hk : k ≤ l) :
    f * k ≤ g * l := by
  intro q
  rcases lt_or_ge q 0 with hq | hq
  · rw [negative (g * l) _ hq]; exact le_top
  exact mul_above_le hq fun a b ha hb h =>
    (inf_le_inf (hf a) (hk b)).trans (le_mul_above g l ha hb h)

private theorem product_comm (f g : LowerFunction X) : f * g = g * f := by
  suffices h : ∀ u v : LowerFunction X, u * v ≤ v * u from le_antisymm (h f g) (h g f)
  intro u v q
  rcases lt_or_ge q 0 with hq | hq
  · rw [negative (v * u) _ hq]; exact le_top
  apply mul_above_le hq
  intro a b ha hb h
  rw [inf_comm]
  exact le_mul_above _ _ hb ha (by rwa [mul_comm])

private theorem assoc_le (f g k : LowerFunction X) : f * g * k ≤ f * (g * k) := by
  intro q
  rcases lt_or_ge q 0 with hq | hq
  · rw [negative (f * (g * k)) _ hq]; exact le_top
  apply mul_above_le hq
  intro r c hr hc h
  apply mul_above_inf_le hr.le
  intro a b ha hb hab
  rw [inf_assoc]
  refine (inf_le_inf_left _ (le_mul_above g k hb hc le_rfl)).trans
    (le_mul_above f _ ha (mul_pos hb hc) ?_)
  rw [← mul_assoc]
  exact h.trans (mul_le_mul_of_nonneg_right hab hc.le)

/-- Multiplying by a positive step rescales the threshold inside its open. -/
theorem step_mul_above {c q : ℚ} (hc : 0 < c) (U : X) (f : LowerFunction X) (hq : 0 ≤ q) :
    (step c U * f).above q = U ⊓ f.above (q / c) := by
  apply le_antisymm
  · apply mul_above_le hq
    intro a b ha hb hab
    rw [step_above, ite_eq_right (not_lt.mpr ha.le)]
    split
    next hac =>
      refine inf_le_inf_left _ (f.antitone ((div_le_iff₀ hc).mpr ?_))
      rw [mul_comm]
      exact hab.trans (mul_le_mul_of_nonneg_right hac.le hb.le)
    · simp
  · rw [f.rounded (q / c), higher, inf_σiSup_eq]
    apply σiSup_le
    intro b
    split
    next hb =>
      have hb0 := lt_of_le_of_lt (div_nonneg hq hc.le) hb
      have h : q / b < c := (div_lt_iff₀ hb0).mpr (by
        rw [mul_comm]; exact (div_lt_iff₀ hc).mp hb)
      obtain ⟨a, ha, hac⟩ := exists_between h
      have ha0 := lt_of_le_of_lt (div_nonneg hq hb0.le) ha
      have he : (step c U).above a = U := by simp [step_above, not_lt.mpr ha0.le, hac]
      exact (inf_le_inf_right _ he.ge).trans
        (le_mul_above _ _ ha0 hb0 ((div_lt_iff₀ hb0).mp ha).le)
    · simp

theorem indicator_mul_above (U : X) (f : LowerFunction X) {q : ℚ} (hq : 0 ≤ q) :
    (indicator U * f).above q = U ⊓ f.above q := by
  simpa [indicator] using step_mul_above zero_lt_one U f hq

instance : One (LowerFunction X) := ⟨indicator ⊤⟩

private theorem one_product (f : LowerFunction X) : 1 * f = f := by
  ext q
  rcases lt_or_ge q 0 with hq | hq
  · rw [negative _ _ hq, f.negative _ hq]
  · exact (indicator_mul_above ⊤ f hq).trans (top_inf_eq _)

private theorem zero_product (f : LowerFunction X) : 0 * f = 0 := by
  apply le_antisymm _ (show (0 : LowerFunction X) ≤ 0 * f from bot_le)
  intro q
  rcases lt_or_ge q 0 with hq | hq
  · rw [negative (0 : LowerFunction X) _ hq]; exact le_top
  apply mul_above_le hq
  intro a b ha _ _
  simp [zero_above, not_lt.mpr ha.le]


/-- The additive splitting rule allows negative bounds on either summand. -/
private theorem le_product_signed (f g : LowerFunction X) {a : ℚ} (ha : 0 < a) (b : ℚ) :
    f.above a ⊓ g.above b ≤ (f * g).above (a * b) := by
  rcases lt_or_ge b 0 with hb | hb
  · rw [negative _ _ (mul_neg_of_pos_of_neg ha hb)]; exact le_top
  rw [g.rounded b, higher, inf_σiSup_eq]
  apply σiSup_le
  intro r
  split
  next hr => exact le_mul_above _ _ ha (hb.trans_lt hr) (mul_le_mul_of_nonneg_left hr.le ha.le)
  · simp

private theorem product_add_le (f g k : LowerFunction X) :
    f * (g + k) ≤ f * g + f * k := by
  intro q
  rcases lt_or_ge q 0 with hq | hq
  · rw [negative (f * g + f * k) _ hq]; exact le_top
  apply mul_above_le hq
  intro a b ha _ h
  rw [add_above, inf_σiSup_eq]
  apply σiSup_le
  intro r
  rw [inf_inf_distrib_left]
  refine (inf_le_inf (le_product_signed f g ha r) (le_product_signed f k ha (b - r))).trans
    (le_add_above _ _ ?_)
  rwa [← mul_add, add_sub_cancel]

private theorem add_product_le (f g k : LowerFunction X) :
    f * g + f * k ≤ f * (g + k) := by
  intro q
  apply add_above_le
  intro r s hrs
  rcases lt_or_ge r 0 with hr | hr
  · exact inf_le_right.trans ((mul_mono (le_refl f)
      (show k ≤ g + k by rw [add_comm]; exact le_add_self _ _)) s |>.trans
        ((f * (g + k)).antitone (by linarith)))
  rcases lt_or_ge s 0 with hs | hs
  · exact inf_le_left.trans ((mul_mono (le_refl f) (le_add_self g k)) r |>.trans
      ((f * (g + k)).antitone (by linarith)))
  apply mul_above_inf_le hr
  intro a b ha hb hab
  rw [inf_comm]
  apply mul_above_inf_le hs
  intro c d hc hd hcd
  -- Both witnesses for f hold together, so use the larger bound.
  have hmax : f.above c ⊓ f.above a ≤ f.above (max a c) := by
    rcases le_total a c with h | h
    · rw [max_eq_right h]; exact inf_le_left
    · rw [max_eq_left h]; exact inf_le_right
  rw [inf_inf_inf_comm, inf_comm (k.above d)]
  refine (inf_le_inf hmax (le_add_above g k le_rfl)).trans
    (le_mul_above _ _ (ha.trans_le (le_max_left _ _)) (add_pos hb hd) ?_)
  rw [hrs, mul_add]
  exact add_le_add (hab.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hb.le))
    (hcd.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) hd.le))

private theorem product_distrib (f g k : LowerFunction X) :
    f * (g + k) = f * g + f * k :=
  le_antisymm (product_add_le f g k) (add_product_le f g k)

instance : CommSemiring (LowerFunction X) where
  mul_comm := product_comm
  mul_assoc f g k := by
    apply le_antisymm (assoc_le f g k)
    rw [product_comm f, product_comm g k, product_comm (f * g), product_comm f g]
    exact assoc_le k g f
  one_mul := one_product
  mul_one f := (product_comm _ _).trans (one_product f)
  zero_mul := zero_product
  mul_zero f := (product_comm _ _).trans (zero_product f)
  left_distrib := product_distrib
  right_distrib f g k := by rw [product_comm, product_distrib, product_comm k f, product_comm k g]

@[simp] theorem indicator_top : indicator (⊤ : X) = 1 := rfl

@[simp] theorem step_zero (U : X) : step 0 U = 0 := by
  ext q
  simp only [step_above, zero_above]
  split_ifs <;> rfl

theorem step_mul_step {a b : ℚ} (ha : 0 ≤ a) (U V : X) :
    step a U * step b V = step (a * b) (U ⊓ V) := by
  rcases ha.eq_or_lt with h | h
  · subst a; simp
  ext q
  rcases lt_or_ge q 0 with hq | hq
  · rw [negative _ _ hq, negative _ _ hq]
  rw [step_mul_above h _ _ hq, step_above, step_above, ite_eq_right (not_lt.mpr hq),
    ite_eq_right (not_lt.mpr (div_nonneg hq h.le))]
  simp only [div_lt_iff₀ h, mul_comm b a]
  split <;> simp

@[simp] theorem indicator_mul_indicator (U V : X) :
    indicator U * indicator V = indicator (U ⊓ V) := by
  simpa [indicator] using step_mul_step (b := 1) zero_le_one U V

@[simp] theorem pullback_one (h : X →σ Y) : (1 : LowerFunction X).pullback h = 1 := by
  change (indicator ⊤).pullback h = _
  rw [pullback_indicator, h.map_top, indicator_top]

@[simp] theorem pullback_mul (h : X →σ Y) (f g : LowerFunction X) :
    (f * g).pullback h = f.pullback h * g.pullback h := by
  ext q
  rcases lt_or_ge q 0 with hq | hq
  · rw [negative _ _ hq, negative _ _ hq]
  rw [pullback_above, mul_above _ _ hq, mul_above _ _ hq, h.map_σiSup_if]
  simp only [pullback_above, h.map_inf]

theorem mul_supSeq (f : LowerFunction X) (g : ℕ → LowerFunction X) :
    f * supSeq g = supSeq (fun n => f * g n) := by
  apply le_antisymm
  · intro q
    rcases lt_or_ge q 0 with hq | hq
    · rw [negative (supSeq _) _ hq]; exact le_top
    apply mul_above_le hq
    intro a b ha hb h
    rw [supSeq_above, SigmaFrame.inf_σSup_eq]
    exact σSup_le_σSup fun n => le_mul_above f (g n) ha hb h
  · exact supSeq_le fun n => mul_mono le_rfl (le_supSeq g n)

theorem supSeq_mul (f : ℕ → LowerFunction X) (g : LowerFunction X) :
    supSeq f * g = supSeq (fun n => f n * g) := by
  simp only [mul_comm _ g, mul_supSeq]

theorem supSeq_mul_supSeq {f g : ℕ → LowerFunction X} (hf : Monotone f) (hg : Monotone g) :
    supSeq f * supSeq g = supSeq (fun n => f n * g n) := by
  apply le_antisymm
  · rw [supSeq_mul]
    apply supSeq_le
    intro i
    rw [mul_supSeq]
    apply supSeq_le
    intro j
    exact (mul_mono (hf (le_max_left i j)) (hg (le_max_right i j))).trans
      (le_supSeq (fun n => f n * g n) (max i j))
  · exact supSeq_le fun i => mul_mono (le_supSeq f i) (le_supSeq g i)

end
end LocaleLean.LowerFunction
