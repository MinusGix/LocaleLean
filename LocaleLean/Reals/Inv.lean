/-
Copyright (c) 2026 LocaleLean contributors. All rights reserved.
Released under Apache 2.0 license.
-/
import LocaleLean.Reals
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Algebra.Order.Archimedean.Basic
import Mathlib.Data.Real.Archimedean

/-!
# Pointfree action of `1/x` on 𝔏(ℝ)

The pointfree inverse `1/x` cannot be packaged as a σ-frame hom
`Reals →σ Reals` because `1/x` is undefined at `x = 0`: the σiSup over all
rational intervals `(p, q)` of `inv⁻¹((p, q))` covers `ℝ \ {0}`, **not** `ℝ`.
Equivalently, the inverse fails the **R4** (top) relation of Banaschewski–Mulvey.

What we *can* do is define a function `Reals.invFun : RealGen → Reals` (the
"open preimage of `(p, q)` under `1/x`") that respects R1, R2, R3 (but not R4)
of the B–M relations. Composing `invFun` with a σ-frame hom `f : Reals →σ X`
that satisfies the **nowhere-zero predicate** `f(Reals.nonzero) = ⊤` rescues
R4: the composition `(p, q) ↦ f(invFun(p, q))` then respects all four
relations and lifts to a genuine σ-frame hom `Reals →σ X`. This rescued hom
is the pointfree `C.inv f`, defined later (in `Reals/InvOps.lean`).

## Main definitions

* `Reals.InvCond pq ab` — the condition that the open interval `(ab.1, ab.2)`
  is contained in `inv⁻¹((pq.1, pq.2))`. Strict bounds throughout.
* `Reals.invFun pq : Reals` — the σiSup of all generators `gen ab.1 ab.2`
  satisfying `InvCond pq ab`.

## Main results

* `Reals.invFun_R1` — `invFun (p, q) ⊓ invFun (r, s) = invFun (max p r, min q s)`.
* `Reals.invFun_R3` — `invFun (p, q) = ⋁σ over interpolants of invFun`.
* `Reals.invFun_R2` — `invFun (p, q) ⊔ invFun (r, s) = invFun (p, s)` for
  `p ≤ r < q ≤ s`.

R4 fails by design and is not stated. -/

universe u

open SigmaFrame
open scoped SigmaFrame

namespace Reals

/-! ### `InvCond` and `invFun` -/

/-- The condition for the open interval `(ab.1, ab.2)` to be a (strict) subset
of `inv⁻¹((pq.1, pq.2))`. The first conjunct says the closed interval avoids 0
(so `1/x` is well-defined on it); the strict bounds say the inverse fits
strictly inside `(pq.1, pq.2)`. -/
def InvCond (pq : RealGen) (ab : RealGen) : Prop :=
  (0 < ab.1 ∨ ab.2 < 0) ∧ pq.1 < 1 / ab.2 ∧ 1 / ab.1 < pq.2

instance (pq ab : RealGen) : Decidable (InvCond pq ab) := by
  unfold InvCond; infer_instance

/-- Pointfree action of `1/x` on a generator: the σiSup over all rational
sub-intervals contained in the inverse-preimage of `(p, q)`. -/
noncomputable def invFun (pq : RealGen) : Reals :=
  SigmaCompleteLattice.σiSup (fun (ab : RealGen) =>
    if InvCond pq ab then gen ab.1 ab.2 else (⊥ : Reals))

@[simp] theorem lift_invFun_unit (pq : RealGen) :
    FreeσFrame.lift invFun (FreeσFrame.unit pq) = invFun pq :=
  FreeσFrame.lift_unit _ _

/-! ### Sign normalization helpers

`InvCond` requires `(0 < ab.1 ∨ ab.2 < 0)`. Combined with `ab.1 < ab.2`
(non-degeneracy), this forces both endpoints to have the same strict sign:
either `0 < ab.1 < ab.2` (positive interval) or `ab.1 < ab.2 < 0` (negative
interval). The `1/x` map flips order on each sign sector. -/

private lemma one_div_le_one_div_neg {a b : ℚ} (hb : b < 0) (h : a ≤ b) :
    (1 : ℚ) / b ≤ 1 / a := by
  have ha : a < 0 := h.trans_lt hb
  rw [one_div, one_div]
  exact (inv_le_inv_of_neg hb ha).mpr h

private lemma one_div_lt_one_div_neg {a b : ℚ} (hb : b < 0) (h : a < b) :
    (1 : ℚ) / b < 1 / a := by
  have ha : a < 0 := h.trans hb
  rw [one_div, one_div]
  exact (inv_lt_inv_of_neg hb ha).mpr h

/-- For non-degenerate `(a, b)` with `0 < a` or `b < 0`, `1/b < 1/a`. -/
private lemma one_div_b_lt_one_div_a {a b : ℚ} (hab : a < b)
    (hAvoid : 0 < a ∨ b < 0) : (1 : ℚ) / b < 1 / a := by
  rcases hAvoid with h_pos | h_neg
  · exact one_div_lt_one_div_of_lt h_pos hab
  · exact one_div_lt_one_div_neg h_neg hab

/-! ### R1 (meet)

`invFun (p, q) ⊓ invFun (r, s) = invFun (max p r, min q s)`. -/

theorem invFun_R1 (p q r s : ℚ) :
    FreeσFrame.lift invFun (formalInterval p q ⊓ formalInterval r s) =
      FreeσFrame.lift invFun (formalInterval (max p r) (min q s)) := by
  rw [show formalInterval p q = FreeσFrame.unit (p, q) from rfl,
      show formalInterval r s = FreeσFrame.unit (r, s) from rfl,
      show formalInterval (max p r) (min q s) =
        FreeσFrame.unit (max p r, min q s) from rfl,
      SigmaFrameHom.map_inf, lift_invFun_unit, lift_invFun_unit, lift_invFun_unit]
  apply le_antisymm
  · -- LHS ≤ RHS: distribute meet over σiSup twice; merge each pair.
    unfold invFun
    rw [SigmaCompleteLattice.σiSup_inf_eq]
    apply SigmaCompleteLattice.σiSup_le; intro i
    rw [SigmaCompleteLattice.inf_σiSup_eq]
    apply SigmaCompleteLattice.σiSup_le; intro j
    by_cases hi : InvCond (p, q) i
    swap; · simp [hi]
    by_cases hj : InvCond (r, s) j
    swap; · simp [hj]
    rw [if_pos hi, if_pos hj, gen_inf_gen]
    set k1 := max i.1 j.1 with hk1_def
    set k2 := min i.2 j.2 with hk2_def
    by_cases hdeg : k2 ≤ k1
    · rw [gen_eq_bot_of_ge hdeg]; exact bot_le
    push_neg at hdeg
    -- k1 < k2, so both i, j are non-degenerate.
    have hi_non : i.1 < i.2 :=
      lt_of_le_of_lt (le_max_left _ _ : i.1 ≤ k1)
        (lt_of_lt_of_le hdeg (min_le_left _ _ : k2 ≤ i.2))
    have hj_non : j.1 < j.2 :=
      lt_of_le_of_lt (le_max_right _ _ : j.1 ≤ k1)
        (lt_of_lt_of_le hdeg (min_le_right _ _ : k2 ≤ j.2))
    -- Sign case analysis: (++)(++) or (--)(--); mixed cases contradict hdeg.
    have hcond : InvCond (max p r, min q s) (k1, k2) := by
      rcases hi.1 with hi_pos | hi_neg
      · -- i positive
        have hi2_pos : 0 < i.2 := hi_pos.trans hi_non
        rcases hj.1 with hj_pos | hj_neg
        · -- (++)(++)
          have hj2_pos : 0 < j.2 := hj_pos.trans hj_non
          have hk1_pos : 0 < k1 := lt_max_of_lt_left hi_pos
          have hk2_pos : 0 < k2 := lt_min hi2_pos hj2_pos
          refine ⟨Or.inl hk1_pos, ?_, ?_⟩
          · -- max p r < 1/k2
            have h_i2_inv : (1 : ℚ) / i.2 ≤ 1 / k2 :=
              one_div_le_one_div_of_le hk2_pos (min_le_left _ _)
            have h_j2_inv : (1 : ℚ) / j.2 ≤ 1 / k2 :=
              one_div_le_one_div_of_le hk2_pos (min_le_right _ _)
            exact max_lt (lt_of_lt_of_le hi.2.1 h_i2_inv)
              (lt_of_lt_of_le hj.2.1 h_j2_inv)
          · -- 1/k1 < min q s
            have h_i1_inv : (1 : ℚ) / k1 ≤ 1 / i.1 :=
              one_div_le_one_div_of_le hi_pos (le_max_left _ _)
            have h_j1_inv : (1 : ℚ) / k1 ≤ 1 / j.1 :=
              one_div_le_one_div_of_le hj_pos (le_max_right _ _)
            exact lt_min (lt_of_le_of_lt h_i1_inv hi.2.2)
              (lt_of_le_of_lt h_j1_inv hj.2.2)
        · -- (++)(--): impossible. k1 ≥ i.1 > 0, k2 ≤ j.2 < 0 → k2 < k1. ⊥.
          exfalso
          have h_k1_pos : 0 < k1 := lt_of_lt_of_le hi_pos (le_max_left _ _)
          have h_k2_neg : k2 < 0 := lt_of_le_of_lt (min_le_right _ _) hj_neg
          linarith
      · -- i negative
        have hi1_neg : i.1 < 0 := hi_non.trans hi_neg
        rcases hj.1 with hj_pos | hj_neg
        · -- (--)(++): impossible. Symmetric.
          exfalso
          have h_k1_pos : 0 < k1 := lt_of_lt_of_le hj_pos (le_max_right _ _)
          have h_k2_neg : k2 < 0 := lt_of_le_of_lt (min_le_left _ _) hi_neg
          linarith
        · -- (--)(--)
          have hj1_neg : j.1 < 0 := hj_non.trans hj_neg
          have hk1_neg : k1 < 0 := max_lt hi1_neg hj1_neg
          have hk2_neg : k2 < 0 := lt_of_le_of_lt (min_le_left _ _) hi_neg
          refine ⟨Or.inr hk2_neg, ?_, ?_⟩
          · -- max p r < 1/k2 (k2 negative)
            have h_i2_inv : (1 : ℚ) / i.2 ≤ 1 / k2 :=
              one_div_le_one_div_neg hi_neg (min_le_left _ _)
            have h_j2_inv : (1 : ℚ) / j.2 ≤ 1 / k2 :=
              one_div_le_one_div_neg hj_neg (min_le_right _ _)
            exact max_lt (lt_of_lt_of_le hi.2.1 h_i2_inv)
              (lt_of_lt_of_le hj.2.1 h_j2_inv)
          · -- 1/k1 < min q s (k1 negative)
            have h_i1_inv : (1 : ℚ) / k1 ≤ 1 / i.1 :=
              one_div_le_one_div_neg hk1_neg (le_max_left _ _)
            have h_j1_inv : (1 : ℚ) / k1 ≤ 1 / j.1 :=
              one_div_le_one_div_neg hk1_neg (le_max_right _ _)
            exact lt_min (lt_of_le_of_lt h_i1_inv hi.2.2)
              (lt_of_le_of_lt h_j1_inv hj.2.2)
    have hle := SigmaCompleteLattice.le_σiSup
      (fun (ab : RealGen) =>
        if InvCond (max p r, min q s) ab then gen ab.1 ab.2 else (⊥ : Reals))
      (k1, k2)
    calc gen k1 k2
        = (if InvCond (max p r, min q s) (k1, k2) then gen (k1, k2).1 (k1, k2).2
            else (⊥ : Reals)) := (if_pos hcond).symm
      _ ≤ _ := hle
  · -- RHS ≤ LHS: each (a, b) with merged InvCond satisfies both individual InvConds.
    unfold invFun
    apply SigmaCompleteLattice.σiSup_le; intro ab
    by_cases hcond : InvCond (max p r, min q s) ab
    swap; · simp [hcond]
    rw [if_pos hcond]
    obtain ⟨hAvoid, h1, h2⟩ := hcond
    have hp : (p : ℚ) < 1 / ab.2 := lt_of_le_of_lt (le_max_left p r) h1
    have hr : (r : ℚ) < 1 / ab.2 := lt_of_le_of_lt (le_max_right p r) h1
    have hq : (1 : ℚ) / ab.1 < q := lt_of_lt_of_le h2 (min_le_left q s)
    have hs : (1 : ℚ) / ab.1 < s := lt_of_lt_of_le h2 (min_le_right q s)
    have hcond_p : InvCond (p, q) ab := ⟨hAvoid, hp, hq⟩
    have hcond_r : InvCond (r, s) ab := ⟨hAvoid, hr, hs⟩
    have hle_p := SigmaCompleteLattice.le_σiSup
      (fun (ab' : RealGen) =>
        if InvCond (p, q) ab' then gen ab'.1 ab'.2 else (⊥ : Reals)) ab
    have hle_r := SigmaCompleteLattice.le_σiSup
      (fun (ab' : RealGen) =>
        if InvCond (r, s) ab' then gen ab'.1 ab'.2 else (⊥ : Reals)) ab
    have hp_le : gen ab.1 ab.2 ≤ SigmaCompleteLattice.σiSup
        (fun (ab' : RealGen) =>
          if InvCond (p, q) ab' then gen ab'.1 ab'.2 else (⊥ : Reals)) := by
      calc gen ab.1 ab.2
          = (if InvCond (p, q) ab then gen ab.1 ab.2 else (⊥ : Reals)) :=
            (if_pos hcond_p).symm
        _ ≤ _ := hle_p
    have hr_le : gen ab.1 ab.2 ≤ SigmaCompleteLattice.σiSup
        (fun (ab' : RealGen) =>
          if InvCond (r, s) ab' then gen ab'.1 ab'.2 else (⊥ : Reals)) := by
      calc gen ab.1 ab.2
          = (if InvCond (r, s) ab then gen ab.1 ab.2 else (⊥ : Reals)) :=
            (if_pos hcond_r).symm
        _ ≤ _ := hle_r
    exact le_inf hp_le hr_le

/-! ### R3 (interpolation)

`invFun (p, q) = ⋁σ over (p', q') interpolant of invFun (p', q')`.

Proof: each `(a, b)` with `InvCond (p, q)` has `p < 1/b` and `1/a < q` strict.
By rational density pick `p' ∈ (p, min(1/b, q))` and `q' ∈ (max(1/a, p'), q)`;
these give `InvCond (p', q')` and the interpolant condition. The reverse
direction is monotonicity. -/

theorem invFun_R3 (p q : ℚ) :
    FreeσFrame.lift invFun (formalInterval p q) =
      FreeσFrame.lift invFun
        (SigmaCompleteLattice.σiSup (fun (b : RealGen) =>
          if p < b.1 ∧ b.1 < b.2 ∧ b.2 < q then FreeσFrame.unit b else ⊥)) := by
  rw [show formalInterval p q = FreeσFrame.unit (p, q) from rfl,
      lift_invFun_unit, SigmaFrameHom.map_σiSup]
  -- Simplify RHS body.
  have hbody : (fun b : RealGen =>
      FreeσFrame.lift invFun (if p < b.1 ∧ b.1 < b.2 ∧ b.2 < q
        then FreeσFrame.unit b else (⊥ : FreeσFrame RealGen))) =
      (fun b : RealGen =>
        if p < b.1 ∧ b.1 < b.2 ∧ b.2 < q
          then invFun b else (⊥ : Reals)) := by
    funext b
    by_cases hb : p < b.1 ∧ b.1 < b.2 ∧ b.2 < q
    · rw [if_pos hb, if_pos hb, lift_invFun_unit]
    · rw [if_neg hb, if_neg hb, SigmaFrameHom.map_bot]
  rw [hbody]
  apply le_antisymm
  · -- LHS ≤ RHS: each (a, b) with InvCond (p, q) finds interpolant.
    unfold invFun
    apply SigmaCompleteLattice.σiSup_le; intro ab
    by_cases hcond : InvCond (p, q) ab
    swap; · simp [hcond]
    rw [if_pos hcond]
    obtain ⟨hAvoid, h_p_b, h_a_q⟩ := hcond
    -- Handle degeneracy.
    by_cases hdeg : ab.2 ≤ ab.1
    · rw [gen_eq_bot_of_ge hdeg]; exact bot_le
    push_neg at hdeg
    -- 1/ab.2 < 1/ab.1 by sign-aware monotonicity.
    have h_inv_order : (1 : ℚ) / ab.2 < 1 / ab.1 :=
      one_div_b_lt_one_div_a hdeg hAvoid
    -- Pick rationals p' ∈ (p, 1/ab.2), q' ∈ (1/ab.1, q).
    obtain ⟨p', hp_p', hp'_lt⟩ := exists_rat_btwn
      (show (p : ℝ) < ((1 / ab.2 : ℚ) : ℝ) by exact_mod_cast h_p_b)
    obtain ⟨q', hq'_lt, hq_q'⟩ := exists_rat_btwn
      (show (((1 / ab.1 : ℚ) : ℝ)) < q by exact_mod_cast h_a_q)
    have hp_lt_p' : p < p' := by exact_mod_cast hp_p'
    have hp'_lt_b : p' < 1 / ab.2 := by exact_mod_cast hp'_lt
    have hq'_lt_q : q' < q := by exact_mod_cast hq_q'
    have h_a_lt_q' : 1 / ab.1 < q' := by exact_mod_cast hq'_lt
    have hp'_lt_q' : p' < q' :=
      hp'_lt_b.trans (h_inv_order.trans h_a_lt_q')
    -- InvCond (p', q') ab.
    have hcond' : InvCond (p', q') ab := ⟨hAvoid, hp'_lt_b, h_a_lt_q'⟩
    -- gen ab ≤ invFun (p', q')
    have h_gen_le : gen ab.1 ab.2 ≤ invFun (p', q') := by
      unfold invFun
      have hle := SigmaCompleteLattice.le_σiSup
        (fun (ab' : RealGen) =>
          if InvCond (p', q') ab' then gen ab'.1 ab'.2 else (⊥ : Reals)) ab
      calc gen ab.1 ab.2
          = (if InvCond (p', q') ab then gen ab.1 ab.2 else (⊥ : Reals)) :=
            (if_pos hcond').symm
        _ ≤ _ := hle
    -- invFun (p', q') ≤ σiSup over interpolants.
    have h_interp : p < (p', q').1 ∧ (p', q').1 < (p', q').2 ∧ (p', q').2 < q :=
      ⟨hp_lt_p', hp'_lt_q', hq'_lt_q⟩
    have hle_interp := SigmaCompleteLattice.le_σiSup
      (fun (b : RealGen) =>
        if p < b.1 ∧ b.1 < b.2 ∧ b.2 < q then invFun b else (⊥ : Reals)) (p', q')
    have h_invfun_le : invFun (p', q') ≤ SigmaCompleteLattice.σiSup
        (fun b : RealGen =>
          if p < b.1 ∧ b.1 < b.2 ∧ b.2 < q then invFun b else (⊥ : Reals)) := by
      calc invFun (p', q')
          = (if p < (p', q').1 ∧ (p', q').1 < (p', q').2 ∧ (p', q').2 < q
              then invFun (p', q') else (⊥ : Reals)) := (if_pos h_interp).symm
        _ ≤ _ := hle_interp
    exact h_gen_le.trans h_invfun_le
  · -- RHS ≤ LHS: each interpolant + each (a, b) with InvCond (p', q') gives InvCond (p, q).
    apply SigmaCompleteLattice.σiSup_le; intro b
    by_cases hb : p < b.1 ∧ b.1 < b.2 ∧ b.2 < q
    swap; · simp [hb]
    rw [if_pos hb]
    obtain ⟨hpb1, _, hb2q⟩ := hb
    -- invFun (b.1, b.2) ≤ invFun (p, q).
    unfold invFun
    apply SigmaCompleteLattice.σiSup_le; intro ab
    by_cases hcond : InvCond b ab
    swap; · simp [hcond]
    rw [if_pos hcond]
    obtain ⟨hAvoid, h_b1_b, h_a_b2⟩ := hcond
    have h_p_b : p < 1 / ab.2 := hpb1.trans h_b1_b
    have h_a_q : 1 / ab.1 < q := h_a_b2.trans hb2q
    have hcond' : InvCond (p, q) ab := ⟨hAvoid, h_p_b, h_a_q⟩
    have hle := SigmaCompleteLattice.le_σiSup
      (fun (ab' : RealGen) =>
        if InvCond (p, q) ab' then gen ab'.1 ab'.2 else (⊥ : Reals)) ab
    calc gen ab.1 ab.2
        = (if InvCond (p, q) ab then gen ab.1 ab.2 else (⊥ : Reals)) :=
          (if_pos hcond').symm
      _ ≤ _ := hle

/-! ### R2 (overlap union)

`invFun (p, q) ⊔ invFun (r, s) = invFun (p, s)` for `p ≤ r < q ≤ s`.

**Forward (LHS ≤ RHS)**: each `(a, b)` with `InvCond (p, q)` (resp. `(r, s)`)
has `InvCond (p, s)` by tube widening (`q ≤ s`, `p ≤ r`).

**Backward (RHS ≤ LHS)**: case split on `(a, b)`.
- **Case A**: `1/a < q`. Then `InvCond (p, q) (a, b)`.
- **Case B**: `r < 1/b`. Then `InvCond (r, s) (a, b)`.
- **Case C**: `1/a ≥ q ∧ 1/b ≤ r`. Split via R2 in `Reals` at rational
  `y, x ∈ (1/q, 1/r)` (non-empty since `r < q` implies `1/q < 1/r` for
  matching signs). Both pieces fit one of `InvCond (p, q)` or `InvCond (r, s)`. -/

theorem invFun_R2 (p q r s : ℚ) (h₁ : p ≤ r) (h₂ : r < q) (h₃ : q ≤ s) :
    FreeσFrame.lift invFun (formalInterval p q ⊔ formalInterval r s) =
      FreeσFrame.lift invFun (formalInterval p s) := by
  rw [show formalInterval p q = FreeσFrame.unit (p, q) from rfl,
      show formalInterval r s = FreeσFrame.unit (r, s) from rfl,
      show formalInterval p s = FreeσFrame.unit (p, s) from rfl,
      SigmaFrameHom.map_sup, lift_invFun_unit, lift_invFun_unit, lift_invFun_unit]
  apply le_antisymm
  · -- LHS ≤ RHS: tube widening.
    apply sup_le
    · unfold invFun
      apply SigmaCompleteLattice.σiSup_le; intro ab
      by_cases hcond : InvCond (p, q) ab
      swap; · simp [hcond]
      rw [if_pos hcond]
      obtain ⟨hAvoid, hpb, haq⟩ := hcond
      have has : (1 : ℚ) / ab.1 < s := haq.trans_le h₃
      have hcond' : InvCond (p, s) ab := ⟨hAvoid, hpb, has⟩
      have hle := SigmaCompleteLattice.le_σiSup
        (fun (ab' : RealGen) =>
          if InvCond (p, s) ab' then gen ab'.1 ab'.2 else (⊥ : Reals)) ab
      calc gen ab.1 ab.2
          = (if InvCond (p, s) ab then gen ab.1 ab.2 else (⊥ : Reals)) :=
            (if_pos hcond').symm
        _ ≤ _ := hle
    · unfold invFun
      apply SigmaCompleteLattice.σiSup_le; intro ab
      by_cases hcond : InvCond (r, s) ab
      swap; · simp [hcond]
      rw [if_pos hcond]
      obtain ⟨hAvoid, hrb, has⟩ := hcond
      have hpb : (p : ℚ) < 1 / ab.2 := lt_of_le_of_lt h₁ hrb
      have hcond' : InvCond (p, s) ab := ⟨hAvoid, hpb, has⟩
      have hle := SigmaCompleteLattice.le_σiSup
        (fun (ab' : RealGen) =>
          if InvCond (p, s) ab' then gen ab'.1 ab'.2 else (⊥ : Reals)) ab
      calc gen ab.1 ab.2
          = (if InvCond (p, s) ab then gen ab.1 ab.2 else (⊥ : Reals)) :=
            (if_pos hcond').symm
        _ ≤ _ := hle
  · -- RHS ≤ LHS: case split (A, B, C).
    unfold invFun
    apply SigmaCompleteLattice.σiSup_le; intro ab
    by_cases hcond : InvCond (p, s) ab
    swap; · simp [hcond]
    rw [if_pos hcond]
    obtain ⟨hAvoid, hpb, has⟩ := hcond
    -- Handle degeneracy.
    by_cases hdeg : ab.2 ≤ ab.1
    · rw [gen_eq_bot_of_ge hdeg]; exact bot_le
    push_neg at hdeg
    -- Case A: 1/ab.1 < q. → invFun (p, q).
    by_cases hA : (1 : ℚ) / ab.1 < q
    · have hcond_A : InvCond (p, q) ab := ⟨hAvoid, hpb, hA⟩
      apply le_sup_of_le_left
      have hle := SigmaCompleteLattice.le_σiSup
        (fun (ab' : RealGen) =>
          if InvCond (p, q) ab' then gen ab'.1 ab'.2 else (⊥ : Reals)) ab
      calc gen ab.1 ab.2
          = (if InvCond (p, q) ab then gen ab.1 ab.2 else (⊥ : Reals)) :=
            (if_pos hcond_A).symm
        _ ≤ _ := hle
    -- Case B: r < 1/ab.2. → invFun (r, s).
    by_cases hB : r < (1 : ℚ) / ab.2
    · have hcond_B : InvCond (r, s) ab := ⟨hAvoid, hB, has⟩
      apply le_sup_of_le_right
      have hle := SigmaCompleteLattice.le_σiSup
        (fun (ab' : RealGen) =>
          if InvCond (r, s) ab' then gen ab'.1 ab'.2 else (⊥ : Reals)) ab
      calc gen ab.1 ab.2
          = (if InvCond (r, s) ab then gen ab.1 ab.2 else (⊥ : Reals)) :=
            (if_pos hcond_B).symm
        _ ≤ _ := hle
    -- Case C: 1/ab.1 ≥ q AND 1/ab.2 ≤ r. Split via R2 in Reals.
    push_neg at hA hB
    -- We have (in the order convenient for linarith): h_q_le_a : q ≤ 1/ab.1 and h_b_le_r : 1/ab.2 ≤ r.
    have h_q_le_a : q ≤ (1 : ℚ) / ab.1 := hA
    have h_b_le_r : (1 : ℚ) / ab.2 ≤ r := hB
    -- Helper: in either sign case, given y, x with the right bounds, we conclude.
    -- Split by AvoidsZero of (a, b).
    rcases hAvoid with h_a_pos | h_b_neg
    · -- (++) case: 0 < ab.1 < ab.2, q > 0, r > 0.
      have h_b_pos : (0 : ℚ) < ab.2 := h_a_pos.trans hdeg
      have h_inv_a_pos : (0 : ℚ) < 1 / ab.1 := by positivity
      have h_inv_b_pos : (0 : ℚ) < 1 / ab.2 := by positivity
      have h_r_pos : (0 : ℚ) < r := lt_of_lt_of_le h_inv_b_pos h_b_le_r
      have h_q_pos : (0 : ℚ) < q := h_r_pos.trans h₂
      have h_inv_q_pos : (0 : ℚ) < 1 / q := by positivity
      have h_inv_r_pos : (0 : ℚ) < 1 / r := by positivity
      have h_invq_lt_invr : (1 : ℚ) / q < 1 / r := one_div_lt_one_div_of_lt h_r_pos h₂
      have h_a_le_invq : ab.1 ≤ 1 / q := (le_one_div h_q_pos h_a_pos).mp h_q_le_a
      have h_invr_le_b : (1 : ℚ) / r ≤ ab.2 :=
        (one_div_le h_r_pos h_b_pos).mpr h_b_le_r
      -- Pick y, x ∈ (1/q, 1/r) with y < x.
      set δ : ℚ := (1 / r - 1 / q) / 4 with hδ_def
      have hδ_pos : (0 : ℚ) < δ := by rw [hδ_def]; linarith
      set y : ℚ := 1 / q + δ with hy_def
      set x : ℚ := 1 / r - δ with hx_def
      have hy_gt_invq : (1 : ℚ) / q < y := by rw [hy_def]; linarith
      have hy_lt_invr : y < 1 / r := by rw [hy_def, hδ_def]; linarith
      have hx_lt_invr : x < 1 / r := by rw [hx_def]; linarith
      have hyx : y < x := by rw [hy_def, hx_def, hδ_def]; linarith
      have h_y_pos : (0 : ℚ) < y := h_inv_q_pos.trans hy_gt_invq
      have h_x_pos : (0 : ℚ) < x := h_inv_q_pos.trans (hy_gt_invq.trans hyx)
      have hay : ab.1 < y := lt_of_le_of_lt h_a_le_invq hy_gt_invq
      have hxb : x < ab.2 := lt_of_lt_of_le hx_lt_invr h_invr_le_b
      -- 1/x > r (since x < 1/r and both positive)
      have h_r_lt_invx : r < 1 / x := by
        rw [show r = 1 / (1 / r) from (one_div_one_div r).symm]
        exact one_div_lt_one_div_of_lt h_x_pos hx_lt_invr
      have h_invy_lt_q : (1 : ℚ) / y < q := by
        rw [show q = 1 / (1 / q) from (one_div_one_div q).symm]
        exact one_div_lt_one_div_of_lt h_inv_q_pos hy_gt_invq
      have hcond_ax : InvCond (r, s) (ab.1, x) :=
        ⟨Or.inl h_a_pos, h_r_lt_invx, has⟩
      have hcond_yb : InvCond (p, q) (y, ab.2) :=
        ⟨Or.inl h_y_pos, hpb, h_invy_lt_q⟩
      have h_gen_split : gen ab.1 ab.2 = gen ab.1 x ⊔ gen y ab.2 :=
        (gen_sup_gen (le_of_lt hay) hyx (le_of_lt hxb)).symm
      have h_ax_le : gen ab.1 x ≤ SigmaCompleteLattice.σiSup
          (fun (ab' : RealGen) =>
            if InvCond (r, s) ab' then gen ab'.1 ab'.2 else (⊥ : Reals)) := by
        have hle := SigmaCompleteLattice.le_σiSup
          (fun (ab' : RealGen) =>
            if InvCond (r, s) ab' then gen ab'.1 ab'.2 else (⊥ : Reals)) (ab.1, x)
        calc gen ab.1 x
            = (if InvCond (r, s) (ab.1, x) then gen (ab.1, x).1 (ab.1, x).2
                else (⊥ : Reals)) := (if_pos hcond_ax).symm
          _ ≤ _ := hle
      have h_yb_le : gen y ab.2 ≤ SigmaCompleteLattice.σiSup
          (fun (ab' : RealGen) =>
            if InvCond (p, q) ab' then gen ab'.1 ab'.2 else (⊥ : Reals)) := by
        have hle := SigmaCompleteLattice.le_σiSup
          (fun (ab' : RealGen) =>
            if InvCond (p, q) ab' then gen ab'.1 ab'.2 else (⊥ : Reals)) (y, ab.2)
        calc gen y ab.2
            = (if InvCond (p, q) (y, ab.2) then gen (y, ab.2).1 (y, ab.2).2
                else (⊥ : Reals)) := (if_pos hcond_yb).symm
          _ ≤ _ := hle
      rw [h_gen_split]
      exact sup_le (le_sup_of_le_right h_ax_le) (le_sup_of_le_left h_yb_le)
    · -- (--) case: ab.1 < ab.2 < 0, q < 0, r < 0. Symmetric.
      have h_a_neg : ab.1 < 0 := hdeg.trans h_b_neg
      have h_inv_a_neg : (1 : ℚ) / ab.1 < 0 := by
        rw [one_div]; exact inv_lt_zero.mpr h_a_neg
      have h_inv_b_neg : (1 : ℚ) / ab.2 < 0 := by
        rw [one_div]; exact inv_lt_zero.mpr h_b_neg
      have h_q_neg : q < 0 := lt_of_le_of_lt h_q_le_a h_inv_a_neg
      have h_r_neg : r < 0 := h₂.trans h_q_neg
      have h_inv_q_neg : (1 : ℚ) / q < 0 := by
        rw [one_div]; exact inv_lt_zero.mpr h_q_neg
      have h_inv_r_neg : (1 : ℚ) / r < 0 := by
        rw [one_div]; exact inv_lt_zero.mpr h_r_neg
      have h_invq_lt_invr : (1 : ℚ) / q < 1 / r := one_div_lt_one_div_neg h_q_neg h₂
      have h_a_le_invq : ab.1 ≤ 1 / q :=
        (le_one_div_of_neg h_q_neg h_a_neg).mp h_q_le_a
      have h_invr_le_b : (1 : ℚ) / r ≤ ab.2 :=
        (one_div_le_of_neg h_r_neg h_b_neg).mpr h_b_le_r
      set δ : ℚ := (1 / r - 1 / q) / 4 with hδ_def
      have hδ_pos : (0 : ℚ) < δ := by rw [hδ_def]; linarith
      set y : ℚ := 1 / q + δ with hy_def
      set x : ℚ := 1 / r - δ with hx_def
      have hy_gt_invq : (1 : ℚ) / q < y := by rw [hy_def]; linarith
      have hy_lt_invr : y < 1 / r := by rw [hy_def, hδ_def]; linarith
      have hx_lt_invr : x < 1 / r := by rw [hx_def]; linarith
      have hyx : y < x := by rw [hy_def, hx_def, hδ_def]; linarith
      have h_y_neg : y < 0 := lt_trans hy_lt_invr h_inv_r_neg
      have h_x_neg : x < 0 := lt_trans hx_lt_invr h_inv_r_neg
      have hay : ab.1 < y := lt_of_le_of_lt h_a_le_invq hy_gt_invq
      have hxb : x < ab.2 := lt_of_lt_of_le hx_lt_invr h_invr_le_b
      have h_r_lt_invx : r < 1 / x := by
        rw [show r = 1 / (1 / r) from (one_div_one_div r).symm]
        exact one_div_lt_one_div_neg h_inv_r_neg hx_lt_invr
      have h_invy_lt_q : (1 : ℚ) / y < q := by
        rw [show q = 1 / (1 / q) from (one_div_one_div q).symm]
        exact one_div_lt_one_div_neg h_y_neg hy_gt_invq
      have hcond_ax : InvCond (r, s) (ab.1, x) :=
        ⟨Or.inr h_x_neg, h_r_lt_invx, has⟩
      have hcond_yb : InvCond (p, q) (y, ab.2) :=
        ⟨Or.inr h_b_neg, hpb, h_invy_lt_q⟩
      have h_gen_split : gen ab.1 ab.2 = gen ab.1 x ⊔ gen y ab.2 :=
        (gen_sup_gen (le_of_lt hay) hyx (le_of_lt hxb)).symm
      have h_ax_le : gen ab.1 x ≤ SigmaCompleteLattice.σiSup
          (fun (ab' : RealGen) =>
            if InvCond (r, s) ab' then gen ab'.1 ab'.2 else (⊥ : Reals)) := by
        have hle := SigmaCompleteLattice.le_σiSup
          (fun (ab' : RealGen) =>
            if InvCond (r, s) ab' then gen ab'.1 ab'.2 else (⊥ : Reals)) (ab.1, x)
        calc gen ab.1 x
            = (if InvCond (r, s) (ab.1, x) then gen (ab.1, x).1 (ab.1, x).2
                else (⊥ : Reals)) := (if_pos hcond_ax).symm
          _ ≤ _ := hle
      have h_yb_le : gen y ab.2 ≤ SigmaCompleteLattice.σiSup
          (fun (ab' : RealGen) =>
            if InvCond (p, q) ab' then gen ab'.1 ab'.2 else (⊥ : Reals)) := by
        have hle := SigmaCompleteLattice.le_σiSup
          (fun (ab' : RealGen) =>
            if InvCond (p, q) ab' then gen ab'.1 ab'.2 else (⊥ : Reals)) (y, ab.2)
        calc gen y ab.2
            = (if InvCond (p, q) (y, ab.2) then gen (y, ab.2).1 (y, ab.2).2
                else (⊥ : Reals)) := (if_pos hcond_yb).symm
          _ ≤ _ := hle
      rw [h_gen_split]
      exact sup_le (le_sup_of_le_right h_ax_le) (le_sup_of_le_left h_yb_le)

/-! ### `Reals.nonzero` and the nowhere-zero predicate

`Reals.nonzero : Reals` represents the open complement of `{0}`, i.e., the
σiSup over all rational intervals of `invFun`. By design `invFun` fails R4,
so `Reals.nonzero ≠ ⊤` in `Reals` (this is the structural obstruction).

For `f : C X = Reals →σ X`, `f` is **nowhere zero** when
`f Reals.nonzero = ⊤`. Composing such `f` with `invFun` rescues R4:
`σiSup over (p, q) of f(invFun(p, q)) = f(σiSup over (p, q) of invFun(p, q))
= f(Reals.nonzero) = ⊤`. Hence `Reals.lift (fun pq => f (invFun pq))`
defines a σ-frame hom, the pointfree `C.inv f`. -/

/-- The "open complement of 0" in `Reals`: σiSup over all rational intervals
of `invFun`. Classically this is the open set `ℝ \ {0}`. -/
noncomputable def nonzero : Reals :=
  SigmaCompleteLattice.σiSup (fun (pq : RealGen) => invFun pq)

/-- A σ-frame hom `f : Reals →σ X` is **nowhere zero** when its image of the
open `ℝ \ {0}` (i.e., `Reals.nonzero`) is everything. Classically this means
`f` does not take the value 0 anywhere on `X`. -/
def NowhereZero {X : Type u} [SigmaFrame X] (f : Reals →σ X) : Prop :=
  f nonzero = ⊤

end Reals
