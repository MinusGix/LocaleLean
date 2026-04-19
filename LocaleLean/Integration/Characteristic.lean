/-
Copyright (c) 2026 LocaleLean contributors. All rights reserved.
Released under Apache 2.0 license.
-/
import LocaleLean.Integration.Clopen
import LocaleLean.Reals
import LocaleLean.Reals.Continuous
import LocaleLean.Reals.Add
import LocaleLean.Reals.AddOps
import LocaleLean.Reals.MulOps
import LocaleLean.Reals.Algebra
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Algebra.Order.Field.Rat

/-!
# Characteristic σ-frame hom of a clopen element

For a clopen element `S : Clopen X` of a σ-frame `X` (so `S.elt` and
`S.compl` are complementary), the **characteristic function**
`χ S : Reals →σ X` is the pointfree analog of the classical indicator
`𝟙_S : X' → {0, 1}`.

On rational-interval generators:

```
χ S (gen p q) = (if p < 1 ∧ 1 < q then S.elt else ⊥) ⊔
                (if p < 0 ∧ 0 < q then S.compl else ⊥)
```

— i.e. the preimage of `(p, q)` under `𝟙_S` is `S` when `1 ∈ (p, q)`,
`S^c` when `0 ∈ (p, q)`, their union `⊤` when both, and `⊥` when neither.

Strategy: we factor the generator value through a two-indicator helper
`partialChar x y a b := ⟦a⟧·x ⊔ ⟦b⟧·y`, which only depends on the
complementarity `x ⊓ y = ⊥`. All of `R1–R4` then reduce to algebraic
manipulations on `partialChar`.

## References

* Bernardes, *Lebesgue integration on σ-locales II*, `docs/p2517.pdf`, §2
  (p. 4).
-/

universe u

namespace LocaleLean
namespace Integration

open SigmaCompleteLattice Reals

variable {X : Type u} [SigmaFrame X]

namespace Clopen

/-! ### `partialChar` helper

The two-indicator helper used throughout: `partialChar x y a b` is `x` when
only `a` holds, `y` when only `b` holds, `x ⊔ y` when both, `⊥` when neither.
When `x ⊓ y = ⊥` (e.g. `x = S.elt`, `y = S.compl`), this is the cleanest
shape for case-analysis. -/

section PartialChar

variable (x y : X)

/-- The two-indicator formula driving `charFun`. -/
def partialChar (a b : Prop) [Decidable a] [Decidable b] : X :=
  (if a then x else ⊥) ⊔ (if b then y else ⊥)

@[simp] theorem partialChar_pos_pos (a b : Prop) [ha : Decidable a] [hb : Decidable b]
    (ha' : a) (hb' : b) : partialChar x y a b = x ⊔ y := by
  simp [partialChar, if_pos ha', if_pos hb']

@[simp] theorem partialChar_pos_neg (a b : Prop) [ha : Decidable a] [hb : Decidable b]
    (ha' : a) (hb' : ¬ b) : partialChar x y a b = x := by
  simp [partialChar, if_pos ha', if_neg hb']

@[simp] theorem partialChar_neg_pos (a b : Prop) [ha : Decidable a] [hb : Decidable b]
    (ha' : ¬ a) (hb' : b) : partialChar x y a b = y := by
  simp [partialChar, if_neg ha', if_pos hb']

@[simp] theorem partialChar_neg_neg (a b : Prop) [ha : Decidable a] [hb : Decidable b]
    (ha' : ¬ a) (hb' : ¬ b) : partialChar x y a b = ⊥ := by
  simp [partialChar, if_neg ha', if_neg hb']

/-- `partialChar` is monotone on the indicator propositions (when one-way
implications hold). -/
theorem partialChar_mono {a b c d : Prop}
    [Decidable a] [Decidable b] [Decidable c] [Decidable d]
    (hac : a → c) (hbd : b → d) :
    partialChar x y a b ≤ partialChar x y c d := by
  unfold partialChar
  apply sup_le_sup
  · split_ifs with ha hc
    · exact le_refl _
    · exact (hc (hac ha)).elim
    · exact bot_le
    · exact bot_le
  · split_ifs with hb hd
    · exact le_refl _
    · exact (hd (hbd hb)).elim
    · exact bot_le
    · exact bot_le

/-- The meet identity on `partialChar`: cross-terms vanish when `x ⊓ y = ⊥`. -/
theorem partialChar_inf (hxy : x ⊓ y = ⊥) (a b c d : Prop)
    [Decidable a] [Decidable b] [Decidable c] [Decidable d] :
    partialChar x y a b ⊓ partialChar x y c d =
      partialChar x y (a ∧ c) (b ∧ d) := by
  have hyx : y ⊓ x = ⊥ := by rw [inf_comm]; exact hxy
  unfold partialChar
  rw [_root_.inf_sup_left]
  rw [_root_.inf_sup_right, _root_.inf_sup_right]
  -- Four inf terms; classify each:
  -- (if a then x) ⊓ (if c then x) = if a ∧ c then x else ⊥
  have t1 : (if a then x else (⊥ : X)) ⊓ (if c then x else (⊥ : X)) =
      if a ∧ c then x else ⊥ := by
    by_cases ha : a <;> by_cases hc : c <;> simp [ha, hc]
  -- (if a then x) ⊓ (if d then y) = ⊥
  have t2 : (if a then x else (⊥ : X)) ⊓ (if d then y else (⊥ : X)) = ⊥ := by
    by_cases ha : a
    · by_cases hd : d
      · simp [ha, hd, hxy]
      · simp [hd]
    · simp [ha]
  -- (if b then y) ⊓ (if c then x) = ⊥
  have t3 : (if b then y else (⊥ : X)) ⊓ (if c then x else (⊥ : X)) = ⊥ := by
    by_cases hb : b
    · by_cases hc : c
      · simp [hb, hc, hyx]
      · simp [hc]
    · simp [hb]
  -- (if b then y) ⊓ (if d then y) = if b ∧ d then y else ⊥
  have t4 : (if b then y else (⊥ : X)) ⊓ (if d then y else (⊥ : X)) =
      if b ∧ d then y else ⊥ := by
    by_cases hb : b <;> by_cases hd : d <;> simp [hb, hd]
  rw [t1, t2, t3, t4, sup_bot_eq, bot_sup_eq]

/-- Join identity on `partialChar`: indicators disjoin independently. No
`x ⊓ y = ⊥` hypothesis needed. -/
theorem partialChar_sup (a b c d : Prop)
    [Decidable a] [Decidable b] [Decidable c] [Decidable d] :
    partialChar x y a b ⊔ partialChar x y c d =
      partialChar x y (a ∨ c) (b ∨ d) := by
  unfold partialChar
  -- Rearrange pairs: (A₁ ⊔ B₁) ⊔ (A₂ ⊔ B₂) = (A₁ ⊔ A₂) ⊔ (B₁ ⊔ B₂).
  rw [sup_sup_sup_comm]
  have hx : (if a then x else (⊥ : X)) ⊔ (if c then x else (⊥ : X)) =
      if a ∨ c then x else ⊥ := by
    by_cases ha : a <;> by_cases hc : c <;> simp [ha, hc]
  have hy : (if b then y else (⊥ : X)) ⊔ (if d then y else (⊥ : X)) =
      if b ∨ d then y else ⊥ := by
    by_cases hb : b <;> by_cases hd : d <;> simp [hb, hd]
  rw [hx, hy]

end PartialChar

/-! ### Value on generators via `partialChar` -/

/-- The value of `χ S` on a rational-interval generator `(p, q) : RealGen`. -/
def charFun (S : Clopen X) : RealGen → X := fun pq =>
  partialChar S.elt S.compl (pq.1 < 1 ∧ 1 < pq.2) (pq.1 < 0 ∧ 0 < pq.2)

@[simp] theorem charFun_apply (S : Clopen X) (p q : ℚ) :
    S.charFun (p, q) =
      partialChar S.elt S.compl (p < 1 ∧ 1 < q) (p < 0 ∧ 0 < q) := rfl

theorem lift_charFun_unit (S : Clopen X) (pq : RealGen) :
    FreeσFrame.lift (M := X) S.charFun (FreeσFrame.unit pq) =
      partialChar S.elt S.compl (pq.1 < 1 ∧ 1 < pq.2) (pq.1 < 0 ∧ 0 < pq.2) := by
  rw [FreeσFrame.lift_unit]; rfl

/-! ### R4: intervals exhaust -/

private theorem charFun_R4 (S : Clopen X) :
    FreeσFrame.lift (M := X) S.charFun (⊤ : FreeσFrame RealGen) =
      FreeσFrame.lift S.charFun
        (σiSup (fun (pq : RealGen) => FreeσFrame.unit pq)) := by
  rw [map_top, SigmaFrameHom.map_σiSup]
  apply le_antisymm
  · -- Pick `(-1, 2)`: both 0 and 1 lie in `(-1, 2)`, so charFun = `S.elt ⊔ S.compl = ⊤`.
    have hle := le_σiSup
      (fun pq : RealGen =>
        FreeσFrame.lift (M := X) S.charFun (FreeσFrame.unit pq)) (-1, 2)
    rw [lift_charFun_unit] at hle
    have h0 : ((-1 : ℚ) < 0 ∧ (0 : ℚ) < 2) := by norm_num
    have h1 : ((-1 : ℚ) < 1 ∧ (1 : ℚ) < 2) := by norm_num
    rw [partialChar_pos_pos _ _ _ _ h1 h0, S.isCompl'.codisjoint.eq_top] at hle
    exact hle
  · exact le_top

/-! ### R1: meet-of-intervals -/

private theorem charFun_R1 (S : Clopen X) (p q r s : ℚ) :
    FreeσFrame.lift (M := X) S.charFun
        (formalInterval p q ⊓ formalInterval r s) =
      FreeσFrame.lift S.charFun (formalInterval (max p r) (min q s)) := by
  rw [show formalInterval p q = FreeσFrame.unit (p, q) from rfl,
      show formalInterval r s = FreeσFrame.unit (r, s) from rfl,
      show formalInterval (max p r) (min q s) =
        FreeσFrame.unit (max p r, min q s) from rfl,
      SigmaFrameHom.map_inf, lift_charFun_unit, lift_charFun_unit,
      lift_charFun_unit]
  rw [partialChar_inf _ _ S.isCompl'.disjoint.eq_bot]
  congr 1
  · -- Condition equivalence: (p<1 ∧ 1<q) ∧ (r<1 ∧ 1<s) ↔ max p r < 1 ∧ 1 < min q s.
    apply propext
    constructor
    · rintro ⟨⟨h1, h2⟩, ⟨h3, h4⟩⟩
      exact ⟨max_lt h1 h3, lt_min h2 h4⟩
    · rintro ⟨h1, h2⟩
      refine ⟨⟨(max_lt_iff.mp h1).1, (lt_min_iff.mp h2).1⟩,
              ⟨(max_lt_iff.mp h1).2, (lt_min_iff.mp h2).2⟩⟩
  · apply propext
    constructor
    · rintro ⟨⟨h1, h2⟩, ⟨h3, h4⟩⟩
      exact ⟨max_lt h1 h3, lt_min h2 h4⟩
    · rintro ⟨h1, h2⟩
      refine ⟨⟨(max_lt_iff.mp h1).1, (lt_min_iff.mp h2).1⟩,
              ⟨(max_lt_iff.mp h1).2, (lt_min_iff.mp h2).2⟩⟩

/-! ### R2: overlap union -/

private theorem charFun_R2 (S : Clopen X) (p q r s : ℚ)
    (h₁ : p ≤ r) (h₂ : r < q) (h₃ : q ≤ s) :
    FreeσFrame.lift (M := X) S.charFun
        (formalInterval p q ⊔ formalInterval r s) =
      FreeσFrame.lift S.charFun (formalInterval p s) := by
  rw [show formalInterval p q = FreeσFrame.unit (p, q) from rfl,
      show formalInterval r s = FreeσFrame.unit (r, s) from rfl,
      show formalInterval p s = FreeσFrame.unit (p, s) from rfl,
      SigmaFrameHom.map_sup, lift_charFun_unit, lift_charFun_unit,
      lift_charFun_unit]
  rw [partialChar_sup]
  congr 1
  · -- `(p<1 ∧ 1<q) ∨ (r<1 ∧ 1<s) ↔ (p<1 ∧ 1<s)` under `p ≤ r < q ≤ s`.
    apply propext
    constructor
    · rintro (⟨ha, hb⟩ | ⟨ha, hb⟩)
      · exact ⟨ha, lt_of_lt_of_le hb h₃⟩
      · exact ⟨lt_of_le_of_lt h₁ ha, hb⟩
    · rintro ⟨ha, hb⟩
      by_cases hq : (1 : ℚ) < q
      · exact Or.inl ⟨ha, hq⟩
      · push_neg at hq
        exact Or.inr ⟨lt_of_lt_of_le h₂ hq, hb⟩
  · apply propext
    constructor
    · rintro (⟨ha, hb⟩ | ⟨ha, hb⟩)
      · exact ⟨ha, lt_of_lt_of_le hb h₃⟩
      · exact ⟨lt_of_le_of_lt h₁ ha, hb⟩
    · rintro ⟨ha, hb⟩
      by_cases hq : (0 : ℚ) < q
      · exact Or.inl ⟨ha, hq⟩
      · push_neg at hq
        exact Or.inr ⟨lt_of_lt_of_le h₂ hq, hb⟩

/-! ### Monotonicity of `charFun` in its interval argument -/

/-- `charFun` is antitone in the interval "tighter": narrowing `(p, q)` to
`(p', q')` with `p ≤ p' ≤ q' ≤ q` decreases the value. -/
theorem charFun_mono (S : Clopen X) {p p' q q' : ℚ}
    (hp : p ≤ p') (hq : q' ≤ q) :
    S.charFun (p', q') ≤ S.charFun (p, q) := by
  change partialChar S.elt S.compl (p' < 1 ∧ 1 < q') (p' < 0 ∧ 0 < q') ≤
       partialChar S.elt S.compl (p < 1 ∧ 1 < q) (p < 0 ∧ 0 < q)
  apply partialChar_mono
  · rintro ⟨h1, h2⟩
    exact ⟨lt_of_le_of_lt hp h1, lt_of_lt_of_le h2 hq⟩
  · rintro ⟨h1, h2⟩
    exact ⟨lt_of_le_of_lt hp h1, lt_of_lt_of_le h2 hq⟩

/-! ### R3: interpolation -/

private theorem charFun_R3 (S : Clopen X) (p q : ℚ) :
    FreeσFrame.lift (M := X) S.charFun (formalInterval p q) =
      FreeσFrame.lift S.charFun
        (σiSup (fun (b : RealGen) =>
          if p < b.1 ∧ b.1 < b.2 ∧ b.2 < q then FreeσFrame.unit b else ⊥)) := by
  rw [show formalInterval p q = FreeσFrame.unit (p, q) from rfl,
      lift_charFun_unit, SigmaFrameHom.map_σiSup_if]
  simp_rw [lift_charFun_unit]
  apply le_antisymm
  · -- ≤: expand `partialChar` as `S.elt`-branch ⊔ `S.compl`-branch, produce
    -- density witnesses for each nonempty case.
    change partialChar S.elt S.compl (p < 1 ∧ 1 < q) (p < 0 ∧ 0 < q) ≤ _
    unfold partialChar
    apply sup_le
    · -- `S.elt` branch
      split_ifs with h1
      · obtain ⟨h1a, h1b⟩ := h1
        obtain ⟨r, hpr, hr1⟩ : ∃ c : ℚ, p < c ∧ c < 1 := exists_between h1a
        obtain ⟨t, h1t, htq⟩ : ∃ c : ℚ, 1 < c ∧ c < q := exists_between h1b
        -- b := (r, t): p < r < 1 < t < q, so `r < 1 ∧ 1 < t` holds.
        have hcond : p < (r, t).1 ∧ (r, t).1 < (r, t).2 ∧ (r, t).2 < q :=
          ⟨hpr, lt_trans hr1 h1t, htq⟩
        -- Read off the sup-index at `(r, t)`.
        have hle := le_σiSup
          (fun i : RealGen =>
            if p < i.1 ∧ i.1 < i.2 ∧ i.2 < q then
              (if i.1 < 1 ∧ 1 < i.2 then S.elt else ⊥) ⊔
              (if i.1 < 0 ∧ 0 < i.2 then S.compl else ⊥)
            else (⊥ : X)) (r, t)
        rw [if_pos hcond] at hle
        refine le_trans ?_ hle
        have h_first : (if (r, t).1 < 1 ∧ 1 < (r, t).2 then (S.elt : X) else ⊥) =
            S.elt := if_pos ⟨hr1, h1t⟩
        rw [h_first]
        exact le_sup_left
      · exact bot_le
    · -- `S.compl` branch
      split_ifs with h0
      · obtain ⟨h0a, h0b⟩ := h0
        obtain ⟨r, hpr, hr0⟩ : ∃ c : ℚ, p < c ∧ c < 0 := exists_between h0a
        obtain ⟨t, h0t, htq⟩ : ∃ c : ℚ, 0 < c ∧ c < q := exists_between h0b
        have hcond : p < (r, t).1 ∧ (r, t).1 < (r, t).2 ∧ (r, t).2 < q :=
          ⟨hpr, lt_trans hr0 h0t, htq⟩
        have hle := le_σiSup
          (fun i : RealGen =>
            if p < i.1 ∧ i.1 < i.2 ∧ i.2 < q then
              (if i.1 < 1 ∧ 1 < i.2 then S.elt else ⊥) ⊔
              (if i.1 < 0 ∧ 0 < i.2 then S.compl else ⊥)
            else (⊥ : X)) (r, t)
        rw [if_pos hcond] at hle
        refine le_trans ?_ hle
        have h_second : (if (r, t).1 < 0 ∧ 0 < (r, t).2 then (S.compl : X) else ⊥) =
            S.compl := if_pos ⟨hr0, h0t⟩
        rw [h_second]
        exact le_sup_right
      · exact bot_le
  · -- ≥: each term in the family is ≤ `charFun (p, q)` via `charFun_mono`.
    apply σiSup_cond_le
    rintro b ⟨hpb, hb, hbq⟩
    -- b.1 ≥ p and b.2 ≤ q, so charFun (b.1, b.2) ≤ charFun (p, q).
    exact S.charFun_mono hpb.le hbq.le

/-! ### `charFun` respects R1–R4, hence lifts to `χ` -/

theorem charFun_respects (S : Clopen X) {x y : FreeσFrame RealGen}
    (h : Reals.relation x y) :
    FreeσFrame.lift S.charFun x = FreeσFrame.lift S.charFun y := by
  cases h with
  | R1 p q r s => exact charFun_R1 S p q r s
  | R2 p q r s h₁ h₂ h₃ => exact charFun_R2 S p q r s h₁ h₂ h₃
  | R3 p q => exact charFun_R3 S p q
  | R4 => exact charFun_R4 S

/-! ### The characteristic σ-frame hom `χ` -/

/-- The characteristic function of a clopen `S : Clopen X` as a σ-frame hom
`Reals →σ X`. -/
noncomputable def χ (S : Clopen X) : Reals →σ X :=
  Reals.lift S.charFun S.charFun_respects

@[simp] theorem χ_gen (S : Clopen X) (p q : ℚ) :
    S.χ (gen p q) = S.charFun (p, q) := by
  change Reals.lift S.charFun S.charFun_respects (gen p q) = _
  rw [Reals.lift_gen]

/-! ### Extreme cases: `χ ⊤ = 1`, `χ ⊥ = 0` -/

/-- The characteristic function of the top clopen is the constant `1`. -/
@[simp] theorem χ_top : (⊤ : Clopen X).χ = (1 : Reals.C X) := by
  apply Reals.hom_ext
  intro p q
  rw [χ_gen, charFun_apply]
  change (if p < 1 ∧ 1 < q then (⊤ : X) else ⊥) ⊔
         (if p < 0 ∧ 0 < q then (⊥ : X) else ⊥) =
         (1 : Reals.C X) (gen p q)
  rw [ite_self, sup_bot_eq]
  change _ = (Reals.C.ofReal 1 : Reals.C X) (gen p q)
  by_cases hmem : (p : ℝ) < 1 ∧ 1 < (q : ℝ)
  · rw [Reals.C.ofReal_gen_of_mem 1 p q hmem]
    have : p < 1 ∧ 1 < q := by
      refine ⟨?_, ?_⟩
      · exact_mod_cast hmem.1
      · exact_mod_cast hmem.2
    rw [if_pos this]
  · rw [Reals.C.ofReal_gen_of_not_mem 1 p q hmem]
    have : ¬ (p < 1 ∧ 1 < q) := fun h => hmem (by
      refine ⟨?_, ?_⟩
      · exact_mod_cast h.1
      · exact_mod_cast h.2)
    rw [if_neg this]

/-- The characteristic function of the bottom clopen is the constant `0`. -/
@[simp] theorem χ_bot : (⊥ : Clopen X).χ = (0 : Reals.C X) := by
  apply Reals.hom_ext
  intro p q
  rw [χ_gen, charFun_apply]
  change (if p < 1 ∧ 1 < q then (⊥ : X) else ⊥) ⊔
         (if p < 0 ∧ 0 < q then (⊤ : X) else ⊥) =
         (0 : Reals.C X) (gen p q)
  rw [ite_self, bot_sup_eq]
  change _ = (Reals.C.ofReal 0 : Reals.C X) (gen p q)
  by_cases hmem : (p : ℝ) < 0 ∧ 0 < (q : ℝ)
  · rw [Reals.C.ofReal_gen_of_mem 0 p q hmem]
    have : p < 0 ∧ 0 < q := by
      refine ⟨?_, ?_⟩
      · exact_mod_cast hmem.1
      · exact_mod_cast hmem.2
    rw [if_pos this]
  · rw [Reals.C.ofReal_gen_of_not_mem 0 p q hmem]
    have : ¬ (p < 0 ∧ 0 < q) := fun h => hmem (by
      refine ⟨?_, ?_⟩
      · exact_mod_cast h.1
      · exact_mod_cast h.2)
    rw [if_neg this]

/-! ### Complement: `χ (Sᶜ) = partialChar S.compl S.elt` -/

/-- The characteristic function of the complement clopen swaps `elt` and
`compl` in the `partialChar` formula. -/
@[simp] theorem χ_compl_gen (S : Clopen X) (p q : ℚ) :
    (Sᶜ : Clopen X).χ (gen p q) =
      partialChar S.compl S.elt (p < 1 ∧ 1 < q) (p < 0 ∧ 0 < q) := by
  rw [χ_gen, charFun_apply]
  rfl

/-! ### Note on monotonicity

The naive `S ≤ T → χ S ≤ χ T` in the **pointwise** σ-frame-hom order
(f ≤ g iff ∀ a, f a ≤ g a) **fails** in general: `partialChar` is monotone in
both fields, but `S ≤ T` (i.e. `S.elt ≤ T.elt`) implies `T.compl ≤ S.compl`
(complements flip), so the `S.compl`-branch of `χ S` is strictly larger
than the corresponding `T.compl`-branch of `χ T`.

Classically, `χ_S ≤ χ_T` as functions — this is the analytic (AnLE') order,
which looks at only the `S.elt`-rays and is not the same as the pointfree
pointwise order. The gap here is a "ghost" in the sense of
`ROADMAP_INTEGRATION.md` Q4: pointfree sees the `S^c`-preimages, classical
integration does not. -/

end Clopen
end Integration
end LocaleLean
