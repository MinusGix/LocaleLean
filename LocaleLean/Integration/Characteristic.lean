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

/-! ### Disjoint additivity: `χ_{S ⊔ T} = χ_S + χ_T`

When `S ⊓ T = ⊥` in `Clopen X`, the characteristic of the union is the
pointfree sum of characteristics. Classically this is the "additivity of the
indicator on disjoint sets" identity.

The proof works generator-by-generator. On `gen p q`:

* **LHS** (`(S ⊔ T).χ (gen p q)`) equals `partialChar (α ⊔ β) (α' ⊓ β') _ _`
  where `α, α', β, β'` are `S.elt, S.compl, T.elt, T.compl`.
* **RHS** (`C.add S.χ T.χ (gen p q)`) is a σiSup over rectangles `((a, b), (c, d))`
  satisfying `AddCond (p, q)` of the meets `S.χ (gen a b) ⊓ T.χ (gen c d)`.

The disjointness `α ⊓ β = ⊥` together with complementarity `α ⊓ α' = ⊥,
β ⊓ β' = ⊥` collapses each meet-of-`partialChar` to three algebraically
simple terms indexed by the four possible (A, B, C, D) configurations
(only `(A∧D)`, `(B∧C)`, `(B∧D)` contribute). Each implies its matching
LHS condition under `AddCond`, and density of rationals furnishes witness
rectangles for the `≤` direction. -/

section DisjointAdd

variable (S T : Clopen X)

/-- Meet of two `partialChar`s under disjointness + complementarity collapses
to three labelled branches: the `(A ∧ D)` branch carries `x`, the `(B ∧ C)`
branch carries `y`, the `(B ∧ D)` branch carries `x' ⊓ y'`. The `(A ∧ C)`
branch vanishes by `x ⊓ y = ⊥`; `x ⊓ y' = x` and `x' ⊓ y = y` simplify the
remaining two. -/
theorem partialChar_inf_disjoint (x x' y y' : X)
    (hxy : x ⊓ y = ⊥) (hxy' : x ⊓ y' = x) (hx'y : x' ⊓ y = y)
    (A B C D : Prop) [Decidable A] [Decidable B] [Decidable C] [Decidable D] :
    partialChar x x' A B ⊓ partialChar y y' C D =
      (if B ∧ C then y else ⊥) ⊔
        ((if A ∧ D then x else ⊥) ⊔ (if B ∧ D then x' ⊓ y' else ⊥)) := by
  unfold partialChar
  rw [_root_.inf_sup_left, _root_.inf_sup_right, _root_.inf_sup_right]
  have tAC : (if A then x else (⊥ : X)) ⊓ (if C then y else (⊥ : X)) = ⊥ := by
    by_cases hA : A
    · by_cases hC : C
      · simp [hA, hC, hxy]
      · simp [hC]
    · simp [hA]
  have tAD : (if A then x else (⊥ : X)) ⊓ (if D then y' else (⊥ : X)) =
      if A ∧ D then x else ⊥ := by
    by_cases hA : A
    · by_cases hD : D
      · simp [hA, hD, hxy']
      · simp [hA, hD]
    · simp [hA]
  have tBC : (if B then x' else (⊥ : X)) ⊓ (if C then y else (⊥ : X)) =
      if B ∧ C then y else ⊥ := by
    by_cases hB : B
    · by_cases hC : C
      · simp [hB, hC, hx'y]
      · simp [hB, hC]
    · simp [hB]
  have tBD : (if B then x' else (⊥ : X)) ⊓ (if D then y' else (⊥ : X)) =
      if B ∧ D then x' ⊓ y' else ⊥ := by
    by_cases hB : B
    · by_cases hD : D
      · simp [hB, hD]
      · simp [hB, hD]
    · simp [hB]
  rw [tAC, tAD, tBC, tBD, bot_sup_eq]

/-- **Disjoint additivity of the characteristic function**:
for `S T : Clopen X` with `S.elt ⊓ T.elt = ⊥`, `(S ⊔ T).χ = C.add S.χ T.χ`.
Classical analogue: `𝟙_{A ∪ B} = 𝟙_A + 𝟙_B` when `A ∩ B = ∅`. -/
theorem χ_sup_of_disjoint (hST : S.elt ⊓ T.elt = ⊥) :
    (S ⊔ T).χ = C.add S.χ T.χ := by
  -- Abbreviate the four relevant elements and their arithmetic identities.
  set α := S.elt
  set α' := S.compl
  set β := T.elt
  set β' := T.compl
  have hαα'_top : α ⊔ α' = ⊤ := S.isCompl'.codisjoint.eq_top
  have hββ'_top : β ⊔ β' = ⊤ := T.isCompl'.codisjoint.eq_top
  have hαβ' : α ⊓ β' = α := by
    have : α = α ⊓ (β ⊔ β') := by rw [hββ'_top, inf_top_eq]
    conv_rhs => rw [this, _root_.inf_sup_left, hST, bot_sup_eq]
  have hα'β : α' ⊓ β = β := by
    have hβα : β ⊓ α = ⊥ := by rw [inf_comm]; exact hST
    have : β = β ⊓ (α ⊔ α') := by rw [hαα'_top, inf_top_eq]
    conv_rhs => rw [this, _root_.inf_sup_left, hβα, bot_sup_eq, inf_comm]
  apply Reals.hom_ext
  intro p q
  rw [χ_gen, charFun_apply, C.add_apply_gen]
  -- LHS in explicit `α ⊔ β` / `α' ⊓ β'` form (definitional unfolding of
  -- `(S ⊔ T).elt` and `(S ⊔ T).compl`).
  change partialChar (α ⊔ β) (α' ⊓ β')
      (p < 1 ∧ 1 < q) (p < 0 ∧ 0 < q) = _
  -- Each rectangle term in RHS expanded by `partialChar_inf_disjoint`.
  apply le_antisymm
  · -- **LHS ≤ RHS**. Expand `partialChar`, split the two indicator branches,
    -- produce density rectangles for each live branch.
    unfold partialChar
    refine sup_le ?first ?second
    case first =>
      -- First branch: `if p<1 ∧ 1<q then α ⊔ β else ⊥` ≤ RHS.
      split_ifs with hpq1 <;> [skip; exact bot_le]
      obtain ⟨hp1, h1q⟩ := hpq1
      refine sup_le ?α_part ?β_part
      case α_part =>
        -- Witness: r ∈ (p, 1), t ∈ (1, q), s ∈ (p-r, 0), u ∈ (0, q-t).
        obtain ⟨r, hpr, hr1⟩ := exists_between hp1
        obtain ⟨t, h1t, htq⟩ := exists_between h1q
        have hpr_neg : p - r < 0 := by linarith
        have hqt_pos : 0 < q - t := by linarith
        obtain ⟨s, hprs, hs0⟩ := exists_between hpr_neg
        obtain ⟨u, hu0, huqt⟩ := exists_between hqt_pos
        -- Read off RHS at rectangle ((r, t), (s, u)).
        have hcond : AddCond (p, q) (((r, t), (s, u)) : RealGen × RealGen) := by
          refine ⟨?_, ?_⟩
          · change p < r + s; linarith
          · change t + u < q; linarith
        have hle := le_σiSup
          (fun rs : RealGen × RealGen =>
            if AddCond (p, q) rs
            then S.χ (gen rs.1.1 rs.1.2) ⊓ T.χ (gen rs.2.1 rs.2.2)
            else (⊥ : X)) ((r, t), (s, u))
        rw [if_pos hcond] at hle
        refine le_trans ?_ hle
        -- Lower bound: `α ≤ S.χ(gen r t) ⊓ T.χ(gen s u)` via `α ≤ β'`-shift.
        rw [χ_gen, charFun_apply, χ_gen, charFun_apply]
        change (α : X) ≤
          partialChar α α' (r < 1 ∧ 1 < t) (r < 0 ∧ 0 < t) ⊓
          partialChar β β' (s < 1 ∧ 1 < u) (s < 0 ∧ 0 < u)
        have hSbound : α ≤ partialChar α α' (r < 1 ∧ 1 < t) (r < 0 ∧ 0 < t) := by
          unfold partialChar
          apply le_sup_of_le_left
          rw [if_pos ⟨hr1, h1t⟩]
        have hTbound : β' ≤ partialChar β β' (s < 1 ∧ 1 < u) (s < 0 ∧ 0 < u) := by
          unfold partialChar
          apply le_sup_of_le_right
          rw [if_pos ⟨hs0, hu0⟩]
        calc α = α ⊓ β' := hαβ'.symm
          _ ≤ partialChar α α' (r < 1 ∧ 1 < t) (r < 0 ∧ 0 < t) ⊓
              partialChar β β' (s < 1 ∧ 1 < u) (s < 0 ∧ 0 < u) :=
            inf_le_inf hSbound hTbound
      case β_part =>
        -- Symmetric: witness c ∈ (p, 1), d ∈ (1, q), a ∈ (p-c, 0), b ∈ (0, q-d).
        obtain ⟨c, hpc, hc1⟩ := exists_between hp1
        obtain ⟨d, h1d, hdq⟩ := exists_between h1q
        have hpc_neg : p - c < 0 := by linarith
        have hqd_pos : 0 < q - d := by linarith
        obtain ⟨a, hpca, ha0⟩ := exists_between hpc_neg
        obtain ⟨b, hb0, hbqd⟩ := exists_between hqd_pos
        have hcond : AddCond (p, q) (((a, b), (c, d)) : RealGen × RealGen) := by
          refine ⟨?_, ?_⟩
          · change p < a + c; linarith
          · change b + d < q; linarith
        have hle := le_σiSup
          (fun rs : RealGen × RealGen =>
            if AddCond (p, q) rs
            then S.χ (gen rs.1.1 rs.1.2) ⊓ T.χ (gen rs.2.1 rs.2.2)
            else (⊥ : X)) ((a, b), (c, d))
        rw [if_pos hcond] at hle
        refine le_trans ?_ hle
        rw [χ_gen, charFun_apply, χ_gen, charFun_apply]
        change (β : X) ≤
          partialChar α α' (a < 1 ∧ 1 < b) (a < 0 ∧ 0 < b) ⊓
          partialChar β β' (c < 1 ∧ 1 < d) (c < 0 ∧ 0 < d)
        have hSbound : α' ≤ partialChar α α' (a < 1 ∧ 1 < b) (a < 0 ∧ 0 < b) := by
          unfold partialChar
          apply le_sup_of_le_right
          rw [if_pos ⟨ha0, hb0⟩]
        have hTbound : β ≤ partialChar β β' (c < 1 ∧ 1 < d) (c < 0 ∧ 0 < d) := by
          unfold partialChar
          apply le_sup_of_le_left
          rw [if_pos ⟨hc1, h1d⟩]
        calc β = α' ⊓ β := hα'β.symm
          _ ≤ partialChar α α' (a < 1 ∧ 1 < b) (a < 0 ∧ 0 < b) ⊓
              partialChar β β' (c < 1 ∧ 1 < d) (c < 0 ∧ 0 < d) :=
            inf_le_inf hSbound hTbound
    case second =>
      -- Second branch: `if p<0 ∧ 0<q then α' ⊓ β' else ⊥` ≤ RHS.
      split_ifs with hpq0 <;> [skip; exact bot_le]
      obtain ⟨hp0, h0q⟩ := hpq0
      -- Witness: r ∈ (p, 0), t ∈ (0, q), s ∈ (p-r, 0), u ∈ (0, q-t).
      obtain ⟨r, hpr, hr0⟩ := exists_between hp0
      obtain ⟨t, h0t, htq⟩ := exists_between h0q
      have hpr_neg : p - r < 0 := by linarith
      have hqt_pos : 0 < q - t := by linarith
      obtain ⟨s, hprs, hs0⟩ := exists_between hpr_neg
      obtain ⟨u, hu0, huqt⟩ := exists_between hqt_pos
      have hcond : AddCond (p, q) (((r, t), (s, u)) : RealGen × RealGen) := by
        refine ⟨?_, ?_⟩
        · change p < r + s; linarith
        · change t + u < q; linarith
      have hle := le_σiSup
        (fun rs : RealGen × RealGen =>
          if AddCond (p, q) rs
          then S.χ (gen rs.1.1 rs.1.2) ⊓ T.χ (gen rs.2.1 rs.2.2)
          else (⊥ : X)) ((r, t), (s, u))
      rw [if_pos hcond] at hle
      refine le_trans ?_ hle
      rw [χ_gen, charFun_apply, χ_gen, charFun_apply]
      change (α' ⊓ β' : X) ≤
        partialChar α α' (r < 1 ∧ 1 < t) (r < 0 ∧ 0 < t) ⊓
        partialChar β β' (s < 1 ∧ 1 < u) (s < 0 ∧ 0 < u)
      have hSbound : α' ≤ partialChar α α' (r < 1 ∧ 1 < t) (r < 0 ∧ 0 < t) := by
        unfold partialChar
        apply le_sup_of_le_right
        rw [if_pos ⟨hr0, h0t⟩]
      have hTbound : β' ≤ partialChar β β' (s < 1 ∧ 1 < u) (s < 0 ∧ 0 < u) := by
        unfold partialChar
        apply le_sup_of_le_right
        rw [if_pos ⟨hs0, hu0⟩]
      exact inf_le_inf hSbound hTbound
  · -- **RHS ≤ LHS**. Each rectangle term ≤ LHS.
    apply SigmaCompleteLattice.σiSup_cond_le
    rintro ⟨⟨a, b⟩, c, d⟩ ⟨hac, hbd⟩
    -- Goal: `S.χ (gen a b) ⊓ T.χ (gen c d) ≤ partialChar (α ⊔ β) (α' ⊓ β') …`.
    rw [χ_gen, charFun_apply, χ_gen, charFun_apply,
        partialChar_inf_disjoint _ _ _ _ hST hαβ' hα'β]
    -- Now split into the three labelled branches of the collapsed meet.
    -- Each branch ≤ LHS via its corresponding AddCond implication.
    refine sup_le ?BC (sup_le ?AD ?BD)
    case AD =>
      -- `if (a<1∧1<b) ∧ (c<0∧0<d) then α else ⊥` ≤ LHS via `p<1 ∧ 1<q`.
      split_ifs with hAD <;> [skip; exact bot_le]
      obtain ⟨⟨ha1, h1b⟩, hc0, h0d⟩ := hAD
      have hp1 : p < 1 := lt_of_lt_of_le hac (by linarith)
      have h1q : 1 < q := lt_of_le_of_lt (by linarith) hbd
      -- Goal: α ≤ partialChar (α ⊔ β) (α' ⊓ β') (p<1∧1<q) (p<0∧0<q).
      unfold partialChar
      apply le_sup_of_le_left
      rw [if_pos ⟨hp1, h1q⟩]
      exact le_sup_left
    case BC =>
      split_ifs with hBC <;> [skip; exact bot_le]
      obtain ⟨⟨ha0, h0b⟩, hc1, h1d⟩ := hBC
      have hp1 : p < 1 := lt_of_lt_of_le hac (by linarith)
      have h1q : 1 < q := lt_of_le_of_lt (by linarith) hbd
      unfold partialChar
      apply le_sup_of_le_left
      rw [if_pos ⟨hp1, h1q⟩]
      exact le_sup_right
    case BD =>
      split_ifs with hBD <;> [skip; exact bot_le]
      obtain ⟨⟨ha0, h0b⟩, hc0, h0d⟩ := hBD
      have hp0 : p < 0 := lt_of_lt_of_le hac (by linarith)
      have h0q : 0 < q := lt_of_le_of_lt (by linarith) hbd
      unfold partialChar
      apply le_sup_of_le_right
      rw [if_pos ⟨hp0, h0q⟩]

end DisjointAdd

/-! ### Product-intersection: `χ_{S ⊓ T} = χ_S · χ_T`

For `S T : Clopen X`, the characteristic of the meet equals the pointfree
product of characteristics, **no disjointness required**.

Classical analogue: `𝟙_{A ∩ B} = 𝟙_A · 𝟙_B`.

Proof strategy on `gen p q`:

* **LHS** = `partialChar (α ⊓ β) (α' ⊔ β') …` where `(α, α', β, β')` are
  `(S.elt, S.compl, T.elt, T.compl)`. Both branches of LHS are "pointwise
  labelled": the `1`-branch is `α ⊓ β` (both indicators fire), the
  `0`-branch is `α' ⊔ β'` (at least one indicator is off).
* **RHS** = σiSup over rectangles `((a, b), (c, d))` satisfying
  `MulCond (p, q)` of the meet `S.χ (gen a b) ⊓ T.χ (gen c d)`.

The `≥` direction uses `partialChar_inf_prod` (4-branch meet collapse, no
disjointness) and evaluates `MulCond` at the four corner points `(1, 1)`,
`(1, 0)`, `(0, 1)`, `(0, 0)` to extract the required LHS-indicator.

The `≤` direction builds three explicit rectangles: one near `(1, 1)` via
`exists_MulCond_rect_of_lt` for the `α ⊓ β` branch, and two rational-δ
rectangles `((-δ, δ), (-1, 2))` / `((-1, 2), (-δ, δ))` for the `α'` and
`β'` sub-branches of the `0`-branch. The δ-rectangles use
`mulCond_of_four_corners` to verify `MulCond` via corner-product bounds
driven by `δ < min(-p/2, q/2)`. -/

section Product

variable (S T : Clopen X)

/-- **Generic meet of `partialChar`s**, no disjointness required: splits into
the four combinatorial branches. The product-intersection identity only
uses complementarity (`α ⊔ α' = ⊤`, `β ⊔ β' = ⊤`) in the downstream
algebra, not here. -/
theorem partialChar_inf_prod (x x' y y' : X) (A B C D : Prop)
    [Decidable A] [Decidable B] [Decidable C] [Decidable D] :
    partialChar x x' A B ⊓ partialChar y y' C D =
      ((if A ∧ C then x ⊓ y else ⊥) ⊔ (if B ∧ C then x' ⊓ y else ⊥)) ⊔
        ((if A ∧ D then x ⊓ y' else ⊥) ⊔ (if B ∧ D then x' ⊓ y' else ⊥)) := by
  unfold partialChar
  rw [_root_.inf_sup_left, _root_.inf_sup_right, _root_.inf_sup_right]
  have tAC : (if A then x else (⊥ : X)) ⊓ (if C then y else (⊥ : X)) =
      if A ∧ C then x ⊓ y else ⊥ := by
    by_cases hA : A <;> by_cases hC : C <;> simp [hA, hC]
  have tAD : (if A then x else (⊥ : X)) ⊓ (if D then y' else (⊥ : X)) =
      if A ∧ D then x ⊓ y' else ⊥ := by
    by_cases hA : A <;> by_cases hD : D <;> simp [hA, hD]
  have tBC : (if B then x' else (⊥ : X)) ⊓ (if C then y else (⊥ : X)) =
      if B ∧ C then x' ⊓ y else ⊥ := by
    by_cases hB : B <;> by_cases hC : C <;> simp [hB, hC]
  have tBD : (if B then x' else (⊥ : X)) ⊓ (if D then y' else (⊥ : X)) =
      if B ∧ D then x' ⊓ y' else ⊥ := by
    by_cases hB : B <;> by_cases hD : D <;> simp [hB, hD]
  rw [tAC, tAD, tBC, tBD]

/-- **Product-intersection identity**: the characteristic of the meet is the
pointfree product of characteristics. No disjointness required. -/
theorem χ_inf : (S ⊓ T).χ = C.mul S.χ T.χ := by
  set α := S.elt
  set α' := S.compl
  set β := T.elt
  set β' := T.compl
  have hαα'_top : α ⊔ α' = ⊤ := S.isCompl'.codisjoint.eq_top
  have hββ'_top : β ⊔ β' = ⊤ := T.isCompl'.codisjoint.eq_top
  classical
  apply Reals.hom_ext
  intro p q
  rw [χ_gen, charFun_apply, C.mul_apply_gen]
  change partialChar (α ⊓ β) (α' ⊔ β')
      (p < 1 ∧ 1 < q) (p < 0 ∧ 0 < q) = _
  apply le_antisymm
  · -- **LHS ≤ RHS**: density rectangles for each live LHS branch.
    unfold partialChar
    refine sup_le ?first ?second
    case first =>
      -- `p < 1 ∧ 1 < q` branch: LHS value `α ⊓ β`.
      split_ifs with hpq1 <;> [skip; exact bot_le]
      obtain ⟨hp1, h1q⟩ := hpq1
      -- Rectangle near (1, 1) via `exists_MulCond_rect_of_lt`.
      have hp1_real : ((p : ℚ) : ℝ) < (1 : ℝ) * (1 : ℝ) := by
        rw [mul_one]; exact_mod_cast hp1
      have h1q_real : (1 : ℝ) * (1 : ℝ) < ((q : ℚ) : ℝ) := by
        rw [mul_one]; exact_mod_cast h1q
      obtain ⟨r, t, s, u, hMulCond, hr1, h1t, hs1, h1u⟩ :=
        exists_MulCond_rect_of_lt p q (1 : ℝ) (1 : ℝ) hp1_real h1q_real
      have hr1_rat : r < 1 := by exact_mod_cast hr1
      have h1t_rat : 1 < t := by exact_mod_cast h1t
      have hs1_rat : s < 1 := by exact_mod_cast hs1
      have h1u_rat : 1 < u := by exact_mod_cast h1u
      have hle := le_σiSup
        (fun rs : RealGen × RealGen =>
          if MulCond (p, q) rs
          then S.χ (gen rs.1.1 rs.1.2) ⊓ T.χ (gen rs.2.1 rs.2.2)
          else (⊥ : X)) ((r, t), (s, u))
      rw [if_pos hMulCond] at hle
      refine le_trans ?_ hle
      rw [χ_gen, charFun_apply, χ_gen, charFun_apply]
      change α ⊓ β ≤
        partialChar α α' (r < 1 ∧ 1 < t) (r < 0 ∧ 0 < t) ⊓
        partialChar β β' (s < 1 ∧ 1 < u) (s < 0 ∧ 0 < u)
      have hSbound : α ≤ partialChar α α' (r < 1 ∧ 1 < t) (r < 0 ∧ 0 < t) := by
        unfold partialChar
        apply le_sup_of_le_left
        rw [if_pos ⟨hr1_rat, h1t_rat⟩]
      have hTbound : β ≤ partialChar β β' (s < 1 ∧ 1 < u) (s < 0 ∧ 0 < u) := by
        unfold partialChar
        apply le_sup_of_le_left
        rw [if_pos ⟨hs1_rat, h1u_rat⟩]
      exact inf_le_inf hSbound hTbound
    case second =>
      -- `p < 0 ∧ 0 < q` branch: LHS value `α' ⊔ β'`. Two witnesses.
      split_ifs with hpq0 <;> [skip; exact bot_le]
      obtain ⟨hp0, h0q⟩ := hpq0
      -- Pick rational δ with `0 < δ < min(-p/2, q/2)`.
      have hmin_pos : (0 : ℚ) < min (-p/2) (q/2) :=
        lt_min (by linarith) (by linarith)
      obtain ⟨δ, hδ_pos, hδ_upper⟩ := exists_between hmin_pos
      have hδ_pmin : 2*δ < -p := by
        have : δ < -p/2 := hδ_upper.trans_le (min_le_left _ _)
        linarith
      have hδ_qmin : 2*δ < q := by
        have : δ < q/2 := hδ_upper.trans_le (min_le_right _ _)
        linarith
      have h_neg_δ : -δ < 0 := by linarith
      refine sup_le ?α'_part ?β'_part
      case α'_part =>
        -- Rectangle `((-δ, δ), (-1, 2))`: B∧C∧D live (¬A optional).
        -- Corner products: δ, -2δ, -δ, 2δ. All in (p, q) since 2δ < -p, q.
        have hMul : MulCond (p, q) ((((-δ, δ),
            ((-1 : ℚ), (2 : ℚ))) : RealGen × RealGen)) := by
          apply mulCond_of_four_corners
          · -- (-δ)*(-1) = δ
            refine ⟨?_, ?_⟩
            · show ((p : ℚ) : ℝ) < ((-δ : ℚ) : ℝ) * ((-1 : ℚ) : ℝ)
              have : ((-δ : ℚ) : ℝ) * ((-1 : ℚ) : ℝ) = ((δ : ℚ) : ℝ) := by
                push_cast; ring
              rw [this]; exact_mod_cast (by linarith : p < δ)
            · show ((-δ : ℚ) : ℝ) * ((-1 : ℚ) : ℝ) < ((q : ℚ) : ℝ)
              have : ((-δ : ℚ) : ℝ) * ((-1 : ℚ) : ℝ) = ((δ : ℚ) : ℝ) := by
                push_cast; ring
              rw [this]; exact_mod_cast (by linarith : δ < q)
          · -- (-δ)*2 = -2δ
            refine ⟨?_, ?_⟩
            · show ((p : ℚ) : ℝ) < ((-δ : ℚ) : ℝ) * ((2 : ℚ) : ℝ)
              have : ((-δ : ℚ) : ℝ) * ((2 : ℚ) : ℝ) = ((-(2*δ) : ℚ) : ℝ) := by
                push_cast; ring
              rw [this]; exact_mod_cast (by linarith : p < -(2*δ))
            · show ((-δ : ℚ) : ℝ) * ((2 : ℚ) : ℝ) < ((q : ℚ) : ℝ)
              have : ((-δ : ℚ) : ℝ) * ((2 : ℚ) : ℝ) = ((-(2*δ) : ℚ) : ℝ) := by
                push_cast; ring
              rw [this]; exact_mod_cast (by linarith : -(2*δ) < q)
          · -- δ*(-1) = -δ
            refine ⟨?_, ?_⟩
            · show ((p : ℚ) : ℝ) < ((δ : ℚ) : ℝ) * ((-1 : ℚ) : ℝ)
              have : ((δ : ℚ) : ℝ) * ((-1 : ℚ) : ℝ) = ((-δ : ℚ) : ℝ) := by
                push_cast; ring
              rw [this]; exact_mod_cast (by linarith : p < -δ)
            · show ((δ : ℚ) : ℝ) * ((-1 : ℚ) : ℝ) < ((q : ℚ) : ℝ)
              have : ((δ : ℚ) : ℝ) * ((-1 : ℚ) : ℝ) = ((-δ : ℚ) : ℝ) := by
                push_cast; ring
              rw [this]; exact_mod_cast (by linarith : -δ < q)
          · -- δ*2 = 2δ
            refine ⟨?_, ?_⟩
            · show ((p : ℚ) : ℝ) < ((δ : ℚ) : ℝ) * ((2 : ℚ) : ℝ)
              have : ((δ : ℚ) : ℝ) * ((2 : ℚ) : ℝ) = ((2*δ : ℚ) : ℝ) := by
                push_cast; ring
              rw [this]; exact_mod_cast (by linarith : p < 2*δ)
            · show ((δ : ℚ) : ℝ) * ((2 : ℚ) : ℝ) < ((q : ℚ) : ℝ)
              have : ((δ : ℚ) : ℝ) * ((2 : ℚ) : ℝ) = ((2*δ : ℚ) : ℝ) := by
                push_cast; ring
              rw [this]; exact_mod_cast (by linarith : 2*δ < q)
        have hle := le_σiSup
          (fun rs : RealGen × RealGen =>
            if MulCond (p, q) rs
            then S.χ (gen rs.1.1 rs.1.2) ⊓ T.χ (gen rs.2.1 rs.2.2)
            else (⊥ : X)) (((-δ, δ), ((-1 : ℚ), (2 : ℚ))) : RealGen × RealGen)
        rw [if_pos hMul] at hle
        refine le_trans ?_ hle
        rw [χ_gen, charFun_apply, χ_gen, charFun_apply]
        change α' ≤
          partialChar α α' (-δ < 1 ∧ 1 < δ) (-δ < 0 ∧ 0 < δ) ⊓
          partialChar β β' ((-1 : ℚ) < 1 ∧ 1 < (2 : ℚ)) ((-1 : ℚ) < 0 ∧ 0 < (2 : ℚ))
        have hB : (-δ : ℚ) < 0 ∧ 0 < δ := ⟨h_neg_δ, hδ_pos⟩
        have hSbound : α' ≤ partialChar α α' (-δ < 1 ∧ 1 < δ) (-δ < 0 ∧ 0 < δ) := by
          unfold partialChar
          apply le_sup_of_le_right
          rw [if_pos hB]
        have hTtop : partialChar β β' ((-1 : ℚ) < 1 ∧ 1 < (2 : ℚ))
            ((-1 : ℚ) < 0 ∧ 0 < (2 : ℚ)) = ⊤ := by
          unfold partialChar
          rw [if_pos ⟨by norm_num, by norm_num⟩,
              if_pos ⟨by norm_num, by norm_num⟩]
          exact hββ'_top
        rw [hTtop, inf_top_eq]
        exact hSbound
      case β'_part =>
        -- Rectangle `((-1, 2), (-δ, δ))`: A∧B∧D live (¬C).
        -- Symmetric to α'_part.
        have hMul : MulCond (p, q) ((((-1 : ℚ), (2 : ℚ)),
            (-δ, δ)) : RealGen × RealGen) := by
          apply mulCond_of_four_corners
          · -- (-1)*(-δ) = δ
            refine ⟨?_, ?_⟩
            · show ((p : ℚ) : ℝ) < ((-1 : ℚ) : ℝ) * ((-δ : ℚ) : ℝ)
              have : ((-1 : ℚ) : ℝ) * ((-δ : ℚ) : ℝ) = ((δ : ℚ) : ℝ) := by
                push_cast; ring
              rw [this]; exact_mod_cast (by linarith : p < δ)
            · show ((-1 : ℚ) : ℝ) * ((-δ : ℚ) : ℝ) < ((q : ℚ) : ℝ)
              have : ((-1 : ℚ) : ℝ) * ((-δ : ℚ) : ℝ) = ((δ : ℚ) : ℝ) := by
                push_cast; ring
              rw [this]; exact_mod_cast (by linarith : δ < q)
          · -- (-1)*δ = -δ
            refine ⟨?_, ?_⟩
            · show ((p : ℚ) : ℝ) < ((-1 : ℚ) : ℝ) * ((δ : ℚ) : ℝ)
              have : ((-1 : ℚ) : ℝ) * ((δ : ℚ) : ℝ) = ((-δ : ℚ) : ℝ) := by
                push_cast; ring
              rw [this]; exact_mod_cast (by linarith : p < -δ)
            · show ((-1 : ℚ) : ℝ) * ((δ : ℚ) : ℝ) < ((q : ℚ) : ℝ)
              have : ((-1 : ℚ) : ℝ) * ((δ : ℚ) : ℝ) = ((-δ : ℚ) : ℝ) := by
                push_cast; ring
              rw [this]; exact_mod_cast (by linarith : -δ < q)
          · -- 2*(-δ) = -2δ
            refine ⟨?_, ?_⟩
            · show ((p : ℚ) : ℝ) < ((2 : ℚ) : ℝ) * ((-δ : ℚ) : ℝ)
              have : ((2 : ℚ) : ℝ) * ((-δ : ℚ) : ℝ) = ((-(2*δ) : ℚ) : ℝ) := by
                push_cast; ring
              rw [this]; exact_mod_cast (by linarith : p < -(2*δ))
            · show ((2 : ℚ) : ℝ) * ((-δ : ℚ) : ℝ) < ((q : ℚ) : ℝ)
              have : ((2 : ℚ) : ℝ) * ((-δ : ℚ) : ℝ) = ((-(2*δ) : ℚ) : ℝ) := by
                push_cast; ring
              rw [this]; exact_mod_cast (by linarith : -(2*δ) < q)
          · -- 2*δ = 2δ
            refine ⟨?_, ?_⟩
            · show ((p : ℚ) : ℝ) < ((2 : ℚ) : ℝ) * ((δ : ℚ) : ℝ)
              have : ((2 : ℚ) : ℝ) * ((δ : ℚ) : ℝ) = ((2*δ : ℚ) : ℝ) := by
                push_cast; ring
              rw [this]; exact_mod_cast (by linarith : p < 2*δ)
            · show ((2 : ℚ) : ℝ) * ((δ : ℚ) : ℝ) < ((q : ℚ) : ℝ)
              have : ((2 : ℚ) : ℝ) * ((δ : ℚ) : ℝ) = ((2*δ : ℚ) : ℝ) := by
                push_cast; ring
              rw [this]; exact_mod_cast (by linarith : 2*δ < q)
        have hle := le_σiSup
          (fun rs : RealGen × RealGen =>
            if MulCond (p, q) rs
            then S.χ (gen rs.1.1 rs.1.2) ⊓ T.χ (gen rs.2.1 rs.2.2)
            else (⊥ : X)) ((((-1 : ℚ), (2 : ℚ)), (-δ, δ)) : RealGen × RealGen)
        rw [if_pos hMul] at hle
        refine le_trans ?_ hle
        rw [χ_gen, charFun_apply, χ_gen, charFun_apply]
        change β' ≤
          partialChar α α' ((-1 : ℚ) < 1 ∧ 1 < (2 : ℚ)) ((-1 : ℚ) < 0 ∧ 0 < (2 : ℚ)) ⊓
          partialChar β β' (-δ < 1 ∧ 1 < δ) (-δ < 0 ∧ 0 < δ)
        have hD : (-δ : ℚ) < 0 ∧ 0 < δ := ⟨h_neg_δ, hδ_pos⟩
        have hStop : partialChar α α' ((-1 : ℚ) < 1 ∧ 1 < (2 : ℚ))
            ((-1 : ℚ) < 0 ∧ 0 < (2 : ℚ)) = ⊤ := by
          unfold partialChar
          rw [if_pos ⟨by norm_num, by norm_num⟩,
              if_pos ⟨by norm_num, by norm_num⟩]
          exact hαα'_top
        have hTbound : β' ≤ partialChar β β' (-δ < 1 ∧ 1 < δ) (-δ < 0 ∧ 0 < δ) := by
          unfold partialChar
          apply le_sup_of_le_right
          rw [if_pos hD]
        rw [hStop, top_inf_eq]
        exact hTbound
  · -- **RHS ≤ LHS**: each rectangle's four-branch meet ≤ LHS via `MulCond`
    -- at corner points (1, 1), (0, 1), (1, 0), (0, 0).
    apply SigmaCompleteLattice.σiSup_cond_le
    rintro ⟨⟨a, b⟩, c, d⟩ hMul
    rw [χ_gen, charFun_apply, χ_gen, charFun_apply,
        partialChar_inf_prod α α' β β']
    refine sup_le (sup_le ?AC ?BC) (sup_le ?AD ?BD)
    case AC =>
      -- Corner (1, 1) ∈ [a, b] × [c, d] under A∧C. MulCond → p < 1 < q.
      split_ifs with hAC <;> [skip; exact bot_le]
      obtain ⟨⟨ha1, h1b⟩, hc1, h1d⟩ := hAC
      have hbounds := hMul 1 1
        (by exact_mod_cast ha1.le) (by exact_mod_cast h1b.le)
        (by exact_mod_cast hc1.le) (by exact_mod_cast h1d.le)
      rw [mul_one] at hbounds
      have hp1 : p < 1 := by exact_mod_cast hbounds.1
      have h1q : 1 < q := by exact_mod_cast hbounds.2
      unfold partialChar
      apply le_sup_of_le_left
      rw [if_pos ⟨hp1, h1q⟩]
    case BC =>
      -- Corner (0, 1) under B∧C. MulCond → p < 0 < q. Use `α' ⊓ β ≤ α' ≤ LHS`.
      split_ifs with hBC <;> [skip; exact bot_le]
      obtain ⟨⟨ha0, h0b⟩, hc1, h1d⟩ := hBC
      have hbounds := hMul 0 1
        (by exact_mod_cast ha0.le) (by exact_mod_cast h0b.le)
        (by exact_mod_cast hc1.le) (by exact_mod_cast h1d.le)
      rw [zero_mul] at hbounds
      have hp0 : p < 0 := by exact_mod_cast hbounds.1
      have h0q : 0 < q := by exact_mod_cast hbounds.2
      unfold partialChar
      apply le_sup_of_le_right
      rw [if_pos ⟨hp0, h0q⟩]
      exact le_trans inf_le_left le_sup_left
    case AD =>
      -- Corner (1, 0) under A∧D. MulCond → p < 0 < q. Use `α ⊓ β' ≤ β' ≤ LHS`.
      split_ifs with hAD <;> [skip; exact bot_le]
      obtain ⟨⟨ha1, h1b⟩, hc0, h0d⟩ := hAD
      have hbounds := hMul 1 0
        (by exact_mod_cast ha1.le) (by exact_mod_cast h1b.le)
        (by exact_mod_cast hc0.le) (by exact_mod_cast h0d.le)
      rw [mul_zero] at hbounds
      have hp0 : p < 0 := by exact_mod_cast hbounds.1
      have h0q : 0 < q := by exact_mod_cast hbounds.2
      unfold partialChar
      apply le_sup_of_le_right
      rw [if_pos ⟨hp0, h0q⟩]
      exact le_trans inf_le_right le_sup_right
    case BD =>
      -- Corner (0, 0) under B∧D. MulCond → p < 0 < q. Use `α' ⊓ β' ≤ α' ≤ LHS`.
      split_ifs with hBD <;> [skip; exact bot_le]
      obtain ⟨⟨ha0, h0b⟩, hc0, h0d⟩ := hBD
      have hbounds := hMul 0 0
        (by exact_mod_cast ha0.le) (by exact_mod_cast h0b.le)
        (by exact_mod_cast hc0.le) (by exact_mod_cast h0d.le)
      rw [mul_zero] at hbounds
      have hp0 : p < 0 := by exact_mod_cast hbounds.1
      have h0q : 0 < q := by exact_mod_cast hbounds.2
      unfold partialChar
      apply le_sup_of_le_right
      rw [if_pos ⟨hp0, h0q⟩]
      exact le_trans inf_le_left le_sup_left

end Product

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
