/-
Copyright (c) 2026 LocaleLean contributors. All rights reserved.
Released under Apache 2.0 license.
-/
import LocaleLean.Reals.Translate

/-!
# Affine endomorphisms of 𝔏(ℝ)

For each pair of rationals `a, b : ℚ` with `a ≠ 0`, the pointfree frame
`Reals = 𝔏(ℝ)` carries an affine σ-frame endomorphism `affine a b : Reals →σ Reals`,
the pointfree preimage of the classical continuous `x ↦ a·x + b : ℝ → ℝ`.

The construction has two natural building blocks:
* **Positive scaling** `scalePos a ha` for `0 < a`, acting on generators as
  `gen p q ↦ gen (p / a) (q / a)` (division preserves order).
* **General scaling** `scale a ha` for `a ≠ 0`, case-splitting on the sign of
  `a`: reuses `scalePos` for positive `a` and composes with `neg` for negative
  `a`, so that `scale a ha (gen p q) = gen (q / a) (p / a)` when `a < 0`.

The full affine hom is the composition `affine a b ha := (scale a ha).comp
(translate b)`, reflecting the classical decomposition `x ↦ a·x + b = (x ↦
x + b) ∘ (x ↦ a·x)` contravariantly.

Because `a, b ∈ ℚ` are literal rationals (not general reals), preimages of
rational intervals stay within `RealGen` — no σ-frame tensor product required.

## Main definitions

* `Reals.scalePos a ha` — positive scaling (requires `0 < a`).
* `Reals.scale a ha` — general nonzero scaling.
* `Reals.affine a b ha` — affine `x ↦ a·x + b` as σ-frame hom.

## Main results

* `Reals.scalePos_gen` / `Reals.scale_of_pos` / `Reals.scale_of_neg` — computation.
* `Reals.scalePos_one` — positive scaling by 1 is identity.
* `Reals.scalePos_comp` — positive scalings compose as `scalePos (a * b)`.
* `Reals.affine_gen_of_pos` / `Reals.affine_gen_of_neg` — computation rules.
-/

universe u

open TopologicalSpace

namespace Reals

/-! ## Positive scaling

We first construct `scalePos a` for strictly positive `a`, where division by
`a` is order-preserving and the generator formula `gen p q ↦ gen (p/a) (q/a)`
is the direct preimage. -/

/-- Positive scaling action on a rational-interval generator: `(p, q) ↦
gen (p / a) (q / a)`. Classically, this is `(x ↦ a·x)⁻¹(Ioo p q) =
Ioo (p/a) (q/a)` when `a > 0`. -/
noncomputable def scalePosFun (a : ℚ) : RealGen → Reals := fun pq =>
  gen (pq.1 / a) (pq.2 / a)

@[simp] theorem scalePosFun_apply (a p q : ℚ) :
    scalePosFun a (p, q) = gen (p / a) (q / a) := rfl

@[simp] theorem lift_scalePosFun_unit (a : ℚ) (pq : RealGen) :
    FreeσFrame.lift (scalePosFun a) (FreeσFrame.unit pq) =
      gen (pq.1 / a) (pq.2 / a) := by
  rw [FreeσFrame.lift_unit]; rfl

/-! ### `scalePosFun a` respects the four B–M relations (for `0 < a`) -/

private theorem scalePosFun_R1 (a : ℚ) (ha : 0 < a) (p q r s : ℚ) :
    FreeσFrame.lift (scalePosFun a)
        (formalInterval p q ⊓ formalInterval r s) =
      FreeσFrame.lift (scalePosFun a)
        (formalInterval (max p r) (min q s)) := by
  rw [show formalInterval p q = FreeσFrame.unit (p, q) from rfl,
      show formalInterval r s = FreeσFrame.unit (r, s) from rfl,
      show formalInterval (max p r) (min q s) =
        FreeσFrame.unit (max p r, min q s) from rfl,
      SigmaFrameHom.map_inf, lift_scalePosFun_unit, lift_scalePosFun_unit,
      lift_scalePosFun_unit]
  -- Goal: gen (p/a) (q/a) ⊓ gen (r/a) (s/a) =
  --       gen ((max p r)/a) ((min q s)/a)
  rw [gen_inf_gen]
  have hmono : Monotone (· / a) := monotone_div_right_of_nonneg ha.le
  rw [← hmono.map_max, ← hmono.map_min]

private theorem scalePosFun_R2 (a : ℚ) (ha : 0 < a) (p q r s : ℚ)
    (h₁ : p ≤ r) (h₂ : r < q) (h₃ : q ≤ s) :
    FreeσFrame.lift (scalePosFun a)
        (formalInterval p q ⊔ formalInterval r s) =
      FreeσFrame.lift (scalePosFun a) (formalInterval p s) := by
  rw [show formalInterval p q = FreeσFrame.unit (p, q) from rfl,
      show formalInterval r s = FreeσFrame.unit (r, s) from rfl,
      show formalInterval p s = FreeσFrame.unit (p, s) from rfl,
      SigmaFrameHom.map_sup, lift_scalePosFun_unit, lift_scalePosFun_unit,
      lift_scalePosFun_unit]
  -- Goal: gen (p/a) (q/a) ⊔ gen (r/a) (s/a) = gen (p/a) (s/a)
  exact gen_sup_gen (div_le_div_of_nonneg_right h₁ ha.le)
    (div_lt_div_of_pos_right h₂ ha) (div_le_div_of_nonneg_right h₃ ha.le)

private theorem scalePosFun_R3 (a : ℚ) (ha : 0 < a) (p q : ℚ) :
    FreeσFrame.lift (scalePosFun a) (formalInterval p q) =
      FreeσFrame.lift (scalePosFun a)
        (SigmaCompleteLattice.σiSup (fun (b : RealGen) =>
          if p < b.1 ∧ b.1 < b.2 ∧ b.2 < q then FreeσFrame.unit b else ⊥)) := by
  rw [show formalInterval p q = FreeσFrame.unit (p, q) from rfl,
      lift_scalePosFun_unit, SigmaFrameHom.map_σiSup]
  have hbody : (fun b : RealGen =>
      FreeσFrame.lift (scalePosFun a)
        (if p < b.1 ∧ b.1 < b.2 ∧ b.2 < q
          then FreeσFrame.unit b else (⊥ : FreeσFrame RealGen))) =
      (fun b : RealGen =>
        if p < b.1 ∧ b.1 < b.2 ∧ b.2 < q
          then gen (b.1 / a) (b.2 / a) else (⊥ : Reals)) := by
    funext b
    by_cases hb : p < b.1 ∧ b.1 < b.2 ∧ b.2 < q
    · rw [if_pos hb, if_pos hb, lift_scalePosFun_unit]
    · rw [if_neg hb, if_neg hb, SigmaFrameHom.map_bot]
  rw [hbody]
  -- Goal: gen (p/a) (q/a) = σiSup (fun b => if cond then gen (b.1/a) (b.2/a) else ⊥)
  apply le_antisymm
  · rw [gen_eq_σiSup_interp (p / a) (q / a)]
    apply SigmaCompleteLattice.σiSup_le
    intro b'
    by_cases hb' : p / a < b'.1 ∧ b'.1 < b'.2 ∧ b'.2 < q / a
    · rw [if_pos hb']
      obtain ⟨h1, h2, h3⟩ := hb'
      -- Reindex: b := (b'.1 * a, b'.2 * a). At that index, gen (b.1/a) (b.2/a) = gen b'.1 b'.2.
      have hcond : p < (b'.1 * a, b'.2 * a).1 ∧
          (b'.1 * a, b'.2 * a).1 < (b'.1 * a, b'.2 * a).2 ∧
          (b'.1 * a, b'.2 * a).2 < q := by
        refine ⟨?_, ?_, ?_⟩
        · exact (div_lt_iff₀ ha).mp h1
        · exact mul_lt_mul_of_pos_right h2 ha
        · exact (lt_div_iff₀ ha).mp h3
      have hge := SigmaCompleteLattice.le_σiSup
        (fun b : RealGen =>
          if p < b.1 ∧ b.1 < b.2 ∧ b.2 < q
            then gen (b.1 / a) (b.2 / a) else (⊥ : Reals))
        (b'.1 * a, b'.2 * a)
      change (PresentedRel.unit (R := relation) b' : Reals) ≤ _
      have hcast : (PresentedRel.unit (R := relation) b' : Reals) = gen b'.1 b'.2 := rfl
      rw [hcast]
      have hcancel : ∀ x : ℚ, x * a / a = x := fun x =>
        mul_div_cancel_right₀ x ha.ne'
      calc gen b'.1 b'.2
          = gen ((b'.1 * a, b'.2 * a).1 / a) ((b'.1 * a, b'.2 * a).2 / a) := by
            simp [hcancel]
        _ = (if p < (b'.1 * a, b'.2 * a).1 ∧
              (b'.1 * a, b'.2 * a).1 < (b'.1 * a, b'.2 * a).2 ∧
              (b'.1 * a, b'.2 * a).2 < q
              then gen ((b'.1 * a, b'.2 * a).1 / a) ((b'.1 * a, b'.2 * a).2 / a)
              else (⊥ : Reals)) :=
            (if_pos hcond).symm
        _ ≤ _ := hge
    · rw [if_neg hb']; exact bot_le
  · apply SigmaCompleteLattice.σiSup_le
    intro b
    by_cases hb : p < b.1 ∧ b.1 < b.2 ∧ b.2 < q
    · rw [if_pos hb]
      obtain ⟨h1, h2, h3⟩ := hb
      -- gen (b.1/a) (b.2/a) ≤ gen (p/a) (q/a) via gen_le_gen (division monotone).
      exact gen_le_gen (div_le_div_of_nonneg_right h1.le ha.le)
        (div_le_div_of_nonneg_right h3.le ha.le)
    · rw [if_neg hb]; exact bot_le

private theorem scalePosFun_R4 (a : ℚ) (ha : 0 < a) :
    FreeσFrame.lift (scalePosFun a) (⊤ : FreeσFrame RealGen) =
      FreeσFrame.lift (scalePosFun a)
        (SigmaCompleteLattice.σiSup (fun (pq : RealGen) => FreeσFrame.unit pq)) := by
  rw [map_top, SigmaFrameHom.map_σiSup]
  have hbody : (fun pq : RealGen =>
      FreeσFrame.lift (scalePosFun a) (FreeσFrame.unit pq)) =
      (fun pq : RealGen => gen (pq.1 / a) (pq.2 / a)) := by
    funext pq; rw [lift_scalePosFun_unit]
  rw [hbody]
  apply le_antisymm
  · rw [top_eq_σiSup_gen]
    apply SigmaCompleteLattice.σiSup_le
    intro pq
    have hge := SigmaCompleteLattice.le_σiSup
      (fun pq : RealGen => gen (pq.1 / a) (pq.2 / a)) (pq.1 * a, pq.2 * a)
    change (PresentedRel.unit (R := relation) pq : Reals) ≤ _
    have hcast : (PresentedRel.unit (R := relation) pq : Reals) = gen pq.1 pq.2 := rfl
    rw [hcast]
    have hcancel : ∀ x : ℚ, x * a / a = x := fun x =>
      mul_div_cancel_right₀ x ha.ne'
    calc gen pq.1 pq.2
        = gen ((pq.1 * a, pq.2 * a).1 / a) ((pq.1 * a, pq.2 * a).2 / a) := by
          simp [hcancel]
      _ ≤ _ := hge
  · exact le_top

theorem scalePosFun_respects (a : ℚ) (ha : 0 < a) {x y : FreeσFrame RealGen}
    (h : Reals.relation x y) :
    FreeσFrame.lift (scalePosFun a) x = FreeσFrame.lift (scalePosFun a) y := by
  cases h with
  | R1 p q r s => exact scalePosFun_R1 a ha p q r s
  | R2 p q r s h₁ h₂ h₃ => exact scalePosFun_R2 a ha p q r s h₁ h₂ h₃
  | R3 p q => exact scalePosFun_R3 a ha p q
  | R4 => exact scalePosFun_R4 a ha

/-- Positive scaling on the pointfree frame of reals: for `0 < a`, the σ-frame
hom `gen p q ↦ gen (p / a) (q / a)`. Pointfree preimage of `x ↦ a·x : ℝ → ℝ`
when `a > 0`. -/
noncomputable def scalePos (a : ℚ) (ha : 0 < a) : Reals →σ Reals :=
  Reals.lift (scalePosFun a) (scalePosFun_respects a ha)

@[simp] theorem scalePos_gen (a : ℚ) (ha : 0 < a) (p q : ℚ) :
    scalePos a ha (gen p q) = gen (p / a) (q / a) := by
  change Reals.lift (scalePosFun a) (scalePosFun_respects a ha) (gen p q) = _
  rw [Reals.lift_gen]
  rfl

/-- Scaling by 1 is the identity. -/
@[simp] theorem scalePos_one : scalePos 1 zero_lt_one = SigmaFrameHom.id := by
  apply hom_ext
  intro p q
  rw [scalePos_gen]
  simp

/-- Positive scalings compose by multiplication: `scalePos a ∘ scalePos b =
scalePos (a * b)`. -/
theorem scalePos_comp (a b : ℚ) (ha : 0 < a) (hb : 0 < b) :
    (scalePos b hb).comp (scalePos a ha) = scalePos (a * b) (mul_pos ha hb) := by
  apply hom_ext
  intro p q
  rw [SigmaFrameHom.comp_apply, scalePos_gen, scalePos_gen, scalePos_gen]
  congr 1 <;> field_simp

/-! ## General scaling (nonzero) -/

/-- General scaling by a nonzero rational: reuses `scalePos` when `0 < a` and
composes with `neg` when `a < 0`. Pointfree preimage of `x ↦ a·x : ℝ → ℝ`. -/
noncomputable def scale (a : ℚ) (ha : a ≠ 0) : Reals →σ Reals :=
  if ha' : 0 < a then scalePos a ha'
  else
    have hlt : a < 0 := lt_of_le_of_ne (not_lt.mp ha') ha
    (scalePos (-a) (neg_pos.mpr hlt)).comp neg

/-- When `0 < a`, `scale a` reduces to `scalePos a`. -/
theorem scale_of_pos {a : ℚ} (ha : 0 < a) :
    scale a ha.ne' = scalePos a ha := by
  unfold scale
  rw [dif_pos ha]

/-- When `a < 0`, `scale a` is `scalePos (-a) ∘ neg`. -/
theorem scale_of_neg {a : ℚ} (ha : a < 0) :
    scale a ha.ne = (scalePos (-a) (neg_pos.mpr ha)).comp neg := by
  unfold scale
  rw [dif_neg (not_lt.mpr ha.le)]

/-- Action on generators when `0 < a`. -/
@[simp] theorem scale_gen_of_pos {a : ℚ} (ha : 0 < a) (p q : ℚ) :
    scale a ha.ne' (gen p q) = gen (p / a) (q / a) := by
  rw [scale_of_pos ha, scalePos_gen]

/-- Action on generators when `a < 0`. -/
@[simp] theorem scale_gen_of_neg {a : ℚ} (ha : a < 0) (p q : ℚ) :
    scale a ha.ne (gen p q) = gen (q / a) (p / a) := by
  rw [scale_of_neg ha, SigmaFrameHom.comp_apply, neg_gen, scalePos_gen]
  congr 1 <;> field_simp

/-! ## Affine endomorphisms

Classical `x ↦ a·x + b` decomposes as `(x ↦ x + b) ∘ (x ↦ a·x)`.
Contravariantly, the σ-frame hom is `(scale a) ∘ (translate b)`. -/

/-- Affine σ-frame endomorphism: pointfree preimage of `x ↦ a·x + b` for
`a ≠ 0`. -/
noncomputable def affine (a b : ℚ) (ha : a ≠ 0) : Reals →σ Reals :=
  (scale a ha).comp (translate b)

@[simp] theorem affine_apply (a b : ℚ) (ha : a ≠ 0) (x : Reals) :
    affine a b ha x = scale a ha (translate b x) := rfl

/-- Action of `affine a b` on a generator when `0 < a`: `(p, q) ↦
gen ((p - b)/a) ((q - b)/a)`. -/
@[simp] theorem affine_gen_of_pos {a : ℚ} (ha : 0 < a) (b p q : ℚ) :
    affine a b ha.ne' (gen p q) = gen ((p - b) / a) ((q - b) / a) := by
  rw [affine_apply, translate_gen, scale_gen_of_pos ha]

/-- Action of `affine a b` on a generator when `a < 0`: endpoints swap. -/
@[simp] theorem affine_gen_of_neg {a : ℚ} (ha : a < 0) (b p q : ℚ) :
    affine a b ha.ne (gen p q) = gen ((q - b) / a) ((p - b) / a) := by
  rw [affine_apply, translate_gen, scale_gen_of_neg ha]

/-- Affine with `a = 1, b = 0` is the identity. -/
@[simp] theorem affine_one_zero : affine 1 0 one_ne_zero = SigmaFrameHom.id := by
  unfold affine
  rw [scale_of_pos zero_lt_one, scalePos_one]
  apply hom_ext
  intro p q
  rw [SigmaFrameHom.comp_apply, translate_gen]
  simp

/-- Affine with `a = 1` is pure translation. -/
theorem affine_one (b : ℚ) : affine 1 b one_ne_zero = translate b := by
  unfold affine
  rw [scale_of_pos zero_lt_one, scalePos_one]
  apply hom_ext
  intro p q
  rw [SigmaFrameHom.comp_apply]
  simp

/-- Affine with `b = 0` is pure scaling. -/
theorem affine_zero {a : ℚ} (ha : a ≠ 0) : affine a 0 ha = scale a ha := by
  unfold affine
  apply hom_ext
  intro p q
  rw [SigmaFrameHom.comp_apply, translate_gen]
  simp

/-- Negation is affine with `a = -1, b = 0`. -/
theorem affine_neg_one_zero :
    affine (-1) 0 (by norm_num : (-1 : ℚ) ≠ 0) = neg := by
  rw [affine_zero]
  apply hom_ext
  intro p q
  rw [scale_gen_of_neg (by norm_num : (-1 : ℚ) < 0), neg_gen]
  congr 1 <;> ring

end Reals
