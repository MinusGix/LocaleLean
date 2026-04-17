/-
Copyright (c) 2026 LocaleLean contributors. All rights reserved.
Released under Apache 2.0 license.
-/
import LocaleLean.Reals.Neg

/-!
# Translation on 𝔏(ℝ)

For each rational `c : ℚ` the pointfree frame `Reals = 𝔏(ℝ)` carries a
translation σ-frame endomorphism `translate c : Reals →σ Reals` — the
"preimage" of the classical continuous function `x ↦ x + c : ℝ → ℝ`.
On the rational interval generators it acts by subtracting `c`:
`translate c (gen p q) = gen (p - c) (q - c)`.

Because the shift constant `c` is a **rational** (not a general real), the
preimage of a rational interval is still a rational interval, so the
construction stays inside `RealGen` and the σ-frame tensor product is not
needed. This is the natural "partial application at a rational constant" of
the binary addition `+ : ℝ × ℝ → ℝ`.

## Main definitions

* `Reals.translateFun c` — the action on formal interval generators.
* `Reals.translate c : Reals →σ Reals` — the σ-frame hom.

## Main results

* `Reals.translate_gen` — `translate c (gen p q) = gen (p - c) (q - c)`.
* `Reals.translate_zero` — `translate 0 = id`.
* `Reals.translate_comp` — `translate b ∘ translate c = translate (b + c)`.
* `Reals.translate_upperRay` / `translate_lowerRay` — translation shifts rays.
* `Reals.toOpens_comp_translate` — spatiality bridge to `Opens.comap (· + c)`.
-/

universe u

open TopologicalSpace

namespace Reals

/-! ### Action on generators -/

/-- Translation on a rational-interval generator: `(p, q) ↦ gen (p - c) (q - c)`.
Classically, this is `(x ↦ x + c)⁻¹(Ioo p q) = Ioo (p - c) (q - c)`. -/
noncomputable def translateFun (c : ℚ) : RealGen → Reals := fun pq =>
  gen (pq.1 - c) (pq.2 - c)

@[simp] theorem translateFun_apply (c p q : ℚ) :
    translateFun c (p, q) = gen (p - c) (q - c) := rfl

/-- Helper: `FreeσFrame.lift (translateFun c)` applied to a unit generator. -/
@[simp] theorem lift_translateFun_unit (c : ℚ) (pq : RealGen) :
    FreeσFrame.lift (translateFun c) (FreeσFrame.unit pq) =
      gen (pq.1 - c) (pq.2 - c) := by
  rw [FreeσFrame.lift_unit]; rfl

/-! ### `translateFun` respects the four B–M relations -/

private theorem translateFun_R1 (c : ℚ) (p q r s : ℚ) :
    FreeσFrame.lift (translateFun c)
        (formalInterval p q ⊓ formalInterval r s) =
      FreeσFrame.lift (translateFun c)
        (formalInterval (max p r) (min q s)) := by
  rw [show formalInterval p q = FreeσFrame.unit (p, q) from rfl,
      show formalInterval r s = FreeσFrame.unit (r, s) from rfl,
      show formalInterval (max p r) (min q s) =
        FreeσFrame.unit (max p r, min q s) from rfl,
      SigmaFrameHom.map_inf, lift_translateFun_unit, lift_translateFun_unit,
      lift_translateFun_unit]
  -- Goal: gen (p-c) (q-c) ⊓ gen (r-c) (s-c) = gen (max p r - c) (min q s - c)
  rw [gen_inf_gen, max_sub_sub_right, min_sub_sub_right]

private theorem translateFun_R2 (c : ℚ) (p q r s : ℚ)
    (h₁ : p ≤ r) (h₂ : r < q) (h₃ : q ≤ s) :
    FreeσFrame.lift (translateFun c)
        (formalInterval p q ⊔ formalInterval r s) =
      FreeσFrame.lift (translateFun c) (formalInterval p s) := by
  rw [show formalInterval p q = FreeσFrame.unit (p, q) from rfl,
      show formalInterval r s = FreeσFrame.unit (r, s) from rfl,
      show formalInterval p s = FreeσFrame.unit (p, s) from rfl,
      SigmaFrameHom.map_sup, lift_translateFun_unit, lift_translateFun_unit,
      lift_translateFun_unit]
  -- Goal: gen (p-c) (q-c) ⊔ gen (r-c) (s-c) = gen (p-c) (s-c)
  exact gen_sup_gen (sub_le_sub_right h₁ c) (sub_lt_sub_right h₂ c)
    (sub_le_sub_right h₃ c)

private theorem translateFun_R3 (c : ℚ) (p q : ℚ) :
    FreeσFrame.lift (translateFun c) (formalInterval p q) =
      FreeσFrame.lift (translateFun c)
        (SigmaCompleteLattice.σiSup (fun (b : RealGen) =>
          if p < b.1 ∧ b.1 < b.2 ∧ b.2 < q then FreeσFrame.unit b else ⊥)) := by
  rw [show formalInterval p q = FreeσFrame.unit (p, q) from rfl,
      lift_translateFun_unit, SigmaFrameHom.map_σiSup]
  -- Simplify RHS body pointwise.
  have hbody : (fun b : RealGen =>
      FreeσFrame.lift (translateFun c)
        (if p < b.1 ∧ b.1 < b.2 ∧ b.2 < q
          then FreeσFrame.unit b else (⊥ : FreeσFrame RealGen))) =
      (fun b : RealGen =>
        if p < b.1 ∧ b.1 < b.2 ∧ b.2 < q
          then gen (b.1 - c) (b.2 - c) else (⊥ : Reals)) := by
    funext b
    by_cases hb : p < b.1 ∧ b.1 < b.2 ∧ b.2 < q
    · rw [if_pos hb, if_pos hb, lift_translateFun_unit]
    · rw [if_neg hb, if_neg hb, SigmaFrameHom.map_bot]
  rw [hbody]
  -- Goal: gen (p-c) (q-c) =
  --   σiSup (fun b => if p < b.1 ∧ b.1 < b.2 ∧ b.2 < q then gen (b.1 - c) (b.2 - c) else ⊥)
  apply le_antisymm
  · rw [gen_eq_σiSup_interp (p - c) (q - c)]
    apply SigmaCompleteLattice.σiSup_le
    intro b'
    by_cases hb' : p - c < b'.1 ∧ b'.1 < b'.2 ∧ b'.2 < q - c
    · rw [if_pos hb']
      obtain ⟨h1, h2, h3⟩ := hb'
      -- Reindex: b := (b'.1 + c, b'.2 + c). At that index, the RHS is
      -- gen (b.1 - c) (b.2 - c) = gen b'.1 b'.2.
      have hcond : p < (b'.1 + c, b'.2 + c).1 ∧
          (b'.1 + c, b'.2 + c).1 < (b'.1 + c, b'.2 + c).2 ∧
          (b'.1 + c, b'.2 + c).2 < q := by
        refine ⟨?_, ?_, ?_⟩
        · linarith
        · linarith
        · linarith
      have hge := SigmaCompleteLattice.le_σiSup
        (fun b : RealGen =>
          if p < b.1 ∧ b.1 < b.2 ∧ b.2 < q
            then gen (b.1 - c) (b.2 - c) else (⊥ : Reals))
        (b'.1 + c, b'.2 + c)
      change (PresentedRel.unit (R := relation) b' : Reals) ≤ _
      have hcast : (PresentedRel.unit (R := relation) b' : Reals) = gen b'.1 b'.2 := rfl
      rw [hcast]
      calc gen b'.1 b'.2
          = gen ((b'.1 + c, b'.2 + c).1 - c) ((b'.1 + c, b'.2 + c).2 - c) := by
            simp
        _ = (if p < (b'.1 + c, b'.2 + c).1 ∧
              (b'.1 + c, b'.2 + c).1 < (b'.1 + c, b'.2 + c).2 ∧
              (b'.1 + c, b'.2 + c).2 < q
              then gen ((b'.1 + c, b'.2 + c).1 - c) ((b'.1 + c, b'.2 + c).2 - c)
              else (⊥ : Reals)) :=
            (if_pos hcond).symm
        _ ≤ _ := hge
    · rw [if_neg hb']; exact bot_le
  · apply SigmaCompleteLattice.σiSup_le
    intro b
    by_cases hb : p < b.1 ∧ b.1 < b.2 ∧ b.2 < q
    · rw [if_pos hb]
      obtain ⟨h1, h2, h3⟩ := hb
      -- gen (b.1 - c) (b.2 - c) ≤ gen (p - c) (q - c) via gen_le_gen.
      exact gen_le_gen (sub_le_sub_right h1.le c) (sub_le_sub_right h3.le c)
    · rw [if_neg hb]; exact bot_le

private theorem translateFun_R4 (c : ℚ) :
    FreeσFrame.lift (translateFun c) (⊤ : FreeσFrame RealGen) =
      FreeσFrame.lift (translateFun c)
        (SigmaCompleteLattice.σiSup (fun (pq : RealGen) => FreeσFrame.unit pq)) := by
  rw [map_top, SigmaFrameHom.map_σiSup]
  have hbody : (fun pq : RealGen =>
      FreeσFrame.lift (translateFun c) (FreeσFrame.unit pq)) =
      (fun pq : RealGen => gen (pq.1 - c) (pq.2 - c)) := by
    funext pq; rw [lift_translateFun_unit]
  rw [hbody]
  -- Goal: ⊤ = σiSup (fun pq => gen (pq.1 - c) (pq.2 - c))
  apply le_antisymm
  · rw [top_eq_σiSup_gen]
    apply SigmaCompleteLattice.σiSup_le
    intro pq
    have hge := SigmaCompleteLattice.le_σiSup
      (fun pq : RealGen => gen (pq.1 - c) (pq.2 - c)) (pq.1 + c, pq.2 + c)
    change (PresentedRel.unit (R := relation) pq : Reals) ≤ _
    have hcast : (PresentedRel.unit (R := relation) pq : Reals) = gen pq.1 pq.2 := rfl
    rw [hcast]
    calc gen pq.1 pq.2
        = gen ((pq.1 + c, pq.2 + c).1 - c) ((pq.1 + c, pq.2 + c).2 - c) := by simp
      _ ≤ _ := hge
  · exact le_top

theorem translateFun_respects (c : ℚ) {x y : FreeσFrame RealGen}
    (h : Reals.relation x y) :
    FreeσFrame.lift (translateFun c) x = FreeσFrame.lift (translateFun c) y := by
  cases h with
  | R1 p q r s => exact translateFun_R1 c p q r s
  | R2 p q r s h₁ h₂ h₃ => exact translateFun_R2 c p q r s h₁ h₂ h₃
  | R3 p q => exact translateFun_R3 c p q
  | R4 => exact translateFun_R4 c

/-! ### `Reals.translate` -/

/-- Translation on the pointfree frame of reals: for each rational `c`, the
σ-frame hom sending `gen p q ↦ gen (p - c) (q - c)`. Pointfree preimage of
`x ↦ x + c : ℝ → ℝ`. -/
noncomputable def translate (c : ℚ) : Reals →σ Reals :=
  Reals.lift (translateFun c) (translateFun_respects c)

@[simp] theorem translate_gen (c p q : ℚ) :
    translate c (gen p q) = gen (p - c) (q - c) := by
  change Reals.lift (translateFun c) (translateFun_respects c) (gen p q) = _
  rw [Reals.lift_gen]
  rfl

/-- Translation by zero is the identity. -/
@[simp] theorem translate_zero : translate 0 = SigmaFrameHom.id := by
  apply hom_ext
  intro p q
  rw [translate_gen]
  simp

/-- Translation composes by addition of shifts: `translate b ∘ translate c =
translate (b + c)`. Pointfree reflection of `(x ↦ x + b) ∘ (x ↦ x + c) =
(x ↦ x + (b + c))` — classically, but pre-images contravariant. -/
theorem translate_comp (b c : ℚ) :
    (translate c).comp (translate b) = translate (b + c) := by
  apply hom_ext
  intro p q
  rw [SigmaFrameHom.comp_apply, translate_gen, translate_gen, translate_gen]
  congr 1 <;> ring

/-- Applying two translations in sequence is the same as one by the sum. -/
@[simp] theorem translate_translate (b c : ℚ) (a : Reals) :
    translate c (translate b a) = translate (b + c) a := by
  have h := translate_comp b c
  exact congrArg (· a) h

/-- Translation is an automorphism: `translate c ∘ translate (-c) = id`. -/
@[simp] theorem translate_comp_neg (c : ℚ) :
    (translate c).comp (translate (-c)) = SigmaFrameHom.id := by
  rw [translate_comp]
  simp

@[simp] theorem translate_translate_neg (c : ℚ) (a : Reals) :
    translate c (translate (-c) a) = a := by
  rw [translate_translate]; simp

/-! ### Rays shift under translation -/

/-- Translation shifts the upper ray: `translate c (upperRay p) = upperRay (p - c)`. -/
@[simp] theorem translate_upperRay (c p : ℚ) :
    translate c (upperRay p) = upperRay (p - c) := by
  rw [upperRay, SigmaFrameHom.map_σSup, upperRay]
  congr 1
  funext n
  rw [translate_gen]
  -- Goal: gen (p - c) (p + n - c) = gen (p - c) ((p - c) + n)
  congr 1
  ring

/-- Translation shifts the lower ray: `translate c (lowerRay q) = lowerRay (q - c)`. -/
@[simp] theorem translate_lowerRay (c q : ℚ) :
    translate c (lowerRay q) = lowerRay (q - c) := by
  rw [lowerRay, SigmaFrameHom.map_σSup, lowerRay]
  congr 1
  funext n
  rw [translate_gen]
  -- Goal: gen (q - n - c) (q - c) = gen ((q - c) - n) (q - c)
  congr 1
  ring

/-! ### Spatiality bridge

Translation on `Reals` corresponds to the preimage hom of `x ↦ x + c` on
classical opens of `ℝ`. -/

/-- Translation `x ↦ x + c : ℝ → ℝ` packaged as a `ContinuousMap`. -/
noncomputable def continuousTranslate (c : ℚ) : C(ℝ, ℝ) :=
  ⟨fun x => x + (c : ℝ), continuous_add_right _⟩

@[simp] theorem continuousTranslate_apply (c : ℚ) (x : ℝ) :
    continuousTranslate c x = x + (c : ℝ) := rfl

/-- The preimage hom `Opens ℝ →σ Opens ℝ` induced by `x ↦ x + c`. -/
noncomputable def translateOpens (c : ℚ) : Opens ℝ →σ Opens ℝ :=
  SigmaFrameHom.ofFrameHom (Opens.comap (continuousTranslate c))

@[simp] theorem translateOpens_apply (c : ℚ) (U : Opens ℝ) :
    translateOpens c U = Opens.comap (continuousTranslate c) U := rfl

@[simp] theorem translateOpens_intervalOpens (c p q : ℚ) :
    translateOpens c (intervalOpens p q) = intervalOpens (p - c) (q - c) := by
  apply Opens.ext
  change continuousTranslate c ⁻¹' (Set.Ioo (p : ℝ) (q : ℝ)) =
    Set.Ioo ((p - c : ℚ) : ℝ) ((q - c : ℚ) : ℝ)
  ext x
  simp only [Set.mem_preimage, continuousTranslate_apply, Set.mem_Ioo, Rat.cast_sub]
  constructor
  · rintro ⟨h1, h2⟩; exact ⟨by linarith, by linarith⟩
  · rintro ⟨h1, h2⟩; exact ⟨by linarith, by linarith⟩

/-- **Spatiality bridge**: translation on `Reals` corresponds under
spatialization to the preimage hom of classical translation on `ℝ`. -/
theorem toOpens_comp_translate (c : ℚ) :
    toOpens.comp (translate c) = (translateOpens c).comp toOpens := by
  apply hom_ext
  intro p q
  rw [SigmaFrameHom.comp_apply, SigmaFrameHom.comp_apply,
      translate_gen, toOpens_gen, toOpens_gen, translateOpens_intervalOpens]

theorem toOpens_translate (c : ℚ) (a : Reals) :
    toOpens (translate c a) = translateOpens c (toOpens a) := by
  have h := toOpens_comp_translate c
  exact congrArg (· a) h

/-! ### Pullback interaction on `C Reals` -/

namespace C

/-- The "shift by a rational constant" operation on `C Reals`, classically
`f : ℝ → ℝ ↦ (x ↦ f (x + c))`. Defined as pullback along `translate c`. -/
noncomputable def translatePullback (c : ℚ) : C Reals → C Reals :=
  pullback (translate c)

@[simp] theorem translatePullback_apply (c : ℚ) (f : C Reals) (a : Reals) :
    translatePullback c f a = translate c (f a) := rfl

/-- Pulling back a constant along `translate c` leaves it unchanged. -/
@[simp] theorem translatePullback_ofReal (c : ℚ) (x : ℝ) :
    translatePullback c (ofReal x : C Reals) = ofReal x :=
  pullback_ofReal (translate c) x

/-- Translations compose: `translatePullback b ∘ translatePullback c =
translatePullback (b + c)`. -/
theorem translatePullback_translatePullback (b c : ℚ) (f : C Reals) :
    translatePullback c (translatePullback b f) = translatePullback (b + c) f := by
  change pullback (translate c) (pullback (translate b) f) = _
  rw [pullback_comp, translate_comp]
  rfl

end C

end Reals
