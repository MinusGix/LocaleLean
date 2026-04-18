/-
Copyright (c) 2026 LocaleLean contributors. All rights reserved.
Released under Apache 2.0 license.
-/
import LocaleLean.Reals.Continuous

/-!
# Negation on 𝔏(ℝ)

The pointfree frame `Reals = 𝔏(ℝ)` carries a negation σ-frame endomorphism
`neg : Reals →σ Reals` — the "preimage" of the classical continuous function
`x ↦ -x : ℝ → ℝ`. On the rational interval generators it acts by swapping
and negating: `neg (gen p q) = gen (-q) (-p)`.

This is the first pointfree arithmetic operation on `Reals`. It validates the
`Reals.lift` mechanism on a non-trivial concrete operation and establishes the
pattern for further arithmetic (addition, multiplication, which await σ-frame
tensor products in their full pointfree form).

## Main definitions

* `Reals.negFun : RealGen → Reals` — the action of negation on the formal
  interval generators: `(p, q) ↦ gen (-q) (-p)`.
* `Reals.neg : Reals →σ Reals` — the σ-frame hom packaging `negFun` via
  `Reals.lift`, after verifying the four B–M relations.

## Main results

* `Reals.neg_gen` — `neg (gen p q) = gen (-q) (-p)`.
* `Reals.neg_neg` — `neg.comp neg = SigmaFrameHom.id`: negation is an
  involution on `Reals`.
* `Reals.neg_upperRay` / `Reals.neg_lowerRay` — negation swaps rays.
* `Reals.toOpens_comp_neg` — negation intertwines spatiality: on generators,
  `toOpens ∘ neg = (Opens.comap (· ↦ -x)) ∘ toOpens`.

## References

* Banaschewski–Mulvey, *The spectral theory of commutative C*-algebras: the
  constructive spectrum*.
* Picado–Pultr, *Frames and Locales* §XIV — arithmetic on 𝔏(ℝ).
-/

universe u

open TopologicalSpace

namespace Reals

/-! ### Action on generators -/

/-- The action of negation on a rational-interval generator: `(p, q) ↦ gen (-q) (-p)`.
Classically, this is `neg⁻¹(Ioo p q) = Ioo (-q) (-p)`. -/
noncomputable def negFun : RealGen → Reals := fun pq => gen (-pq.2) (-pq.1)

@[simp] theorem negFun_apply (p q : ℚ) : negFun (p, q) = gen (-q) (-p) := rfl

/-- Helper: `FreeσFrame.lift negFun` applied to a generator is `negFun`. -/
@[simp] theorem lift_negFun_unit (pq : RealGen) :
    FreeσFrame.lift negFun (FreeσFrame.unit pq) = gen (-pq.2) (-pq.1) := by
  rw [FreeσFrame.lift_unit]; rfl

/-! ### `negFun` respects the four B–M relations -/

/-- On bounded intervals, `negFun` intertwines meet: R1 is preserved. -/
private theorem negFun_R1 (p q r s : ℚ) :
    FreeσFrame.lift negFun (formalInterval p q ⊓ formalInterval r s) =
      FreeσFrame.lift negFun (formalInterval (max p r) (min q s)) := by
  rw [show formalInterval p q = FreeσFrame.unit (p, q) from rfl,
      show formalInterval r s = FreeσFrame.unit (r, s) from rfl,
      show formalInterval (max p r) (min q s) =
        FreeσFrame.unit (max p r, min q s) from rfl,
      SigmaFrameHom.map_inf, lift_negFun_unit, lift_negFun_unit, lift_negFun_unit]
  -- Goal: gen (-q) (-p) ⊓ gen (-s) (-r) = gen (-(min q s)) (-(max p r))
  rw [gen_inf_gen, max_neg_neg, min_neg_neg]

/-- R2 (overlap union) is preserved: negation reverses the chain. -/
private theorem negFun_R2 (p q r s : ℚ) (h₁ : p ≤ r) (h₂ : r < q) (h₃ : q ≤ s) :
    FreeσFrame.lift negFun (formalInterval p q ⊔ formalInterval r s) =
      FreeσFrame.lift negFun (formalInterval p s) := by
  rw [show formalInterval p q = FreeσFrame.unit (p, q) from rfl,
      show formalInterval r s = FreeσFrame.unit (r, s) from rfl,
      show formalInterval p s = FreeσFrame.unit (p, s) from rfl,
      SigmaFrameHom.map_sup, lift_negFun_unit, lift_negFun_unit, lift_negFun_unit]
  -- Goal: gen (-q) (-p) ⊔ gen (-s) (-r) = gen (-s) (-p)
  -- R2 in Reals: gen a b ⊔ gen c d = gen a d when a ≤ c < b ≤ d.
  -- Pick a = -s, b = -r, c = -q, d = -p.
  -- Check: -s ≤ -q iff q ≤ s ✓; -q < -r iff r < q ✓; -r ≤ -p iff p ≤ r ✓.
  rw [sup_comm]
  exact gen_sup_gen (neg_le_neg h₃) (neg_lt_neg h₂) (neg_le_neg h₁)

/-- R3 (interpolation) is preserved. Reindexing the interpolant family by
`b ↦ (-b.2, -b.1)` converts the negated image back to a standard R3 family for
`gen (-q) (-p)`. -/
private theorem negFun_R3 (p q : ℚ) :
    FreeσFrame.lift negFun (formalInterval p q) =
      FreeσFrame.lift negFun
        (SigmaCompleteLattice.σiSup (fun (b : RealGen) =>
          if p < b.1 ∧ b.1 < b.2 ∧ b.2 < q then FreeσFrame.unit b else ⊥)) := by
  rw [show formalInterval p q = FreeσFrame.unit (p, q) from rfl,
      lift_negFun_unit, SigmaFrameHom.map_σiSup]
  -- Simplify the RHS σiSup body pointwise.
  have hbody : (fun b : RealGen =>
      FreeσFrame.lift negFun (if p < b.1 ∧ b.1 < b.2 ∧ b.2 < q
        then FreeσFrame.unit b else (⊥ : FreeσFrame RealGen))) =
      (fun b : RealGen =>
        if p < b.1 ∧ b.1 < b.2 ∧ b.2 < q
          then gen (-b.2) (-b.1) else (⊥ : Reals)) := by
    funext b
    by_cases hb : p < b.1 ∧ b.1 < b.2 ∧ b.2 < q
    · rw [if_pos hb, if_pos hb, lift_negFun_unit]
    · rw [if_neg hb, if_neg hb, SigmaFrameHom.map_bot]
  rw [hbody]
  -- Goal: gen (-q) (-p) =
  --   σiSup (fun b => if p < b.1 ∧ b.1 < b.2 ∧ b.2 < q then gen (-b.2) (-b.1) else ⊥)
  -- Use R3 on gen (-q) (-p) and reindex.
  apply le_antisymm
  · rw [gen_eq_σiSup_interp (-q) (-p)]
    apply SigmaCompleteLattice.σiSup_le
    intro b'
    by_cases hb' : -q < b'.1 ∧ b'.1 < b'.2 ∧ b'.2 < -p
    · rw [if_pos hb']
      -- reindex: b := (-b'.2, -b'.1). At that index, the RHS is gen b'.1 b'.2.
      obtain ⟨h1, h2, h3⟩ := hb'
      have hcond : p < (-b'.2, -b'.1).1 ∧ (-b'.2, -b'.1).1 < (-b'.2, -b'.1).2 ∧
          (-b'.2, -b'.1).2 < q := by
        refine ⟨?_, ?_, ?_⟩
        · have := neg_lt_neg h3; rwa [neg_neg] at this
        · exact neg_lt_neg h2
        · have := neg_lt_neg h1; rwa [neg_neg] at this
      have hge := SigmaCompleteLattice.le_σiSup
        (fun b : RealGen =>
          if p < b.1 ∧ b.1 < b.2 ∧ b.2 < q
            then gen (-b.2) (-b.1) else (⊥ : Reals))
        (-b'.2, -b'.1)
      change (PresentedRel.unit (R := relation) b' : Reals) ≤ _
      have hcast : (PresentedRel.unit (R := relation) b' : Reals) = gen b'.1 b'.2 := rfl
      rw [hcast]
      calc gen b'.1 b'.2
          = gen (-(-b'.2, -b'.1).2) (-(-b'.2, -b'.1).1) := by simp
        _ = (if p < (-b'.2, -b'.1).1 ∧ (-b'.2, -b'.1).1 < (-b'.2, -b'.1).2 ∧
              (-b'.2, -b'.1).2 < q then gen (-(-b'.2, -b'.1).2) (-(-b'.2, -b'.1).1)
                else (⊥ : Reals)) :=
            (if_pos hcond).symm
        _ ≤ _ := hge
    · rw [if_neg hb']; exact bot_le
  · apply SigmaCompleteLattice.σiSup_le
    intro b
    by_cases hb : p < b.1 ∧ b.1 < b.2 ∧ b.2 < q
    · rw [if_pos hb]
      obtain ⟨h1, h2, h3⟩ := hb
      -- gen (-b.2) (-b.1) ≤ gen (-q) (-p) via gen_le_gen: -q ≤ -b.2 and -b.1 ≤ -p.
      exact gen_le_gen (neg_le_neg h3.le) (neg_le_neg h1.le)
    · rw [if_neg hb]; exact bot_le

/-- R4 (intervals exhaust) is preserved. The family reindexes under negation:
`(p, q) ↔ (-q, -p)` is a bijection on `ℚ × ℚ`. -/
private theorem negFun_R4 :
    FreeσFrame.lift negFun (⊤ : FreeσFrame RealGen) =
      FreeσFrame.lift negFun
        (SigmaCompleteLattice.σiSup (fun (pq : RealGen) => FreeσFrame.unit pq)) := by
  rw [map_top, SigmaFrameHom.map_σiSup]
  have hbody : (fun pq : RealGen => FreeσFrame.lift negFun (FreeσFrame.unit pq)) =
      (fun pq : RealGen => gen (-pq.2) (-pq.1)) := by
    funext pq; rw [lift_negFun_unit]
  rw [hbody]
  -- Goal: ⊤ = σiSup (fun pq => gen (-pq.2) (-pq.1))
  apply le_antisymm
  · rw [top_eq_σiSup_gen]
    apply SigmaCompleteLattice.σiSup_le
    intro pq
    -- At index (-pq.2, -pq.1), the RHS family has gen (-(-pq.1)) (-(-pq.2)) = gen pq.1 pq.2.
    have hge := SigmaCompleteLattice.le_σiSup
      (fun pq : RealGen => gen (-pq.2) (-pq.1)) (-pq.2, -pq.1)
    change (PresentedRel.unit (R := relation) pq : Reals) ≤ _
    have hcast : (PresentedRel.unit (R := relation) pq : Reals) = gen pq.1 pq.2 := rfl
    rw [hcast]
    calc gen pq.1 pq.2
        = gen (-(-pq.2, -pq.1).2) (-(-pq.2, -pq.1).1) := by simp
      _ ≤ _ := hge
  · exact le_top

/-- `negFun` respects the four Banaschewski–Mulvey relations, so it lifts to a
σ-frame hom `Reals →σ Reals`. -/
theorem negFun_respects {x y : FreeσFrame RealGen} (h : Reals.relation x y) :
    FreeσFrame.lift negFun x = FreeσFrame.lift negFun y := by
  cases h with
  | R1 p q r s => exact negFun_R1 p q r s
  | R2 p q r s h₁ h₂ h₃ => exact negFun_R2 p q r s h₁ h₂ h₃
  | R3 p q => exact negFun_R3 p q
  | R4 => exact negFun_R4

/-! ### `Reals.neg` -/

/-- Negation on the pointfree frame of reals: the σ-frame hom sending each
generator `gen p q` to `gen (-q) (-p)`. Pointfree preimage of `x ↦ -x`. -/
noncomputable def neg : Reals →σ Reals := Reals.lift negFun negFun_respects

@[simp] theorem neg_gen (p q : ℚ) : neg (gen p q) = gen (-q) (-p) := by
  change Reals.lift negFun negFun_respects (gen p q) = _
  rw [Reals.lift_gen]
  rfl

/-- **Involution**: double negation is the identity on `Reals`. -/
@[simp] theorem neg_neg : neg.comp neg = SigmaFrameHom.id := by
  apply hom_ext
  intro p q
  rw [SigmaFrameHom.comp_apply, neg_gen, neg_gen]
  simp

/-- Applying `neg` twice to any element is the identity. -/
@[simp] theorem neg_neg_apply (a : Reals) : neg (neg a) = a := by
  have h : neg.comp neg = SigmaFrameHom.id := neg_neg
  exact congrArg (· a) h

/-! ### Rays swap under negation -/

/-- Negation swaps the upper ray `(p, ∞)` with the lower ray `(-∞, -p)`. -/
@[simp] theorem neg_upperRay (p : ℚ) : neg (upperRay p) = lowerRay (-p) := by
  rw [upperRay, SigmaFrameHom.map_σSup, lowerRay]
  congr 1
  funext n
  rw [neg_gen]
  -- Goal: gen (-(p + n)) (-p) = gen (-p - n) (-p)
  congr 1
  ring

/-- Negation swaps the lower ray `(-∞, q)` with the upper ray `(-q, ∞)`. -/
@[simp] theorem neg_lowerRay (q : ℚ) : neg (lowerRay q) = upperRay (-q) := by
  rw [lowerRay, SigmaFrameHom.map_σSup, upperRay]
  congr 1
  funext n
  rw [neg_gen]
  -- Goal: gen (-q) (-(q - n)) = gen (-q) (-q + n)
  congr 1
  ring

/-! ### Spatiality bridge

Negation on `Reals` is the "preimage hom" of the classical continuous negation
`x ↦ -x : ℝ → ℝ`. Formally: `toOpens ∘ neg` equals `(Opens.comap c_neg) ∘ toOpens`
where `c_neg` is the negation `ℝ → ℝ` as a `ContinuousMap`. -/

/-- Negation `x ↦ -x : ℝ → ℝ` packaged as a `ContinuousMap`. -/
noncomputable def continuousNeg : C(ℝ, ℝ) := ⟨fun x => -x, continuous_neg⟩

@[simp] theorem continuousNeg_apply (x : ℝ) : continuousNeg x = -x := rfl

/-- The preimage hom `Opens ℝ →σ Opens ℝ` induced by `x ↦ -x`. -/
noncomputable def negOpens : Opens ℝ →σ Opens ℝ :=
  SigmaFrameHom.ofFrameHom (Opens.comap continuousNeg)

@[simp] theorem negOpens_apply (U : Opens ℝ) :
    negOpens U = Opens.comap continuousNeg U := rfl

@[simp] theorem negOpens_intervalOpens (p q : ℚ) :
    negOpens (intervalOpens p q) = intervalOpens (-q) (-p) := by
  apply Opens.ext
  change continuousNeg ⁻¹' (Set.Ioo (p : ℝ) (q : ℝ)) =
    Set.Ioo ((-q : ℚ) : ℝ) ((-p : ℚ) : ℝ)
  ext x
  simp only [Set.mem_preimage, continuousNeg_apply, Set.mem_Ioo, Rat.cast_neg]
  constructor
  · rintro ⟨h1, h2⟩; exact ⟨by linarith, by linarith⟩
  · rintro ⟨h1, h2⟩; exact ⟨by linarith, by linarith⟩

/-- **Spatiality bridge**: negation on `Reals` corresponds under spatialization
to the preimage hom of classical negation on `ℝ`. -/
theorem toOpens_comp_neg : toOpens.comp neg = negOpens.comp toOpens := by
  apply hom_ext
  intro p q
  rw [SigmaFrameHom.comp_apply, SigmaFrameHom.comp_apply,
      neg_gen, toOpens_gen, toOpens_gen, negOpens_intervalOpens]

/-- Pointwise form of the spatiality bridge. -/
theorem toOpens_neg (a : Reals) : toOpens (neg a) = negOpens (toOpens a) := by
  have h := toOpens_comp_neg
  exact congrArg (· a) h

/-! ### Pullback interaction on `C Reals` -/

namespace C

/-- The "compose-with-neg" substitution on `C Reals`, corresponding classically
to `f : ℝ → ℝ ↦ (x ↦ f (-x))`. Defined as the `pullback` along the σ-frame
endomorphism `neg : Reals →σ Reals`.

**Note:** this is input-side reflection, *not* arithmetic negation. The
arithmetic negation `(x ↦ -f(x))` is `C.neg` below, defined for any
target σ-frame. -/
noncomputable def negPullback : C Reals → C Reals := pullback neg

@[simp] theorem negPullback_apply (f : C Reals) (a : Reals) :
    negPullback f a = neg (f a) := rfl

/-- Pulling back a constant function along `neg` gives the same constant:
constants are invariant under any pullback. -/
@[simp] theorem negPullback_ofReal (x : ℝ) :
    negPullback (ofReal x : C Reals) = ofReal x :=
  pullback_ofReal neg x

/-- `negPullback` is an involution on `C Reals`. -/
@[simp] theorem negPullback_negPullback (f : C Reals) :
    negPullback (negPullback f) = f := by
  change pullback neg (pullback neg f) = f
  rw [pullback_comp, neg_neg]
  exact pullback_id f

/-! ### Arithmetic negation on `C X`

For `f : C X = Reals →σ X`, the arithmetic negation `C.neg f` is the σ-frame
hom corresponding classically to `x ↦ -f(x)`. Defined as `f.comp Reals.neg`:
composing the codomain-side preimage of `neg : ℝ → ℝ` on the right acts
classically as post-composition with negation on values. -/

variable {X : Type u} [SigmaFrame X]

/-- Arithmetic negation on continuous real-valued functions:
`C.neg f := f.comp neg`. Classically `x ↦ -f(x)`. -/
noncomputable def neg (f : C X) : C X := f.comp Reals.neg

@[simp] theorem neg_apply (f : C X) (a : Reals) :
    C.neg f a = f (Reals.neg a) := rfl

@[simp] theorem neg_gen (f : C X) (p q : ℚ) :
    C.neg f (gen p q) = f (gen (-q) (-p)) := by
  change f (Reals.neg (gen p q)) = _
  rw [Reals.neg_gen]

/-- `C.neg` is an involution: `C.neg (C.neg f) = f`. -/
@[simp] theorem neg_neg (f : C X) : C.neg (C.neg f) = f := by
  change (f.comp Reals.neg).comp Reals.neg = f
  rw [SigmaFrameHom.comp_assoc, Reals.neg_neg, SigmaFrameHom.comp_id]

/-- `C.neg` on a constant is the constant of the negation. -/
@[simp] theorem neg_ofReal (x : ℝ) :
    C.neg (ofReal x : C X) = (ofReal (-x) : C X) := by
  apply Reals.hom_ext
  intro p q
  rw [neg_gen]
  by_cases hpq : (p : ℝ) < -x ∧ -x < (q : ℝ)
  · -- -x ∈ (p, q) iff x ∈ (-q, -p).
    have hmem : ((-q : ℚ) : ℝ) < x ∧ x < ((-p : ℚ) : ℝ) := by
      refine ⟨?_, ?_⟩ <;> push_cast <;> linarith [hpq.1, hpq.2]
    rw [ofReal_gen_of_mem x (-q) (-p) hmem, ofReal_gen_of_mem (-x) p q hpq]
  · have hnot : ¬ (((-q : ℚ) : ℝ) < x ∧ x < ((-p : ℚ) : ℝ)) := by
      intro ⟨h1, h2⟩
      apply hpq
      refine ⟨?_, ?_⟩
      · push_cast at h2; linarith
      · push_cast at h1; linarith
    rw [ofReal_gen_of_not_mem x (-q) (-p) hnot,
        ofReal_gen_of_not_mem (-x) p q hpq]

/-- **Naturality under post-composition**: `C.neg` commutes with composing
by any σ-frame hom (even one crossing universes). -/
theorem comp_neg {Y : Type*} [SigmaFrame Y] (h : X →σ Y) (f : C X) :
    h.comp (C.neg f) = C.neg (h.comp f) := by
  change h.comp (f.comp Reals.neg) = (h.comp f).comp Reals.neg
  rw [SigmaFrameHom.comp_assoc]

/-- **PointOfReal bridge for negation**: if `pt : Point X` classically
evaluates `f` to `a`, then it evaluates `C.neg f` to `-a`. -/
theorem neg_of_pointOfReal {pt : Point X} {f : C X} {a : ℝ}
    (hf : pt.comp f = pointOfReal a) :
    pt.comp (C.neg f) = pointOfReal (-a) := by
  rw [C.comp_neg pt f, hf]
  -- Goal: C.neg (pointOfReal a) = pointOfReal (-a).
  apply Reals.hom_ext
  intro p q
  rw [neg_apply, Reals.neg_gen, pointOfReal_gen, pointOfReal_gen]
  apply propext
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨?_, ?_⟩ <;> push_cast at * <;> linarith
  · rintro ⟨h1, h2⟩
    refine ⟨?_, ?_⟩ <;> push_cast at * <;> linarith

end C

end Reals
