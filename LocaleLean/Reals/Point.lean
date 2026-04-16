/-
Copyright (c) 2026 LocaleLean contributors. All rights reserved.
Released under Apache 2.0 license.
-/
import LocaleLean.Reals
import LocaleLean.Point
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Data.Rat.Cast.Order

/-!
# Points of 𝔏(ℝ) from real numbers

Every real number `x : ℝ` induces a *point* of the pointfree frame of reals
`Reals`, i.e. a σ-frame hom `Reals →σ Prop`. The point corresponding to `x`
sends each generator `gen p q` to the proposition "`x` lies in `(↑p, ↑q)`".

This is the "easy direction" of the bijection between points of 𝔏(ℝ) and
(constructive) Dedekind cuts. The other direction (extracting a real from a
general point) requires classical completeness and isn't attempted here.

## Main definitions

* `Reals.memOfReal x pq` — the predicate "`↑pq.1 < x ∧ x < ↑pq.2`"
* `Reals.pointOfReal x : Point Reals` — the induced point

## References

* Banaschewski–Mulvey, *Stone-Čech compactification of locales II*.
* Picado–Pultr, *Frames and Locales* §XIV.1 — points of 𝔏(ℝ) as Dedekind cuts.
-/

universe u

namespace Reals

/-- The membership predicate for a real `x` on a rational interval generator:
`(p, q) ↦ (↑p < x ∧ x < ↑q)`. -/
def memOfReal (x : ℝ) (pq : RealGen) : Prop :=
  ((pq.1 : ℝ) < x) ∧ (x < (pq.2 : ℝ))

@[simp] theorem memOfReal_apply (x : ℝ) (p q : ℚ) :
    memOfReal x (p, q) ↔ ((p : ℝ) < x ∧ x < (q : ℝ)) := Iff.rfl

/-- Helper: `FreeσFrame.lift (memOfReal x)` on a generator reduces. -/
@[simp] theorem lift_memOfReal_unit (x : ℝ) (pq : RealGen) :
    FreeσFrame.lift (memOfReal x) (FreeσFrame.unit pq) = memOfReal x pq :=
  FreeσFrame.lift_unit _ _

/-! ### The predicate respects each B–M relation -/

theorem memOfReal_respects (x : ℝ) {a b : FreeσFrame RealGen}
    (h : Reals.relation a b) :
    FreeσFrame.lift (memOfReal x) a = FreeσFrame.lift (memOfReal x) b := by
  cases h with
  | R1 p q r s =>
    rw [show formalInterval p q = FreeσFrame.unit (p, q) from rfl,
        show formalInterval r s = FreeσFrame.unit (r, s) from rfl,
        show formalInterval (max p r) (min q s)
            = FreeσFrame.unit (max p r, min q s) from rfl,
        SigmaFrameHom.map_inf, lift_memOfReal_unit, lift_memOfReal_unit,
        lift_memOfReal_unit]
    -- On Prop, ⊓ = And. Want: (p<x ∧ x<q) ∧ (r<x ∧ x<s) = (max p r < x ∧ x < min q s)
    apply propext
    change (((p : ℝ) < x ∧ x < (q : ℝ)) ∧ ((r : ℝ) < x ∧ x < (s : ℝ))) ↔
           (((max p r : ℚ) : ℝ) < x ∧ x < ((min q s : ℚ) : ℝ))
    rw [Rat.cast_max, Rat.cast_min, max_lt_iff, lt_min_iff]
    tauto
  | R2 p q r s h₁ h₂ h₃ =>
    rw [show formalInterval p q = FreeσFrame.unit (p, q) from rfl,
        show formalInterval r s = FreeσFrame.unit (r, s) from rfl,
        show formalInterval p s = FreeσFrame.unit (p, s) from rfl,
        SigmaFrameHom.map_sup, lift_memOfReal_unit, lift_memOfReal_unit,
        lift_memOfReal_unit]
    apply propext
    change (((p : ℝ) < x ∧ x < (q : ℝ)) ∨ ((r : ℝ) < x ∧ x < (s : ℝ))) ↔
           ((p : ℝ) < x ∧ x < (s : ℝ))
    have h₁ℝ : (p : ℝ) ≤ (r : ℝ) := Rat.cast_le.mpr h₁
    have h₂ℝ : (r : ℝ) < (q : ℝ) := Rat.cast_lt.mpr h₂
    have h₃ℝ : (q : ℝ) ≤ (s : ℝ) := Rat.cast_le.mpr h₃
    constructor
    · rintro (⟨hp, hq⟩ | ⟨hr, hs⟩)
      · exact ⟨hp, hq.trans_le h₃ℝ⟩
      · exact ⟨h₁ℝ.trans_lt hr, hs⟩
    · rintro ⟨hpx, hxs⟩
      by_cases hxq : x < (q : ℝ)
      · exact Or.inl ⟨hpx, hxq⟩
      · push_neg at hxq
        exact Or.inr ⟨h₂ℝ.trans_le hxq, hxs⟩
  | R3 p q =>
    rw [show formalInterval p q = FreeσFrame.unit (p, q) from rfl,
        lift_memOfReal_unit, SigmaFrameHom.map_σiSup]
    -- Simplify the σiSup body pointwise.
    have step : (fun b : RealGen =>
        FreeσFrame.lift (memOfReal x) (if p < b.1 ∧ b.1 < b.2 ∧ b.2 < q
          then FreeσFrame.unit b else (⊥ : FreeσFrame RealGen))) =
        (fun b : RealGen =>
          if p < b.1 ∧ b.1 < b.2 ∧ b.2 < q then memOfReal x b else (False : Prop)) := by
      funext b
      by_cases hb : p < b.1 ∧ b.1 < b.2 ∧ b.2 < q
      · rw [if_pos hb, if_pos hb, lift_memOfReal_unit]
      · rw [if_neg hb, if_neg hb, SigmaFrameHom.map_bot]
        rfl
    rw [step]
    apply propext
    rw [Point.σiSup_prop_iff]
    change ((p : ℝ) < x ∧ x < (q : ℝ)) ↔
      ∃ b : RealGen, if p < b.1 ∧ b.1 < b.2 ∧ b.2 < q then memOfReal x b else False
    constructor
    · rintro ⟨hpx, hxq⟩
      obtain ⟨r, hpr, hrx⟩ := exists_rat_btwn hpx
      obtain ⟨s, hxs, hsq⟩ := exists_rat_btwn hxq
      refine ⟨(r, s), ?_⟩
      have hpR : p < r := by exact_mod_cast hpr
      have hsQ : s < q := by exact_mod_cast hsq
      have hrs : r < s := by exact_mod_cast (hrx.trans hxs)
      rw [if_pos ⟨hpR, hrs, hsQ⟩]
      exact ⟨hrx, hxs⟩
    · rintro ⟨b, hb⟩
      by_cases h : p < b.1 ∧ b.1 < b.2 ∧ b.2 < q
      · rw [if_pos h] at hb
        exact ⟨(Rat.cast_lt.mpr h.1).trans hb.1, hb.2.trans (Rat.cast_lt.mpr h.2.2)⟩
      · rw [if_neg h] at hb
        exact hb.elim
  | R4 =>
    rw [map_top, SigmaFrameHom.map_σiSup]
    have step : (fun pq : RealGen =>
        FreeσFrame.lift (memOfReal x) (FreeσFrame.unit pq)) =
        (fun pq : RealGen => memOfReal x pq) := by
      funext pq; rw [lift_memOfReal_unit]
    rw [step]
    apply propext
    rw [Point.σiSup_prop_iff]
    change True ↔ ∃ pq : RealGen, ((pq.1 : ℝ) < x ∧ x < (pq.2 : ℝ))
    refine ⟨fun _ => ?_, fun _ => trivial⟩
    obtain ⟨p, hpx⟩ := exists_rat_lt x
    obtain ⟨q, hxq⟩ := exists_rat_gt x
    exact ⟨(p, q), hpx, hxq⟩

/-! ### `pointOfReal` -/

/-- The point of 𝔏(ℝ) corresponding to a real `x`: each generator `gen p q` is
sent to the proposition "`x ∈ (↑p, ↑q)`". -/
noncomputable def pointOfReal (x : ℝ) : Point Reals :=
  Reals.lift (memOfReal x) (memOfReal_respects x)

@[simp] theorem pointOfReal_gen (x : ℝ) (p q : ℚ) :
    pointOfReal x (gen p q) ↔ ((p : ℝ) < x ∧ x < (q : ℝ)) := by
  change Reals.lift (memOfReal x) (memOfReal_respects x) (gen p q) ↔ _
  rw [Reals.lift_gen]
  rfl

/-! ### A basic injectivity fact -/

/-- If `x < y` then `pointOfReal x ≠ pointOfReal y`: any rational strictly
between `x` and `y` produces a generator that separates them. -/
theorem pointOfReal_ne_of_lt {x y : ℝ} (h : x < y) :
    pointOfReal x ≠ pointOfReal y := by
  obtain ⟨q, hxq, hqy⟩ := exists_rat_btwn h
  obtain ⟨p, hp⟩ := exists_rat_lt x
  intro hxy
  have h_in : pointOfReal x (gen p q) := by
    rw [pointOfReal_gen]; exact ⟨hp, hxq⟩
  rw [hxy, pointOfReal_gen] at h_in
  exact absurd (h_in.2.trans hqy) (lt_irrefl y)

/-- Distinct real numbers give distinct points of 𝔏(ℝ). -/
theorem pointOfReal_injective : Function.Injective pointOfReal := by
  intro x y hxy
  rcases lt_trichotomy x y with h | h | h
  · exact absurd hxy (pointOfReal_ne_of_lt h)
  · exact h
  · exact absurd hxy.symm (pointOfReal_ne_of_lt h)

end Reals
