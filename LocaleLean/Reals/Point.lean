/-
Copyright (c) 2026 LocaleLean contributors. All rights reserved.
Released under Apache 2.0 license.
-/
import LocaleLean.Reals
import LocaleLean.Reals.ToOpens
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

/-! ### Bridge: `pointOfReal` and `toOpens`

The two comparison maps we've built — `pointOfReal : ℝ → Point Reals` and
`toOpens : Reals →σ Opens ℝ` — are related by membership: the proposition
"`x` is in the pointfree open `a`" coincides with "`x` lies in the classical
open `toOpens a`". -/

/-- The σ-frame hom `Opens ℝ →σ Prop` sending each classical open `U` to the
proposition `x ∈ U`. Membership at `x` as a point of `Opens ℝ`. -/
def pointOfOpens (x : ℝ) : TopologicalSpace.Opens ℝ →σ Prop where
  toFun U := (x : ℝ) ∈ (U : Set ℝ)
  map_inf' U V := by
    apply propext
    refine ⟨fun h => ⟨h.1, h.2⟩, fun h => ⟨h.1, h.2⟩⟩
  map_top' := propext ⟨fun _ => trivial, fun _ => Set.mem_univ x⟩
  map_bot' := propext ⟨fun h => absurd h (Set.notMem_empty x), fun h => h.elim⟩
  map_σSup' s := by
    apply propext
    change x ∈ (⨆ n, s n : TopologicalSpace.Opens ℝ) ↔
      SigmaCompleteLattice.σSup (fun n => x ∈ (s n : Set ℝ))
    rw [Point.σSup_prop_iff, TopologicalSpace.Opens.mem_iSup]
    rfl

@[simp] theorem pointOfOpens_apply (x : ℝ) (U : TopologicalSpace.Opens ℝ) :
    pointOfOpens x U ↔ (x : ℝ) ∈ (U : Set ℝ) := Iff.rfl

/-- The point `pointOfReal x` factors through `toOpens`: it is the composition
of the classical spatialization with membership at `x`. -/
theorem pointOfReal_eq_pointOfOpens_comp_toOpens (x : ℝ) :
    pointOfReal x = (pointOfOpens x).comp toOpens := by
  symm
  change _ = Reals.lift (memOfReal x) (memOfReal_respects x)
  apply Reals.lift_unique
  intro p q
  change pointOfOpens x (toOpens (gen p q)) = memOfReal x (p, q)
  rw [toOpens_gen]
  rfl

/-- **Membership bridge**: `pointOfReal x a` is the classical proposition
"`x` lies in `toOpens a`". -/
theorem pointOfReal_mem_iff (x : ℝ) (a : Reals) :
    pointOfReal x a ↔ (x : ℝ) ∈ ((toOpens a : TopologicalSpace.Opens ℝ) : Set ℝ) := by
  rw [pointOfReal_eq_pointOfOpens_comp_toOpens]
  rfl

/-! ### `realOfPoint` — extracting a real from a point

This is the "inverse" direction of `pointOfReal`. Given a point `f : Point Reals`,
the associated real is `sSup` (in ℝ, via the rational cast) of the *lower cut*
`{q : ℚ | q is strictly below f}`.

Uses classical completeness of `ℝ`. We prove only the **forward round-trip**
`realOfPoint (pointOfReal x) = x`; the reverse (`pointOfReal ∘ realOfPoint = id`)
needs more infrastructure (nonemptiness / boundedness of the cut for a general
point via R1/R4) and is deferred. -/

/-- The Dedekind lower cut of a point: rationals `q` for which the point is
"true" on some interval strictly above `q`. For `pointOfReal x`, this recovers
`{q : ℚ | (q : ℝ) < x}`. -/
def lowerCut (f : Point Reals) : Set ℚ :=
  {q : ℚ | ∃ q' : ℚ, q < q' ∧ f (gen q q')}

theorem lowerCut_pointOfReal (x : ℝ) :
    lowerCut (pointOfReal x) = {q : ℚ | (q : ℝ) < x} := by
  ext q
  simp only [lowerCut, Set.mem_setOf_eq, pointOfReal_gen]
  constructor
  · rintro ⟨_, _, hqx, _⟩; exact hqx
  · intro hqx
    obtain ⟨q', hxq'⟩ := exists_rat_gt x
    refine ⟨q', ?_, hqx, hxq'⟩
    exact_mod_cast hqx.trans hxq'

/-- Classical extraction of a real from a point of 𝔏(ℝ). The real is the
supremum (in `ℝ`) of the image of the lower cut under the rational cast. -/
noncomputable def realOfPoint (f : Point Reals) : ℝ :=
  sSup (((↑) : ℚ → ℝ) '' lowerCut f)

/-- Forward round-trip: extracting a real from `pointOfReal x` recovers `x`. -/
theorem realOfPoint_pointOfReal (x : ℝ) : realOfPoint (pointOfReal x) = x := by
  unfold realOfPoint
  rw [lowerCut_pointOfReal]
  set S : Set ℝ := ((↑) : ℚ → ℝ) '' {q : ℚ | (q : ℝ) < x}
  have hNE : S.Nonempty := by
    obtain ⟨q, hq⟩ := exists_rat_lt x
    exact ⟨q, q, hq, rfl⟩
  have hBdd : BddAbove S :=
    ⟨x, by rintro _ ⟨q, hq, rfl⟩; exact le_of_lt hq⟩
  apply le_antisymm
  · exact csSup_le hNE (by rintro _ ⟨q, hq, rfl⟩; exact le_of_lt hq)
  · by_contra hlt
    push_neg at hlt
    obtain ⟨q, hSq, hqx⟩ := exists_rat_btwn hlt
    have hmem : (q : ℝ) ∈ S := ⟨q, hqx, rfl⟩
    linarith [le_csSup hBdd hmem]

end Reals
