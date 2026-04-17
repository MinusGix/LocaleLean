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

/-! ### Reverse round-trip: `pointOfReal ∘ realOfPoint = id`

For the reverse direction we use R4 (every point is non-trivial) to get
nonemptiness and boundedness of the lower cut, and introduce the symmetric
**upper cut** so we can derive `realOfPoint f < q → ∃ t ∈ upperCut f, t < q`
via the "cut-touching" lemma `sSup lowerCut = sInf upperCut` (proved by R2
contradiction). The main theorem uses R3 (interpolation) for the forward
direction and R1 (meet) for the backward direction of generator agreement. -/

/-- The Dedekind upper cut of a point. -/
def upperCut (f : Point Reals) : Set ℚ :=
  {t : ℚ | ∃ t' : ℚ, t' < t ∧ f (gen t' t)}

theorem upperCut_pointOfReal (x : ℝ) :
    upperCut (pointOfReal x) = {t : ℚ | x < (t : ℝ)} := by
  ext t
  simp only [upperCut, Set.mem_setOf_eq, pointOfReal_gen]
  constructor
  · rintro ⟨_, _, _, hxt⟩; exact hxt
  · intro hxt
    obtain ⟨t', ht'x⟩ := exists_rat_lt x
    refine ⟨t', ?_, ht'x, hxt⟩
    exact_mod_cast ht'x.trans hxt

section Reverse

variable (f : Point Reals)

/-- Every point has at least one non-degenerate "true" generator (via R4). -/
private theorem exists_true_gen :
    ∃ p₀ q₀ : ℚ, p₀ < q₀ ∧ f (gen p₀ q₀) := by
  have h : f (⊤ : Reals) := by rw [SigmaFrameHom.map_top]; trivial
  rw [top_eq_σiSup_gen, SigmaFrameHom.map_σiSup, Point.σiSup_prop_iff] at h
  obtain ⟨pq, hpq⟩ := h
  have hfgen : f (gen pq.1 pq.2) := hpq
  refine ⟨pq.1, pq.2, ?_, hfgen⟩
  by_contra hle
  push_neg at hle
  rw [gen_eq_bot_of_ge hle, SigmaFrameHom.map_bot] at hfgen
  exact hfgen

theorem lowerCut_nonempty : (lowerCut f).Nonempty := by
  obtain ⟨p₀, q₀, hpq, hf⟩ := exists_true_gen f
  exact ⟨p₀, q₀, hpq, hf⟩

theorem lowerCut_bddAbove : BddAbove (lowerCut f) := by
  obtain ⟨p₀, q₀, hpq, hftrue⟩ := exists_true_gen f
  refine ⟨q₀, ?_⟩
  rintro u ⟨u', huu', hfuu'⟩
  by_contra hlt
  push_neg at hlt
  have hp₀u : p₀ < u := hpq.trans hlt
  have hq₀u' : q₀ < u' := hlt.trans huu'
  have hmeet : f (gen u u' ⊓ gen p₀ q₀) := by
    rw [SigmaFrameHom.map_inf]; exact ⟨hfuu', hftrue⟩
  rw [gen_inf_gen, max_eq_left hp₀u.le, min_eq_right hq₀u'.le] at hmeet
  rw [gen_eq_bot_of_ge hlt.le, SigmaFrameHom.map_bot] at hmeet
  exact hmeet

theorem upperCut_nonempty : (upperCut f).Nonempty := by
  obtain ⟨p₀, q₀, hpq, hf⟩ := exists_true_gen f
  exact ⟨q₀, p₀, hpq, hf⟩

theorem upperCut_bddBelow : BddBelow (upperCut f) := by
  obtain ⟨p₀, q₀, hpq, hftrue⟩ := exists_true_gen f
  refine ⟨p₀, ?_⟩
  rintro t ⟨t', ht't, hft't⟩
  by_contra hlt
  push_neg at hlt
  have ht'p₀ : t' < p₀ := ht't.trans hlt
  have htq₀ : t < q₀ := hlt.trans hpq
  have hmeet : f (gen p₀ q₀ ⊓ gen t' t) := by
    rw [SigmaFrameHom.map_inf]; exact ⟨hftrue, hft't⟩
  rw [gen_inf_gen, max_eq_left ht'p₀.le, min_eq_right htq₀.le] at hmeet
  rw [gen_eq_bot_of_ge hlt.le, SigmaFrameHom.map_bot] at hmeet
  exact hmeet

private theorem lowerCut_lt_upperCut :
    ∀ u ∈ lowerCut f, ∀ t ∈ upperCut f, u < t := by
  rintro u ⟨u', huu', hfuu'⟩ t ⟨t', ht't, hft't⟩
  by_contra h
  push_neg at h
  have ht'u : t' < u := ht't.trans_le h
  have htu' : t < u' := h.trans_lt huu'
  have hmeet : f (gen u u' ⊓ gen t' t) := by
    rw [SigmaFrameHom.map_inf]; exact ⟨hfuu', hft't⟩
  rw [gen_inf_gen, max_eq_left ht'u.le, min_eq_right htu'.le] at hmeet
  rw [gen_eq_bot_of_ge h, SigmaFrameHom.map_bot] at hmeet
  exact hmeet

/-- **Cut-touching lemma**: the supremum of the lower cut equals the infimum
of the upper cut (both in ℝ via rational cast). Proved by contradiction using
R2 applied to the "gap rationals". -/
theorem sSup_lowerCut_eq_sInf_upperCut :
    sSup (((↑) : ℚ → ℝ) '' lowerCut f) = sInf (((↑) : ℚ → ℝ) '' upperCut f) := by
  set L : Set ℝ := ((↑) : ℚ → ℝ) '' lowerCut f
  set U : Set ℝ := ((↑) : ℚ → ℝ) '' upperCut f
  have hL_NE : L.Nonempty := (lowerCut_nonempty f).image _
  have hU_NE : U.Nonempty := (upperCut_nonempty f).image _
  have hL_bdd : BddAbove L := by
    obtain ⟨q₀, hq₀⟩ := lowerCut_bddAbove f
    exact ⟨q₀, by rintro _ ⟨u, hu, rfl⟩; exact_mod_cast hq₀ hu⟩
  have hU_bdd : BddBelow U := by
    obtain ⟨p₀, hp₀⟩ := upperCut_bddBelow f
    exact ⟨p₀, by rintro _ ⟨t, ht, rfl⟩; exact_mod_cast hp₀ ht⟩
  have hLU : ∀ a ∈ L, ∀ b ∈ U, a ≤ b := by
    rintro _ ⟨u, hu, rfl⟩ _ ⟨t, ht, rfl⟩
    exact_mod_cast (lowerCut_lt_upperCut f u hu t ht).le
  have h_le : sSup L ≤ sInf U := by
    apply le_csInf hU_NE
    intro b hb
    exact csSup_le hL_NE (fun a ha => hLU a ha b hb)
  apply le_antisymm h_le
  by_contra hne
  push_neg at hne
  obtain ⟨r', hSupr', hr'Inf⟩ := exists_rat_btwn hne
  obtain ⟨r, hr'r, hrInf⟩ := exists_rat_btwn hr'Inf
  obtain ⟨p₀, q₀, hp₀q₀, hftrue⟩ := exists_true_gen f
  have hp₀_mem_L : (p₀ : ℝ) ∈ L := ⟨p₀, ⟨q₀, hp₀q₀, hftrue⟩, rfl⟩
  have hq₀_mem_U : (q₀ : ℝ) ∈ U := ⟨q₀, ⟨p₀, hp₀q₀, hftrue⟩, rfl⟩
  have hp₀_le_sup : (p₀ : ℝ) ≤ sSup L := le_csSup hL_bdd hp₀_mem_L
  have hq₀_ge_inf : sInf U ≤ (q₀ : ℝ) := csInf_le hU_bdd hq₀_mem_U
  have hp₀_lt_r'ℝ : (p₀ : ℝ) < (r' : ℝ) := hp₀_le_sup.trans_lt hSupr'
  have hr_lt_q₀ℝ : (r : ℝ) < (q₀ : ℝ) := hrInf.trans_le hq₀_ge_inf
  have hp₀_lt_r' : p₀ < r' := by exact_mod_cast hp₀_lt_r'ℝ
  have hr_lt_q₀ : r < q₀ := by exact_mod_cast hr_lt_q₀ℝ
  have hr'_lt_r : r' < r := by exact_mod_cast hr'r
  -- r' ∉ lowerCut (else r' ≤ sSup L < r')
  have hr'_notin : r' ∉ lowerCut f := fun h => by
    have : (r' : ℝ) ≤ sSup L := le_csSup hL_bdd ⟨r', h, rfl⟩
    linarith
  -- r ∉ upperCut (else r ≥ sInf U > r)
  have hr_notin : r ∉ upperCut f := fun h => by
    have : sInf U ≤ (r : ℝ) := csInf_le hU_bdd ⟨r, h, rfl⟩
    linarith
  have hp₀_lt_r : p₀ < r := hp₀_lt_r'.trans hr'_lt_r
  have hr'_lt_q₀ : r' < q₀ := hr'_lt_r.trans hr_lt_q₀
  have hR2 : gen p₀ r ⊔ gen r' q₀ = gen p₀ q₀ :=
    gen_sup_gen hp₀_lt_r'.le hr'_lt_r hr_lt_q₀.le
  have hf_p₀r : ¬ f (gen p₀ r) := fun h => hr_notin ⟨p₀, hp₀_lt_r, h⟩
  have hf_r'q₀ : ¬ f (gen r' q₀) := fun h => hr'_notin ⟨q₀, hr'_lt_q₀, h⟩
  have hfor : f (gen p₀ r ⊔ gen r' q₀) := by rw [hR2]; exact hftrue
  rw [SigmaFrameHom.map_sup] at hfor
  rcases hfor with h | h
  · exact hf_p₀r h
  · exact hf_r'q₀ h

private theorem exists_upperCut_lt {q : ℚ}
    (h : realOfPoint f < (q : ℝ)) : ∃ t ∈ upperCut f, (t : ℝ) < q := by
  rw [realOfPoint, sSup_lowerCut_eq_sInf_upperCut] at h
  have hU_NE : (((↑) : ℚ → ℝ) '' upperCut f).Nonempty := (upperCut_nonempty f).image _
  have hU_bdd : BddBelow (((↑) : ℚ → ℝ) '' upperCut f) := by
    obtain ⟨p₀, hp₀⟩ := upperCut_bddBelow f
    exact ⟨p₀, by rintro _ ⟨t, ht, rfl⟩; exact_mod_cast hp₀ ht⟩
  rw [csInf_lt_iff hU_bdd hU_NE] at h
  obtain ⟨_, ⟨t, ht, rfl⟩, hyq⟩ := h
  exact ⟨t, ht, hyq⟩

/-- **Reverse round-trip**: applying `pointOfReal` to the real extracted from a
point recovers the point. Together with `realOfPoint_pointOfReal`, this
establishes `Point Reals ≃ ℝ` classically. -/
theorem pointOfReal_realOfPoint : pointOfReal (realOfPoint f) = f := by
  symm
  change _ = Reals.lift (memOfReal (realOfPoint f)) (memOfReal_respects _)
  apply Reals.lift_unique
  intro p q
  set x := realOfPoint f with hx
  apply propext
  constructor
  · -- Forward: f(gen p q) → p < x ∧ x < q via R3.
    intro hfpq
    have heq : gen p q = SigmaCompleteLattice.σiSup (fun b : RealGen =>
        if p < b.1 ∧ b.1 < b.2 ∧ b.2 < q then PresentedRel.unit (R := relation) b
        else (⊥ : Reals)) := gen_eq_σiSup_interp p q
    rw [heq, SigmaFrameHom.map_σiSup, Point.σiSup_prop_iff] at hfpq
    obtain ⟨b, hb⟩ := hfpq
    by_cases hcond : p < b.1 ∧ b.1 < b.2 ∧ b.2 < q
    · rw [if_pos hcond] at hb
      have hfv : f (gen b.1 b.2) := hb
      obtain ⟨hpv, hvw, hwq⟩ := hcond
      have hb1_in : b.1 ∈ lowerCut f := ⟨b.2, hvw, hfv⟩
      have hb2_in : b.2 ∈ upperCut f := ⟨b.1, hvw, hfv⟩
      have hL_bdd : BddAbove (((↑) : ℚ → ℝ) '' lowerCut f) := by
        obtain ⟨q₀, hq₀⟩ := lowerCut_bddAbove f
        exact ⟨q₀, by rintro _ ⟨u, hu, rfl⟩; exact_mod_cast hq₀ hu⟩
      have hU_bdd : BddBelow (((↑) : ℚ → ℝ) '' upperCut f) := by
        obtain ⟨p₀, hp₀⟩ := upperCut_bddBelow f
        exact ⟨p₀, by rintro _ ⟨t, ht, rfl⟩; exact_mod_cast hp₀ ht⟩
      have hb1_le : (b.1 : ℝ) ≤ x :=
        le_csSup hL_bdd ⟨b.1, hb1_in, rfl⟩
      have hx_le : x ≤ (b.2 : ℝ) := by
        rw [hx, realOfPoint, sSup_lowerCut_eq_sInf_upperCut]
        exact csInf_le hU_bdd ⟨b.2, hb2_in, rfl⟩
      refine ⟨?_, ?_⟩
      · exact (by exact_mod_cast hpv : (p : ℝ) < (b.1 : ℝ)).trans_le hb1_le
      · exact hx_le.trans_lt (by exact_mod_cast hwq : (b.2 : ℝ) < (q : ℝ))
    · rw [if_neg hcond, SigmaFrameHom.map_bot] at hb
      exact hb.elim
  · -- Backward: p < x ∧ x < q → f(gen p q) via R1.
    rintro ⟨hpx, hxq⟩
    have hL_NE : (((↑) : ℚ → ℝ) '' lowerCut f).Nonempty := (lowerCut_nonempty f).image _
    have hL_bdd : BddAbove (((↑) : ℚ → ℝ) '' lowerCut f) := by
      obtain ⟨q₀, hq₀⟩ := lowerCut_bddAbove f
      exact ⟨q₀, by rintro _ ⟨u, hu, rfl⟩; exact_mod_cast hq₀ hu⟩
    have hpx' : (p : ℝ) < sSup (((↑) : ℚ → ℝ) '' lowerCut f) := hpx
    rw [lt_csSup_iff hL_bdd hL_NE] at hpx'
    obtain ⟨_, ⟨u, hu, rfl⟩, hpy⟩ := hpx'
    have hpu : p < u := by exact_mod_cast hpy
    obtain ⟨u', huu', hfuu'⟩ := hu
    obtain ⟨t, ht, htq⟩ := exists_upperCut_lt f hxq
    obtain ⟨t', ht't, hft't⟩ := ht
    have htq' : t < q := by exact_mod_cast htq
    have hmeet : f (gen u u' ⊓ gen t' t) := by
      rw [SigmaFrameHom.map_inf]; exact ⟨hfuu', hft't⟩
    rw [gen_inf_gen] at hmeet
    have hle : gen (max u t') (min u' t) ≤ gen p q := by
      apply gen_le_gen
      · exact hpu.le.trans (le_max_left u t')
      · exact (min_le_right u' t).trans htq'.le
    exact SigmaFrameHomClass.monotone f hle hmeet

/-- Classical equivalence `Point Reals ≃ ℝ`. -/
noncomputable def pointEquivReal : Point Reals ≃ ℝ where
  toFun := realOfPoint
  invFun := pointOfReal
  left_inv := pointOfReal_realOfPoint
  right_inv := realOfPoint_pointOfReal

end Reverse

end Reals
