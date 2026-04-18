/-
Copyright (c) 2026 LocaleLean contributors. All rights reserved.
Released under Apache 2.0 license.
-/
import LocaleLean.Reals.Tensor

/-!
# Pointfree binary minimum on 𝔏(ℝ)

**Session 1 of the binary-min/max arc.** Defines the action of the classical
continuous minimum `min : ℝ × ℝ → ℝ` on rational-interval generators of the
pointfree frame of reals, as a function `minFun : RealGen → Reals ⊗σ Reals`,
and verifies R1, R3, R4 (and the easy direction of R2) of the
Banaschewski–Mulvey relations under the `FreeσFrame.lift` extension.

The full R2 (overlap-union, hard direction) and the assembly of the σ-frame hom
`minHom : Reals →σ Reals ⊗σ Reals` are deferred to the next session.

## Definition

For `(p, q) : ℚ × ℚ` the closed rectangle `[r, t] × [s, u]` is contained in
`min⁻¹(Ioo p q)` iff:

* `p < min(r, s)` (lower-left corner exceeds `p`), and
* `min(t, u) < q` (the smaller of the upper coordinates is below `q`).

Hence
```
minFun (p, q) := ⋁σ over (r, t, s, u) : MinCond (p, q) ((r, t), (s, u)) of
                  (gen r t) ⊗' (gen s u)
```
where `MinCond (p, q) ((r, t), (s, u))` packages
`p < r ∧ p < s ∧ (t < q ∨ u < q)`.

Classically: `min⁻¹(Ioo p q) = (Ioo p q × Ioi p) ∪ (Ioi p × Ioo p q)`, and
the σiSup decomposition above covers it via rectangles.

## Main definitions

* `Reals.MinCond` — the rectangle-in-preimage condition for `min`.
* `Reals.minFun` — the action on a generator, as an element of `Reals ⊗σ Reals`.

## Main results

* `Reals.minFun_R1` — `minFun` respects R1 (meet of tubes).
* `Reals.minFun_R3` — `minFun` respects R3 (interpolation).
* `Reals.minFun_R4` — `minFun` respects R4 (top).
* `Reals.minFun_sup_le_minFun` — easy direction of R2.
-/

universe u v

open TopologicalSpace SigmaFrame
open scoped SigmaFrame

namespace Reals

/-! ### Action on generators -/

/-- The "rectangle condition" for `min⁻¹((p, q))`: the closed rectangle
`[r, t] × [s, u]` lies inside `min⁻¹(Ioo p q)` iff its lower-left corner is
strictly above `p` (`p < r ∧ p < s`) and its smaller upper coordinate is
strictly below `q` (`t < q ∨ u < q`). Declared `abbrev` so the underlying
conjunction-of-disjunction-of-decidables resolves automatically. -/
abbrev MinCond (pq : RealGen) (rs : RealGen × RealGen) : Prop :=
  pq.1 < rs.1.1 ∧ pq.1 < rs.2.1 ∧ (rs.1.2 < pq.2 ∨ rs.2.2 < pq.2)

/-- The action of minimum on a rational-interval generator:
`(p, q) ↦ ⋁σ (gen r t ⊗' gen s u)` over rectangles satisfying `MinCond`. -/
noncomputable def minFun (pq : RealGen) : Reals ⊗σ Reals :=
  SigmaCompleteLattice.σiSup (fun (rs : RealGen × RealGen) =>
    open Classical in
    if MinCond pq rs
    then SigmaFrame.Tensor.tmul (gen rs.1.1 rs.1.2) (gen rs.2.1 rs.2.2)
    else ⊥)

/-- Helper: `FreeσFrame.lift minFun` on a unit generator. -/
@[simp] theorem lift_minFun_unit (pq : RealGen) :
    FreeσFrame.lift minFun (FreeσFrame.unit pq) = minFun pq :=
  FreeσFrame.lift_unit _ _

/-! ### R1 (meet)

`minFun (p, q) ⊓ minFun (r, s) = minFun (max p r, min q s)`.

Proof: σ-distributivity gives a joint σiSup over pairs of rectangles; each
product collapses via `tmul_inf_tmul` + `gen_inf_gen` to a single rectangle
satisfying `MinCond (max p r, min q s)`. The disjunctive upper-bound clause
holds because `min` of all four upper coordinates is `< min q s`. -/

private theorem minFun_R1 (p q r s : ℚ) :
    FreeσFrame.lift minFun (formalInterval p q ⊓ formalInterval r s) =
      FreeσFrame.lift minFun (formalInterval (max p r) (min q s)) := by
  rw [show formalInterval p q = FreeσFrame.unit (p, q) from rfl,
      show formalInterval r s = FreeσFrame.unit (r, s) from rfl,
      show formalInterval (max p r) (min q s) =
        FreeσFrame.unit (max p r, min q s) from rfl,
      SigmaFrameHom.map_inf, lift_minFun_unit, lift_minFun_unit,
      lift_minFun_unit]
  apply le_antisymm
  · -- LHS ≤ RHS
    unfold minFun
    rw [SigmaCompleteLattice.σiSup_inf_eq]
    apply SigmaCompleteLattice.σiSup_le
    intro i
    rw [SigmaCompleteLattice.inf_σiSup_eq]
    apply SigmaCompleteLattice.σiSup_le
    intro j
    by_cases hi : MinCond (p, q) i
    swap
    · simp [hi]
    by_cases hj : MinCond (r, s) j
    swap
    · simp [hj]
    rw [if_pos hi, if_pos hj]
    rw [SigmaFrame.Tensor.tmul_inf_tmul, gen_inf_gen, gen_inf_gen]
    set A := max i.1.1 j.1.1
    set B := min i.1.2 j.1.2
    set C := max i.2.1 j.2.1
    set D := min i.2.2 j.2.2
    have hcond : MinCond (max p r, min q s) ((A, B), (C, D)) := by
      refine ⟨?_, ?_, ?_⟩
      · -- max p r < A
        exact max_lt (hi.1.trans_le (le_max_left _ _))
                    (hj.1.trans_le (le_max_right _ _))
      · -- max p r < C
        exact max_lt (hi.2.1.trans_le (le_max_left _ _))
                    (hj.2.1.trans_le (le_max_right _ _))
      · -- B < min q s ∨ D < min q s
        -- `min B D < min q s` via a 4-way min over {i.1.2, j.1.2, i.2.2, j.2.2},
        -- which is < q (from the i-disjunction) and < s (from the j-disjunction).
        rw [← min_lt_iff]
        have hBD : min B D = min (min i.1.2 i.2.2) (min j.1.2 j.2.2) := by
          simp only [B, D]
          rw [min_min_min_comm]
        rw [hBD]
        refine lt_min ?_ ?_
        · -- min(min i.1.2 i.2.2, min j.1.2 j.2.2) < q
          have h1 : min i.1.2 i.2.2 < q := by
            rcases hi.2.2 with h | h
            · exact (min_le_left _ _).trans_lt h
            · exact (min_le_right _ _).trans_lt h
          exact (min_le_left _ _).trans_lt h1
        · -- < s
          have h2 : min j.1.2 j.2.2 < s := by
            rcases hj.2.2 with h | h
            · exact (min_le_left _ _).trans_lt h
            · exact (min_le_right _ _).trans_lt h
          exact (min_le_right _ _).trans_lt h2
    exact SigmaCompleteLattice.le_σiSup_of_cond
      (fun rs : RealGen × RealGen =>
        SigmaFrame.Tensor.tmul (gen rs.1.1 rs.1.2) (gen rs.2.1 rs.2.2))
      ((A, B), (C, D)) hcond
  · -- RHS ≤ LHS
    unfold minFun
    apply SigmaCompleteLattice.σiSup_cond_le
    intro i hi
    obtain ⟨h1, h2, h3⟩ := hi
    have h1p : p < i.1.1 := (le_max_left p r).trans_lt h1
    have h1r : r < i.1.1 := (le_max_right p r).trans_lt h1
    have h2p : p < i.2.1 := (le_max_left p r).trans_lt h2
    have h2r : r < i.2.1 := (le_max_right p r).trans_lt h2
    -- Build a (p, q) disjunct and an (r, s) disjunct independently.
    have hpq_disj : i.1.2 < q ∨ i.2.2 < q := by
      rcases h3 with h | h
      · exact Or.inl (h.trans_le (min_le_left _ _))
      · exact Or.inr (h.trans_le (min_le_left _ _))
    have hrs_disj : i.1.2 < s ∨ i.2.2 < s := by
      rcases h3 with h | h
      · exact Or.inl (h.trans_le (min_le_right _ _))
      · exact Or.inr (h.trans_le (min_le_right _ _))
    exact le_inf
      (SigmaCompleteLattice.le_σiSup_of_cond
        (fun rs : RealGen × RealGen =>
          SigmaFrame.Tensor.tmul (gen rs.1.1 rs.1.2) (gen rs.2.1 rs.2.2))
        i ⟨h1p, h2p, hpq_disj⟩)
      (SigmaCompleteLattice.le_σiSup_of_cond
        (fun rs : RealGen × RealGen =>
          SigmaFrame.Tensor.tmul (gen rs.1.1 rs.1.2) (gen rs.2.1 rs.2.2))
        i ⟨h1r, h2r, hrs_disj⟩)

/-! ### R3 (interpolation)

`minFun (p, q) = ⋁σ over (p', q') interpolant of (p, q) of minFun (p', q')`.

Each rectangle satisfying `MinCond (p, q)` has `p < r ∧ p < s ∧ (t < q ∨ u < q)`.
Pick `p' ∈ (p, min r s)` and (in whichever branch of the disjunction holds)
`q' ∈ (max-of-min-side, q)`. Both coordinates remain inside `min⁻¹(Ioo p' q')`. -/

private theorem minFun_R3 (p q : ℚ) :
    FreeσFrame.lift minFun (formalInterval p q) =
      FreeσFrame.lift minFun
        (SigmaCompleteLattice.σiSup (fun (b : RealGen) =>
          if p < b.1 ∧ b.1 < b.2 ∧ b.2 < q then FreeσFrame.unit b else ⊥)) := by
  rw [show formalInterval p q = FreeσFrame.unit (p, q) from rfl,
      lift_minFun_unit, SigmaFrameHom.map_σiSup_if]
  simp_rw [lift_minFun_unit]
  apply le_antisymm
  · unfold minFun
    apply SigmaCompleteLattice.σiSup_cond_le
    intro rs hcond
    obtain ⟨h1, h2, h3⟩ := hcond
    by_cases hdeg1 : rs.1.2 ≤ rs.1.1
    · rw [gen_eq_bot_of_ge hdeg1, SigmaFrame.Tensor.tmul_def,
          SigmaFrameHom.map_bot, bot_inf_eq]; exact bot_le
    by_cases hdeg2 : rs.2.2 ≤ rs.2.1
    · rw [gen_eq_bot_of_ge hdeg2, SigmaFrame.Tensor.tmul_def (a := gen rs.1.1 rs.1.2),
          SigmaFrameHom.map_bot, inf_bot_eq]; exact bot_le
    push_neg at hdeg1 hdeg2
    -- p < min rs.1.1 rs.2.1 and (rs.1.2 < q ∨ rs.2.2 < q).
    have hpmin : p < min rs.1.1 rs.2.1 := lt_min h1 h2
    -- Pick p' ∈ (p, min rs.1.1 rs.2.1).
    obtain ⟨p', hpp', hp'rs⟩ :=
      exists_rat_btwn (by exact_mod_cast hpmin : (p : ℝ) < min rs.1.1 rs.2.1)
    have hp_lt_p' : p < p' := by exact_mod_cast hpp'
    have hp'_lt_min : p' < min rs.1.1 rs.2.1 := by exact_mod_cast hp'rs
    have hp'1 : p' < rs.1.1 := hp'_lt_min.trans_le (min_le_left _ _)
    have hp'2 : p' < rs.2.1 := hp'_lt_min.trans_le (min_le_right _ _)
    -- Pick q' ∈ (the relevant upper-bound, q) per disjunct.
    rcases h3 with h12 | h22
    · -- rs.1.2 < q: pick q' ∈ (rs.1.2, q).
      obtain ⟨q', h12q', hq'q⟩ :=
        exists_rat_btwn (by exact_mod_cast h12 : ((rs.1.2 : ℚ) : ℝ) < q)
      have h12_lt_q' : rs.1.2 < q' := by exact_mod_cast h12q'
      have hq'_lt_q : q' < q := by exact_mod_cast hq'q
      -- Need to show p' < q' for it to be a valid interpolant.
      have hp'_lt_q' : p' < q' :=
        hp'1.trans hdeg1 |>.trans h12_lt_q'
      have hcond' : MinCond (p', q') rs := ⟨hp'1, hp'2, Or.inl h12_lt_q'⟩
      have htmul_le :
          SigmaFrame.Tensor.tmul (gen rs.1.1 rs.1.2) (gen rs.2.1 rs.2.2) ≤
            minFun (p', q') :=
        SigmaCompleteLattice.le_σiSup_of_cond
          (fun r' : RealGen × RealGen =>
            SigmaFrame.Tensor.tmul (gen r'.1.1 r'.1.2) (gen r'.2.1 r'.2.2))
          rs hcond'
      have hfun_le : minFun (p', q') ≤ SigmaCompleteLattice.σiSup
          (fun b : RealGen =>
            if p < b.1 ∧ b.1 < b.2 ∧ b.2 < q
              then minFun b else (⊥ : Reals ⊗σ Reals)) :=
        SigmaCompleteLattice.le_σiSup_of_cond (fun b : RealGen => minFun b)
          (p', q') ⟨hp_lt_p', hp'_lt_q', hq'_lt_q⟩
      exact htmul_le.trans hfun_le
    · -- rs.2.2 < q: pick q' ∈ (rs.2.2, q).
      obtain ⟨q', h22q', hq'q⟩ :=
        exists_rat_btwn (by exact_mod_cast h22 : ((rs.2.2 : ℚ) : ℝ) < q)
      have h22_lt_q' : rs.2.2 < q' := by exact_mod_cast h22q'
      have hq'_lt_q : q' < q := by exact_mod_cast hq'q
      have hp'_lt_q' : p' < q' :=
        hp'2.trans hdeg2 |>.trans h22_lt_q'
      have hcond' : MinCond (p', q') rs := ⟨hp'1, hp'2, Or.inr h22_lt_q'⟩
      have htmul_le :
          SigmaFrame.Tensor.tmul (gen rs.1.1 rs.1.2) (gen rs.2.1 rs.2.2) ≤
            minFun (p', q') :=
        SigmaCompleteLattice.le_σiSup_of_cond
          (fun r' : RealGen × RealGen =>
            SigmaFrame.Tensor.tmul (gen r'.1.1 r'.1.2) (gen r'.2.1 r'.2.2))
          rs hcond'
      have hfun_le : minFun (p', q') ≤ SigmaCompleteLattice.σiSup
          (fun b : RealGen =>
            if p < b.1 ∧ b.1 < b.2 ∧ b.2 < q
              then minFun b else (⊥ : Reals ⊗σ Reals)) :=
        SigmaCompleteLattice.le_σiSup_of_cond (fun b : RealGen => minFun b)
          (p', q') ⟨hp_lt_p', hp'_lt_q', hq'_lt_q⟩
      exact htmul_le.trans hfun_le
  · apply SigmaCompleteLattice.σiSup_cond_le
    intro b hb
    obtain ⟨hpb1, _, hb2q⟩ := hb
    -- minFun (b.1, b.2) ≤ minFun (p, q) since MinCond (b.1, b.2) ⟹ MinCond (p, q).
    unfold minFun
    apply SigmaCompleteLattice.σiSup_cond_le
    intro rs hcond
    obtain ⟨h1, h2, h3⟩ := hcond
    have h1p : p < rs.1.1 := hpb1.trans h1
    have h2p : p < rs.2.1 := hpb1.trans h2
    have h3p : rs.1.2 < q ∨ rs.2.2 < q := by
      rcases h3 with h | h
      · exact Or.inl (h.trans hb2q)
      · exact Or.inr (h.trans hb2q)
    exact SigmaCompleteLattice.le_σiSup_of_cond
      (fun r' : RealGen × RealGen =>
        SigmaFrame.Tensor.tmul (gen r'.1.1 r'.1.2) (gen r'.2.1 r'.2.2))
      rs ⟨h1p, h2p, h3p⟩

/-! ### R4 (top)

`⊤ = ⋁σ over (p, q) of minFun (p, q)`.

Decompose `⊤ = tmul ⊤ ⊤` and expand each `⊤` via R4-in-`Reals`. Each
`tmul (gen ab.1 ab.2) (gen cd.1 cd.2)` term sits inside `minFun (P, Q)` for
`P = min(ab.1, cd.1) - 1` and `Q = max(ab.2, cd.2) + 1`. -/

private theorem minFun_R4 :
    FreeσFrame.lift minFun (⊤ : FreeσFrame RealGen) =
      FreeσFrame.lift minFun
        (SigmaCompleteLattice.σiSup (fun (pq : RealGen) => FreeσFrame.unit pq)) := by
  rw [map_top, SigmaFrameHom.map_σiSup]
  simp_rw [lift_minFun_unit]
  apply le_antisymm
  · have key : (⊤ : Reals ⊗σ Reals) = SigmaCompleteLattice.σiSup (fun ab : RealGen =>
        SigmaCompleteLattice.σiSup (fun cd : RealGen =>
          SigmaFrame.Tensor.tmul (gen ab.1 ab.2) (gen cd.1 cd.2))) := by
      have h_top_Reals : (⊤ : Reals) = SigmaCompleteLattice.σiSup
          (fun pq : RealGen => gen pq.1 pq.2) := by
        rw [top_eq_σiSup_gen]; rfl
      calc (⊤ : Reals ⊗σ Reals)
          = SigmaFrame.Tensor.tmul (⊤ : Reals) ⊤ := SigmaFrame.Tensor.tmul_top.symm
        _ = SigmaFrame.Tensor.tmul
              (SigmaCompleteLattice.σiSup (fun ab : RealGen => gen ab.1 ab.2))
              (SigmaCompleteLattice.σiSup (fun cd : RealGen => gen cd.1 cd.2)) := by
              rw [← h_top_Reals]
        _ = SigmaCompleteLattice.σiSup (fun ab : RealGen =>
              SigmaFrame.Tensor.tmul (gen ab.1 ab.2)
                (SigmaCompleteLattice.σiSup (fun cd : RealGen => gen cd.1 cd.2))) :=
            SigmaFrame.Tensor.tmul_σiSup_left _ _
        _ = SigmaCompleteLattice.σiSup (fun ab : RealGen =>
              SigmaCompleteLattice.σiSup (fun cd : RealGen =>
                SigmaFrame.Tensor.tmul (gen ab.1 ab.2) (gen cd.1 cd.2))) := by
              congr 1; funext ab
              exact SigmaFrame.Tensor.tmul_σiSup_right _ _
    rw [key]
    apply SigmaCompleteLattice.σiSup_le
    intro ab
    apply SigmaCompleteLattice.σiSup_le
    intro cd
    -- Pick (P, Q) generously containing min over the rectangle.
    set P : ℚ := min ab.1 cd.1 - 1
    set Q : ℚ := max ab.2 cd.2 + 1
    have hcond : MinCond (P, Q) (ab, cd) := by
      refine ⟨?_, ?_, ?_⟩
      · -- P < ab.1
        change min ab.1 cd.1 - 1 < ab.1
        have := min_le_left ab.1 cd.1
        linarith
      · -- P < cd.1
        change min ab.1 cd.1 - 1 < cd.1
        have := min_le_right ab.1 cd.1
        linarith
      · -- ab.2 < Q (left disjunct).
        left
        change ab.2 < max ab.2 cd.2 + 1
        have := le_max_left ab.2 cd.2
        linarith
    have htmul_le : SigmaFrame.Tensor.tmul (gen ab.1 ab.2) (gen cd.1 cd.2) ≤
        minFun (P, Q) :=
      SigmaCompleteLattice.le_σiSup_of_cond
        (fun rs : RealGen × RealGen =>
          SigmaFrame.Tensor.tmul (gen rs.1.1 rs.1.2) (gen rs.2.1 rs.2.2))
        (ab, cd) hcond
    have hfun_le : minFun (P, Q) ≤
        SigmaCompleteLattice.σiSup (fun pq : RealGen => minFun pq) :=
      SigmaCompleteLattice.le_σiSup _ (P, Q)
    exact htmul_le.trans hfun_le
  · exact le_top

/-! ### R2 (overlap union) — easy direction

The full R2 says `minFun (p, q) ⊔ minFun (r, s) = minFun (p, s)` when
`p ≤ r < q ≤ s`. The easy `LHS ≤ RHS` is landed here; the hard direction
requires a rectangle subdivision argument and is deferred to the next session. -/

/-- Easy direction of R2 for `minFun`. -/
theorem minFun_sup_le_minFun (p q r s : ℚ) (h₁ : p ≤ r) (h₃ : q ≤ s) :
    minFun (p, q) ⊔ minFun (r, s) ≤ minFun (p, s) := by
  apply sup_le
  · unfold minFun
    apply SigmaCompleteLattice.σiSup_cond_le
    intro i hi
    obtain ⟨h1, h2, h3⟩ := hi
    have h3' : i.1.2 < s ∨ i.2.2 < s := by
      rcases h3 with h | h
      · exact Or.inl (h.trans_le h₃)
      · exact Or.inr (h.trans_le h₃)
    exact SigmaCompleteLattice.le_σiSup_of_cond
      (fun rs : RealGen × RealGen =>
        SigmaFrame.Tensor.tmul (gen rs.1.1 rs.1.2) (gen rs.2.1 rs.2.2))
      i ⟨h1, h2, h3'⟩
  · unfold minFun
    apply SigmaCompleteLattice.σiSup_cond_le
    intro i hi
    obtain ⟨h1, h2, h3⟩ := hi
    exact SigmaCompleteLattice.le_σiSup_of_cond
      (fun rs : RealGen × RealGen =>
        SigmaFrame.Tensor.tmul (gen rs.1.1 rs.1.2) (gen rs.2.1 rs.2.2))
      i ⟨h₁.trans_lt h1, h₁.trans_lt h2, h3⟩

/-! ### R2 (overlap union) — hard direction

`minFun (p, s) ≤ minFun (p, q) ⊔ minFun (r, s)` when `p ≤ r < q ≤ s`.

**Key bound**: the variation of `min` over a closed sub-rectangle
`[a, b] × [c, d]` is `min(b, d) - min(a, c) ≤ max(b - a, d - c)`. Hence if each
sub-rectangle width is strictly less than `q - r`, the variation is `< q - r`,
which forces every sub-rectangle to satisfy either `MinCond (p, q)` (max-min
`< q`) or `MinCond (r, s)` (min-min `> r`). Subdivide both axes finely enough,
then dispatch each sub-rectangle by case analysis. -/

/-- The variation bound for `min` over a rectangle: `min(b, d) - min(a, c) ≤
max(b - a, d - c)`. Used to control how much `min` can vary across a sub-rectangle
in the R2 hard direction. -/
private lemma min_variation_bound (a b c d : ℚ) :
    min b d - min a c ≤ max (b - a) (d - c) := by
  rcases le_total b d with hbd | hbd
  · rw [min_eq_left hbd]
    rcases le_total a c with hac | hac
    · rw [min_eq_left hac]
      exact (le_max_left _ _).trans' (le_refl _)
    · rw [min_eq_right hac]
      have hbc : b - c ≤ d - c := sub_le_sub_right hbd _
      exact hbc.trans (le_max_right _ _)
  · rw [min_eq_right hbd]
    rcases le_total a c with hac | hac
    · rw [min_eq_left hac]
      have hda : d - a ≤ b - a := sub_le_sub_right hbd _
      exact hda.trans (le_max_left _ _)
    · rw [min_eq_right hac]
      exact (le_max_right _ _).trans' (le_refl _)

/-- **Helper**: a non-degenerate rectangle `(r', t') × (s', u')` inside
`min⁻¹(Ioo p s)` (witnessed by `p < r'`, `p < s'`, and either `t' < s` or
`u' < s`) decomposes (under `p ≤ r < q ≤ s`) into a `Finset.sup` of sub-rectangles
each satisfying `MinCond (p, q)` or `MinCond (r, s)`. -/
private lemma minFun_case_helper (p q r s r' t' s' u' : ℚ)
    (h₂ : r < q) (hp_r' : p < r') (hp_s' : p < s')
    (hdisj : t' < s ∨ u' < s) (hrt : r' < t') (hsu : s' < u') :
    SigmaFrame.Tensor.tmul (gen r' t') (gen s' u') ≤
      minFun (p, q) ⊔ minFun (r, s) := by
  -- Pick N, M big enough that each sub-interval width is < (q - r).
  obtain ⟨N, hN⟩ : ∃ N : ℕ, (2 * (t' - r') / (q - r) : ℚ) < N :=
    exists_nat_gt _
  obtain ⟨M, hM⟩ : ∃ M : ℕ, (2 * (u' - s') / (q - r) : ℚ) < M :=
    exists_nat_gt _
  set x : ℕ → ℚ := fun k => r' + (k : ℚ) * (t' - r') / (N + 2) with hx_def
  set y : ℕ → ℚ := fun l => s' + (l : ℚ) * (u' - s') / (M + 2) with hy_def
  have hqr : (0 : ℚ) < q - r := sub_pos.mpr h₂
  have hrt_pos : (0 : ℚ) < t' - r' := sub_pos.mpr hrt
  have hsu_pos : (0 : ℚ) < u' - s' := sub_pos.mpr hsu
  have hNp : (0 : ℚ) < (N : ℚ) + 2 := by positivity
  have hMp : (0 : ℚ) < (M : ℚ) + 2 := by positivity
  have hx_mono : StrictMono x := by
    intro i j hij
    simp only [hx_def]
    have hij' : ((i : ℕ) : ℚ) < (j : ℕ) := by exact_mod_cast hij
    have hmul : ((i : ℕ) : ℚ) * (t' - r') < ((j : ℕ) : ℚ) * (t' - r') :=
      mul_lt_mul_of_pos_right hij' hrt_pos
    have hdiv : ((i : ℕ) : ℚ) * (t' - r') / ((N : ℚ) + 2) <
        ((j : ℕ) : ℚ) * (t' - r') / ((N : ℚ) + 2) :=
      div_lt_div_of_pos_right hmul hNp
    linarith
  have hy_mono : StrictMono y := by
    intro i j hij
    simp only [hy_def]
    have hij' : ((i : ℕ) : ℚ) < (j : ℕ) := by exact_mod_cast hij
    have hmul : ((i : ℕ) : ℚ) * (u' - s') < ((j : ℕ) : ℚ) * (u' - s') :=
      mul_lt_mul_of_pos_right hij' hsu_pos
    have hdiv : ((i : ℕ) : ℚ) * (u' - s') / ((M : ℚ) + 2) <
        ((j : ℕ) : ℚ) * (u' - s') / ((M : ℚ) + 2) :=
      div_lt_div_of_pos_right hmul hMp
    linarith
  have hx0 : x 0 = r' := by simp [hx_def]
  have hxN : x (N + 2) = t' := by
    simp only [hx_def]
    have hne : ((N : ℚ) + 2) ≠ 0 := hNp.ne'
    push_cast; field_simp; ring
  have hy0 : y 0 = s' := by simp [hy_def]
  have hyM : y (M + 2) = u' := by
    simp only [hy_def]
    have hne : ((M : ℚ) + 2) ≠ 0 := hMp.ne'
    push_cast; field_simp; ring
  have hgen1 : gen r' t' =
      (Finset.range (N + 1)).sup (fun k : ℕ => gen (x k) (x (k + 2))) := by
    rw [← hx0, ← hxN]; exact (gen_chain_sup x hx_mono N).symm
  have hgen2 : gen s' u' =
      (Finset.range (M + 1)).sup (fun l : ℕ => gen (y l) (y (l + 2))) := by
    rw [← hy0, ← hyM]; exact (gen_chain_sup y hy_mono M).symm
  rw [hgen1, hgen2, SigmaFrame.Tensor.tmul_finset_sup_left]
  apply Finset.sup_le
  intro k hk
  have hk_le : k ≤ N := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  rw [SigmaFrame.Tensor.tmul_finset_sup_right]
  apply Finset.sup_le
  intro l hl
  have hl_le : l ≤ M := Nat.lt_succ_iff.mp (Finset.mem_range.mp hl)
  -- Sub-interval widths.
  have hxwidth : x (k + 2) - x k = 2 * (t' - r') / ((N : ℚ) + 2) := by
    simp only [hx_def]; push_cast; ring
  have hywidth : y (l + 2) - y l = 2 * (u' - s') / ((M : ℚ) + 2) := by
    simp only [hy_def]; push_cast; ring
  -- Each sub-interval width < (q - r).
  have hxbound : x (k + 2) - x k < q - r := by
    rw [hxwidth]
    have hN' : 2 * (t' - r') / (q - r) < (N : ℚ) + 2 := by linarith
    rw [div_lt_iff₀ hqr] at hN'
    rw [div_lt_iff₀ hNp]
    linarith
  have hybound : y (l + 2) - y l < q - r := by
    rw [hywidth]
    have hM' : 2 * (u' - s') / (q - r) < (M : ℚ) + 2 := by linarith
    rw [div_lt_iff₀ hqr] at hM'
    rw [div_lt_iff₀ hMp]
    linarith
  -- Endpoint bounds.
  have hxk_ge : r' ≤ x k := hx0 ▸ hx_mono.monotone (Nat.zero_le _)
  have hyl_ge : s' ≤ y l := hy0 ▸ hy_mono.monotone (Nat.zero_le _)
  have hxk2_le : x (k + 2) ≤ t' := hxN ▸ hx_mono.monotone (by omega)
  have hyl2_le : y (l + 2) ≤ u' := hyM ▸ hy_mono.monotone (by omega)
  have hxk_lt_xk2 : x k < x (k + 2) := hx_mono (by omega)
  have hyl_lt_yl2 : y l < y (l + 2) := hy_mono (by omega)
  -- Automatic: lower bounds for both `MinCond` candidates.
  have hp_xk : p < x k := hp_r'.trans_le hxk_ge
  have hp_yl : p < y l := hp_s'.trans_le hyl_ge
  -- Variation bound: max(width_x, width_y) < q - r.
  have hvar : min (x (k + 2)) (y (l + 2)) - min (x k) (y l) < q - r := by
    have hbd := min_variation_bound (x k) (x (k + 2)) (y l) (y (l + 2))
    have hmax_lt : max (x (k + 2) - x k) (y (l + 2) - y l) < q - r :=
      max_lt hxbound hybound
    exact hbd.trans_lt hmax_lt
  -- Case split: either max-min < q, or min-min > r.
  have hcase : min (x (k + 2)) (y (l + 2)) < q ∨ r < min (x k) (y l) := by
    by_contra hne
    push_neg at hne
    obtain ⟨hge_q, hle_r⟩ := hne
    -- hge_q : q ≤ min (x (k+2)) (y (l+2))
    -- hle_r : min (x k) (y l) ≤ r
    -- Then variation ≥ q - r, contradicting hvar.
    have : q - r ≤ min (x (k + 2)) (y (l + 2)) - min (x k) (y l) := by linarith
    linarith
  rcases hcase with hA | hB
  · -- Case A: MinCond (p, q) holds for the sub-rect.
    apply le_sup_of_le_left
    unfold minFun
    have hcondA : MinCond (p, q) ((x k, x (k + 2)), (y l, y (l + 2))) := by
      refine ⟨hp_xk, hp_yl, ?_⟩
      rw [← min_lt_iff]; exact hA
    exact SigmaCompleteLattice.le_σiSup_of_cond
      (fun rs : RealGen × RealGen =>
        SigmaFrame.Tensor.tmul (gen rs.1.1 rs.1.2) (gen rs.2.1 rs.2.2))
      ((x k, x (k + 2)), (y l, y (l + 2))) hcondA
  · -- Case B: MinCond (r, s) holds for the sub-rect.
    apply le_sup_of_le_right
    unfold minFun
    have hr_xk : r < x k := hB.trans_le (min_le_left _ _)
    have hr_yl : r < y l := hB.trans_le (min_le_right _ _)
    have hs_disj : x (k + 2) < s ∨ y (l + 2) < s := by
      rcases hdisj with h | h
      · exact Or.inl (hxk2_le.trans_lt h)
      · exact Or.inr (hyl2_le.trans_lt h)
    have hcondB : MinCond (r, s) ((x k, x (k + 2)), (y l, y (l + 2))) :=
      ⟨hr_xk, hr_yl, hs_disj⟩
    exact SigmaCompleteLattice.le_σiSup_of_cond
      (fun rs : RealGen × RealGen =>
        SigmaFrame.Tensor.tmul (gen rs.1.1 rs.1.2) (gen rs.2.1 rs.2.2))
      ((x k, x (k + 2)), (y l, y (l + 2))) hcondB

/-! ### R2 for `minFun` -/

private theorem minFun_R2 (p q r s : ℚ) (h₁ : p ≤ r) (h₂ : r < q) (h₃ : q ≤ s) :
    FreeσFrame.lift minFun (formalInterval p q ⊔ formalInterval r s) =
      FreeσFrame.lift minFun (formalInterval p s) := by
  rw [show formalInterval p q = FreeσFrame.unit (p, q) from rfl,
      show formalInterval r s = FreeσFrame.unit (r, s) from rfl,
      show formalInterval p s = FreeσFrame.unit (p, s) from rfl,
      SigmaFrameHom.map_sup, lift_minFun_unit, lift_minFun_unit, lift_minFun_unit]
  apply le_antisymm
  · exact minFun_sup_le_minFun p q r s h₁ h₃
  · -- Hard direction.
    unfold minFun
    apply SigmaCompleteLattice.σiSup_cond_le
    intro rs hcond
    obtain ⟨hp1, hp2, hdisj⟩ := hcond
    by_cases hdeg1 : rs.1.2 ≤ rs.1.1
    · rw [gen_eq_bot_of_ge hdeg1, SigmaFrame.Tensor.tmul_def,
          SigmaFrameHom.map_bot, bot_inf_eq]; exact bot_le
    by_cases hdeg2 : rs.2.2 ≤ rs.2.1
    · rw [gen_eq_bot_of_ge hdeg2, SigmaFrame.Tensor.tmul_def (a := gen rs.1.1 rs.1.2),
          SigmaFrameHom.map_bot, inf_bot_eq]; exact bot_le
    push_neg at hdeg1 hdeg2
    exact minFun_case_helper p q r s rs.1.1 rs.1.2 rs.2.1 rs.2.2
      h₂ hp1 hp2 hdisj hdeg1 hdeg2

/-! ### Assembling `minFun_respects` and defining `Reals.minHom` -/

/-- `minFun` respects all four Banaschewski–Mulvey relations. -/
theorem minFun_respects {x y : FreeσFrame RealGen} (h : Reals.relation x y) :
    FreeσFrame.lift minFun x = FreeσFrame.lift minFun y := by
  cases h with
  | R1 p q r s => exact minFun_R1 p q r s
  | R2 p q r s h₁ h₂ h₃ => exact minFun_R2 p q r s h₁ h₂ h₃
  | R3 p q => exact minFun_R3 p q
  | R4 => exact minFun_R4

/-- Pointfree minimum on 𝔏(ℝ) as a σ-frame hom: `minHom` sends each
rational-interval generator `gen p q` to the σiSup of `gen r t ⊗' gen s u`
over rectangles satisfying `MinCond (p, q)`. Classically the preimage hom
of `min : ℝ × ℝ → ℝ`. -/
noncomputable def minHom : Reals →σ Reals ⊗σ Reals :=
  Reals.lift minFun minFun_respects

@[simp] theorem minHom_gen (p q : ℚ) :
    minHom (gen p q) = minFun (p, q) :=
  Reals.lift_gen minFun minFun_respects p q

end Reals
