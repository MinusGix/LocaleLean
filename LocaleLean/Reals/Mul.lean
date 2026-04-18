/-
Copyright (c) 2026 LocaleLean contributors. All rights reserved.
Released under Apache 2.0 license.
-/
import LocaleLean.Reals.Tensor

/-!
# Pointfree multiplication on 𝔏(ℝ)

**Q.1 of the binary-multiplication arc** (parallel to addition's session 3).
Defines `mulFun : RealGen → Reals ⊗σ Reals` as the σiSup of open rectangles
contained in the classical preimage `*⁻¹((p, q))`, and proves R1, R3, R4 of
the Banaschewski–Mulvey relations for the `FreeσFrame.lift` extension.

The target hom `mulHom : Reals →σ Reals ⊗σ Reals` is **not** constructed here
because R2 (overlap-union) requires a rectangle sub-division argument with
hyperbolic geometry; deferred to session Q.2.

## Design note: why real-valued `MulCond`?

Unlike addition, where the preimage tube condition is linear in `r + s, t + u`
and decomposes cleanly as strict rational inequalities, the multiplication
preimage is hyperbolic and "rectangle contained in preimage" depends on the
signs of the endpoints. Using the real-valued universal

    MulCond (p, q) rs := ∀ x y : ℝ, x ∈ Ioo rs.1.1 rs.1.2 → y ∈ Ioo rs.2.1 rs.2.2 →
                          p < x*y ∧ x*y < q

lets R1 reduce to a one-line intersection argument (sub-rectangle ⊆ both parent
rectangles, so multiplication image lies in both preimages, hence in the
intersection preimage). Decidability is via `Classical`, and the underlying
rational corner-product form is derivable as an `iff` when needed.

## Main definitions

* `Reals.MulCond` — the rectangle-in-preimage condition.
* `Reals.mulFun` — the action on generators.

## Main results

* `Reals.mulFun_R1` — `mulFun` respects R1 (meet of tubes).
* `Reals.mulFun_R3` — `mulFun` respects R3 (interpolation).
* `Reals.mulFun_R4` — `mulFun` respects R4 (top).
-/

universe u v

open TopologicalSpace SigmaFrame
open scoped SigmaFrame

namespace Reals

/-! ### The rectangle-in-preimage condition -/

/-- `MulCond (p, q) rs` asserts that the **closed** rational rectangle
`[rs.1.1, rs.1.2] × [rs.2.1, rs.2.2]` maps into the open interval `(p, q)`
under multiplication. Classically: the rectangle's closure lies strictly
inside `*⁻¹((p, q))`. Equivalent to `p < min corner-products ∧ max corner-
products < q` (bilinear extremum). -/
def MulCond (pq : RealGen) (rs : RealGen × RealGen) : Prop :=
  ∀ (x y : ℝ), ((rs.1.1 : ℚ) : ℝ) ≤ x → x ≤ ((rs.1.2 : ℚ) : ℝ) →
    ((rs.2.1 : ℚ) : ℝ) ≤ y → y ≤ ((rs.2.2 : ℚ) : ℝ) →
    ((pq.1 : ℚ) : ℝ) < x * y ∧ x * y < ((pq.2 : ℚ) : ℝ)

/-- `MulCond` is monotone in the tube: widening `(p, q)` preserves the condition. -/
lemma MulCond.mono {pq pq' : RealGen} {rs : RealGen × RealGen}
    (hpq : (pq'.1 : ℝ) ≤ pq.1 ∧ (pq.2 : ℝ) ≤ pq'.2)
    (h : MulCond pq rs) : MulCond pq' rs := by
  intro x y hx1 hx2 hy1 hy2
  obtain ⟨hp, hq⟩ := h x y hx1 hx2 hy1 hy2
  exact ⟨lt_of_le_of_lt hpq.1 hp, lt_of_lt_of_le hq hpq.2⟩

/-- `MulCond` restricts to a sub-rectangle: shrinking the rectangle preserves
the condition. -/
lemma MulCond.sub {pq : RealGen} {rs rs' : RealGen × RealGen}
    (hsub : ((rs.1.1 : ℚ) : ℝ) ≤ rs'.1.1 ∧ ((rs'.1.2 : ℚ) : ℝ) ≤ rs.1.2 ∧
            ((rs.2.1 : ℚ) : ℝ) ≤ rs'.2.1 ∧ ((rs'.2.2 : ℚ) : ℝ) ≤ rs.2.2)
    (h : MulCond pq rs) : MulCond pq rs' := by
  intro x y hx1 hx2 hy1 hy2
  exact h x y (hsub.1.trans hx1) (hx2.trans hsub.2.1)
    (hsub.2.2.1.trans hy1) (hy2.trans hsub.2.2.2)

/-- `MulCond` is symmetric under swapping the two factors: multiplication
commutes, so which rectangle factor is labelled `x` vs `y` is irrelevant. -/
lemma MulCond.swap {pq : RealGen} {rs : RealGen × RealGen}
    (h : MulCond pq rs) : MulCond pq (rs.2, rs.1) := by
  intro x y hx1 hx2 hy1 hy2
  have := h y x hy1 hy2 hx1 hx2
  rw [mul_comm] at this
  exact this

/-! ### The action on generators -/

/-- The action of multiplication on a rational-interval generator:
`(p, q) ↦ ⋁σ (gen r t ⊗' gen s u)` over rectangles lying inside `*⁻¹((p, q))`. -/
noncomputable def mulFun (pq : RealGen) : Reals ⊗σ Reals :=
  SigmaCompleteLattice.σiSup (fun (rs : RealGen × RealGen) =>
    open Classical in
    if MulCond pq rs
    then SigmaFrame.Tensor.tmul (gen rs.1.1 rs.1.2) (gen rs.2.1 rs.2.2)
    else ⊥)

/-- Helper: `FreeσFrame.lift mulFun` on a unit generator. -/
@[simp] theorem lift_mulFun_unit (pq : RealGen) :
    FreeσFrame.lift mulFun (FreeσFrame.unit pq) = mulFun pq :=
  FreeσFrame.lift_unit _ _

/-! ### Bilinear extremum: `x*y` is bounded by min/max of 4 corner products -/

/-- `x*y ≥ min of four corner products` for `x ∈ [a, b], y ∈ [c, d]`.
Multiplication is bilinear, so its extrema on a closed rectangle are at corners. -/
lemma min_corners_le_mul (a b c d x y : ℝ)
    (hxa : a ≤ x) (hxb : x ≤ b) (hyc : c ≤ y) (hyd : y ≤ d) :
    min (min (a*c) (a*d)) (min (b*c) (b*d)) ≤ x * y := by
  have step1 : min (a*y) (b*y) ≤ x * y := by
    rcases le_or_lt 0 y with hy | hy
    · exact (min_le_left _ _).trans (mul_le_mul_of_nonneg_right hxa hy)
    · exact (min_le_right _ _).trans (mul_le_mul_of_nonpos_right hxb hy.le)
  have step2 : min (a*c) (a*d) ≤ a * y := by
    rcases le_or_lt 0 a with ha | ha
    · exact (min_le_left _ _).trans (mul_le_mul_of_nonneg_left hyc ha)
    · exact (min_le_right _ _).trans (mul_le_mul_of_nonpos_left hyd ha.le)
  have step3 : min (b*c) (b*d) ≤ b * y := by
    rcases le_or_lt 0 b with hb | hb
    · exact (min_le_left _ _).trans (mul_le_mul_of_nonneg_left hyc hb)
    · exact (min_le_right _ _).trans (mul_le_mul_of_nonpos_left hyd hb.le)
  calc min (min (a*c) (a*d)) (min (b*c) (b*d))
      ≤ min (a*y) (b*y) := min_le_min step2 step3
    _ ≤ x*y := step1

/-- `x*y ≤ max of four corner products` for `x ∈ [a, b], y ∈ [c, d]`. -/
lemma mul_le_max_corners (a b c d x y : ℝ)
    (hxa : a ≤ x) (hxb : x ≤ b) (hyc : c ≤ y) (hyd : y ≤ d) :
    x * y ≤ max (max (a*c) (a*d)) (max (b*c) (b*d)) := by
  have step1 : x * y ≤ max (a*y) (b*y) := by
    rcases le_or_lt 0 y with hy | hy
    · exact (mul_le_mul_of_nonneg_right hxb hy).trans (le_max_right _ _)
    · exact (mul_le_mul_of_nonpos_right hxa hy.le).trans (le_max_left _ _)
  have step2 : a * y ≤ max (a*c) (a*d) := by
    rcases le_or_lt 0 a with ha | ha
    · exact (mul_le_mul_of_nonneg_left hyd ha).trans (le_max_right _ _)
    · exact (mul_le_mul_of_nonpos_left hyc ha.le).trans (le_max_left _ _)
  have step3 : b * y ≤ max (b*c) (b*d) := by
    rcases le_or_lt 0 b with hb | hb
    · exact (mul_le_mul_of_nonneg_left hyd hb).trans (le_max_right _ _)
    · exact (mul_le_mul_of_nonpos_left hyc hb.le).trans (le_max_left _ _)
  calc x * y ≤ max (a*y) (b*y) := step1
    _ ≤ max (max (a*c) (a*d)) (max (b*c) (b*d)) := max_le_max step2 step3

/-- **`MulCond` from the four corner products**. To verify `MulCond (p, q) rs`
where `rs = ((x₁, x₂), (s, u))`, it suffices to check that each of the four
(rational) corner products `x_i · y_j` for `i, j ∈ {1, 2}` is strictly inside
`(p, q)` (as reals). `min_corners_le_mul` / `mul_le_max_corners` lift this to
every real `(x, y)` in the closed rectangle. Absorbs the nested
`lt_min`/`max_lt` boilerplate ubiquitous in `Reals/Mul*` and `Reals/InvOps`. -/
lemma mulCond_of_four_corners {p q : ℚ} (x₁ x₂ s u : ℚ)
    (h₁ : (p : ℝ) < (x₁ : ℝ) * (s : ℝ) ∧ (x₁ : ℝ) * (s : ℝ) < (q : ℝ))
    (h₂ : (p : ℝ) < (x₁ : ℝ) * (u : ℝ) ∧ (x₁ : ℝ) * (u : ℝ) < (q : ℝ))
    (h₃ : (p : ℝ) < (x₂ : ℝ) * (s : ℝ) ∧ (x₂ : ℝ) * (s : ℝ) < (q : ℝ))
    (h₄ : (p : ℝ) < (x₂ : ℝ) * (u : ℝ) ∧ (x₂ : ℝ) * (u : ℝ) < (q : ℝ)) :
    MulCond (p, q) ((x₁, x₂), (s, u)) := by
  intro x' y' hx1 hx2 hy1 hy2
  have hmin := min_corners_le_mul (x₁ : ℝ) (x₂ : ℝ) (s : ℝ) (u : ℝ) x' y' hx1 hx2 hy1 hy2
  have hmax := mul_le_max_corners (x₁ : ℝ) (x₂ : ℝ) (s : ℝ) (u : ℝ) x' y' hx1 hx2 hy1 hy2
  refine ⟨?_, ?_⟩
  · exact (lt_min (lt_min h₁.1 h₂.1) (lt_min h₃.1 h₄.1)).trans_le hmin
  · exact hmax.trans_lt (max_lt (max_lt h₁.2 h₂.2) (max_lt h₃.2 h₄.2))

/-! ### R1 (meet)

`mulFun (p, q) ⊓ mulFun (r, s) = mulFun (max p r, min q s)`.

**Forward `≤`**: distribute meet over σiSup twice; at each (rs₁, rs₂) the
combined tmul reduces to a tmul on the intersected rectangle. The
intersected rectangle is contained in both parents (as rectangles), so by
`MulCond.sub` it inherits both tube conditions and hence the combined one.

**Backward `≥`**: `MulCond (max p r, min q s)` implies both `MulCond (p, q)`
and `MulCond (r, s)` (by `MulCond.mono`), so each term of the RHS σiSup
appears in both LHS σiSups. -/

private theorem mulFun_R1 (p q r s : ℚ) :
    FreeσFrame.lift mulFun (formalInterval p q ⊓ formalInterval r s) =
      FreeσFrame.lift mulFun (formalInterval (max p r) (min q s)) := by
  classical
  rw [show formalInterval p q = FreeσFrame.unit (p, q) from rfl,
      show formalInterval r s = FreeσFrame.unit (r, s) from rfl,
      show formalInterval (max p r) (min q s) =
        FreeσFrame.unit (max p r, min q s) from rfl,
      SigmaFrameHom.map_inf, lift_mulFun_unit, lift_mulFun_unit,
      lift_mulFun_unit]
  apply le_antisymm
  · -- LHS ≤ RHS: distribute meet over σiSup twice, then each product ≤ RHS.
    unfold mulFun
    rw [SigmaCompleteLattice.σiSup_inf_eq]
    apply SigmaCompleteLattice.σiSup_le
    intro i
    rw [SigmaCompleteLattice.inf_σiSup_eq]
    apply SigmaCompleteLattice.σiSup_le
    intro j
    by_cases hi : MulCond (p, q) i
    swap
    · simp [hi]
    by_cases hj : MulCond (r, s) j
    swap
    · simp [hj]
    rw [if_pos hi, if_pos hj]
    -- Combined rectangle.
    rw [SigmaFrame.Tensor.tmul_inf_tmul, gen_inf_gen, gen_inf_gen]
    set A := max i.1.1 j.1.1
    set B := min i.1.2 j.1.2
    set C := max i.2.1 j.2.1
    set D := min i.2.2 j.2.2
    have hcond : MulCond (max p r, min q s) ((A, B), (C, D)) := by
      intro x y hxA hxB hyC hyD
      -- (x, y) is in both closed rectangles i and j.
      have hxi1 : ((i.1.1 : ℚ) : ℝ) ≤ x := by
        have h : ((i.1.1 : ℚ) : ℝ) ≤ ((A : ℚ) : ℝ) := by
          simp only [A, Rat.cast_max]; exact le_max_left _ _
        exact h.trans hxA
      have hxi2 : x ≤ ((i.1.2 : ℚ) : ℝ) := by
        have h : ((B : ℚ) : ℝ) ≤ ((i.1.2 : ℚ) : ℝ) := by
          simp only [B, Rat.cast_min]; exact min_le_left _ _
        exact hxB.trans h
      have hyi1 : ((i.2.1 : ℚ) : ℝ) ≤ y := by
        have h : ((i.2.1 : ℚ) : ℝ) ≤ ((C : ℚ) : ℝ) := by
          simp only [C, Rat.cast_max]; exact le_max_left _ _
        exact h.trans hyC
      have hyi2 : y ≤ ((i.2.2 : ℚ) : ℝ) := by
        have h : ((D : ℚ) : ℝ) ≤ ((i.2.2 : ℚ) : ℝ) := by
          simp only [D, Rat.cast_min]; exact min_le_left _ _
        exact hyD.trans h
      have hxj1 : ((j.1.1 : ℚ) : ℝ) ≤ x := by
        have h : ((j.1.1 : ℚ) : ℝ) ≤ ((A : ℚ) : ℝ) := by
          simp only [A, Rat.cast_max]; exact le_max_right _ _
        exact h.trans hxA
      have hxj2 : x ≤ ((j.1.2 : ℚ) : ℝ) := by
        have h : ((B : ℚ) : ℝ) ≤ ((j.1.2 : ℚ) : ℝ) := by
          simp only [B, Rat.cast_min]; exact min_le_right _ _
        exact hxB.trans h
      have hyj1 : ((j.2.1 : ℚ) : ℝ) ≤ y := by
        have h : ((j.2.1 : ℚ) : ℝ) ≤ ((C : ℚ) : ℝ) := by
          simp only [C, Rat.cast_max]; exact le_max_right _ _
        exact h.trans hyC
      have hyj2 : y ≤ ((j.2.2 : ℚ) : ℝ) := by
        have h : ((D : ℚ) : ℝ) ≤ ((j.2.2 : ℚ) : ℝ) := by
          simp only [D, Rat.cast_min]; exact min_le_right _ _
        exact hyD.trans h
      obtain ⟨hpxy, hxyq⟩ := hi x y hxi1 hxi2 hyi1 hyi2
      obtain ⟨hrxy, hxys⟩ := hj x y hxj1 hxj2 hyj1 hyj2
      refine ⟨?_, ?_⟩
      · show ((max p r : ℚ) : ℝ) < x * y
        rw [Rat.cast_max]; exact max_lt hpxy hrxy
      · show x * y < ((min q s : ℚ) : ℝ)
        rw [Rat.cast_min]; exact lt_min hxyq hxys
    have hle := SigmaCompleteLattice.le_σiSup
      (fun (rs : RealGen × RealGen) =>
        if MulCond (max p r, min q s) rs
        then SigmaFrame.Tensor.tmul (gen rs.1.1 rs.1.2) (gen rs.2.1 rs.2.2)
        else ⊥) ((A, B), (C, D))
    calc SigmaFrame.Tensor.tmul (gen A B) (gen C D)
        = (if MulCond (max p r, min q s) ((A, B), (C, D))
            then SigmaFrame.Tensor.tmul
              (gen ((A, B), (C, D)).1.1 ((A, B), (C, D)).1.2)
              (gen ((A, B), (C, D)).2.1 ((A, B), (C, D)).2.2)
            else ⊥) := (if_pos hcond).symm
      _ ≤ _ := hle
  · -- RHS ≤ LHS: each term `MulCond (max p r, min q s) i` satisfies both sub-conds.
    unfold mulFun
    apply SigmaCompleteLattice.σiSup_le
    intro i
    by_cases hi : MulCond (max p r, min q s) i
    swap
    · simp [hi]
    rw [if_pos hi]
    have hi_pq : MulCond (p, q) i := by
      refine hi.mono ⟨?_, ?_⟩
      · show ((p : ℚ) : ℝ) ≤ ((max p r : ℚ) : ℝ)
        rw [Rat.cast_max]; exact le_max_left _ _
      · show ((min q s : ℚ) : ℝ) ≤ ((q : ℚ) : ℝ)
        rw [Rat.cast_min]; exact min_le_left _ _
    have hi_rs : MulCond (r, s) i := by
      refine hi.mono ⟨?_, ?_⟩
      · show ((r : ℚ) : ℝ) ≤ ((max p r : ℚ) : ℝ)
        rw [Rat.cast_max]; exact le_max_right _ _
      · show ((min q s : ℚ) : ℝ) ≤ ((s : ℚ) : ℝ)
        rw [Rat.cast_min]; exact min_le_right _ _
    have htmul_le_pq : SigmaFrame.Tensor.tmul (gen i.1.1 i.1.2) (gen i.2.1 i.2.2) ≤
        SigmaCompleteLattice.σiSup (fun rs : RealGen × RealGen =>
          if MulCond (p, q) rs
          then SigmaFrame.Tensor.tmul (gen rs.1.1 rs.1.2) (gen rs.2.1 rs.2.2)
          else ⊥) := by
      have hle := SigmaCompleteLattice.le_σiSup
        (fun (rs : RealGen × RealGen) =>
          if MulCond (p, q) rs
          then SigmaFrame.Tensor.tmul (gen rs.1.1 rs.1.2) (gen rs.2.1 rs.2.2)
          else ⊥) i
      calc SigmaFrame.Tensor.tmul (gen i.1.1 i.1.2) (gen i.2.1 i.2.2)
          = (if MulCond (p, q) i
              then SigmaFrame.Tensor.tmul (gen i.1.1 i.1.2) (gen i.2.1 i.2.2)
              else ⊥) := (if_pos hi_pq).symm
        _ ≤ _ := hle
    have htmul_le_rs : SigmaFrame.Tensor.tmul (gen i.1.1 i.1.2) (gen i.2.1 i.2.2) ≤
        SigmaCompleteLattice.σiSup (fun rs : RealGen × RealGen =>
          if MulCond (r, s) rs
          then SigmaFrame.Tensor.tmul (gen rs.1.1 rs.1.2) (gen rs.2.1 rs.2.2)
          else ⊥) := by
      have hle := SigmaCompleteLattice.le_σiSup
        (fun (rs : RealGen × RealGen) =>
          if MulCond (r, s) rs
          then SigmaFrame.Tensor.tmul (gen rs.1.1 rs.1.2) (gen rs.2.1 rs.2.2)
          else ⊥) i
      calc SigmaFrame.Tensor.tmul (gen i.1.1 i.1.2) (gen i.2.1 i.2.2)
          = (if MulCond (r, s) i
              then SigmaFrame.Tensor.tmul (gen i.1.1 i.1.2) (gen i.2.1 i.2.2)
              else ⊥) := (if_pos hi_rs).symm
        _ ≤ _ := hle
    exact le_inf htmul_le_pq htmul_le_rs

/-! ### R3 (interpolation)

`mulFun (p, q) = ⋁σ over (p', q') interpolant of (p, q) of mulFun (p', q')`.

**Forward ≤**: each rectangle `rs` with `MulCond (p, q) rs` yields, by the
bilinear extremum, strict bounds `p < min corners ≤ max corners < q`. Pick
rational `p' ∈ (p, min corners)` and `q' ∈ (max corners, q)`. Then
`MulCond (p', q') rs`, and `p < p' < q' < q`.

**Backward ≥**: for each interpolant `(p', q')`, `MulCond (p', q') rs`
implies `MulCond (p, q) rs` by tube widening (`MulCond.mono`). -/

private theorem mulFun_R3 (p q : ℚ) :
    FreeσFrame.lift mulFun (formalInterval p q) =
      FreeσFrame.lift mulFun
        (SigmaCompleteLattice.σiSup (fun (b : RealGen) =>
          if p < b.1 ∧ b.1 < b.2 ∧ b.2 < q then FreeσFrame.unit b else ⊥)) := by
  classical
  rw [show formalInterval p q = FreeσFrame.unit (p, q) from rfl,
      lift_mulFun_unit, SigmaFrameHom.map_σiSup]
  have hbody : (fun b : RealGen =>
      FreeσFrame.lift mulFun (if p < b.1 ∧ b.1 < b.2 ∧ b.2 < q
        then FreeσFrame.unit b else (⊥ : FreeσFrame RealGen))) =
      (fun b : RealGen =>
        if p < b.1 ∧ b.1 < b.2 ∧ b.2 < q
          then mulFun b else (⊥ : Reals ⊗σ Reals)) := by
    funext b
    by_cases hb : p < b.1 ∧ b.1 < b.2 ∧ b.2 < q
    · rw [if_pos hb, if_pos hb, lift_mulFun_unit]
    · rw [if_neg hb, if_neg hb, SigmaFrameHom.map_bot]
  rw [hbody]
  apply le_antisymm
  · -- mulFun (p, q) ≤ σiSup over interpolants of mulFun (p', q')
    unfold mulFun
    apply SigmaCompleteLattice.σiSup_le
    intro rs
    by_cases hcond : MulCond (p, q) rs
    swap
    · simp [hcond]
    rw [if_pos hcond]
    -- Degenerate rectangle → tmul = ⊥.
    by_cases hdeg1 : rs.1.2 ≤ rs.1.1
    · rw [gen_eq_bot_of_ge hdeg1, SigmaFrame.Tensor.tmul_def,
          SigmaFrameHom.map_bot, bot_inf_eq]; exact bot_le
    by_cases hdeg2 : rs.2.2 ≤ rs.2.1
    · rw [gen_eq_bot_of_ge hdeg2, SigmaFrame.Tensor.tmul_def (a := gen rs.1.1 rs.1.2),
          SigmaFrameHom.map_bot, inf_bot_eq]; exact bot_le
    push_neg at hdeg1 hdeg2
    -- Non-degenerate: rs.1.1 < rs.1.2 ∧ rs.2.1 < rs.2.2.
    -- Extract the 4 corner-product bounds from MulCond.
    have hdeg1_le : (rs.1.1 : ℝ) ≤ (rs.1.2 : ℝ) := by exact_mod_cast hdeg1.le
    have hdeg2_le : (rs.2.1 : ℝ) ≤ (rs.2.2 : ℝ) := by exact_mod_cast hdeg2.le
    have h11 := hcond (rs.1.1 : ℝ) (rs.2.1 : ℝ) le_rfl hdeg1_le le_rfl hdeg2_le
    have h12 := hcond (rs.1.1 : ℝ) (rs.2.2 : ℝ) le_rfl hdeg1_le hdeg2_le le_rfl
    have h21 := hcond (rs.1.2 : ℝ) (rs.2.1 : ℝ) hdeg1_le le_rfl le_rfl hdeg2_le
    have h22 := hcond (rs.1.2 : ℝ) (rs.2.2 : ℝ) hdeg1_le le_rfl hdeg2_le le_rfl
    -- Corner products (as rational expressions, inlined).
    set M_min : ℚ := min (min (rs.1.1 * rs.2.1) (rs.1.1 * rs.2.2))
                        (min (rs.1.2 * rs.2.1) (rs.1.2 * rs.2.2)) with hMmin_def
    set M_max : ℚ := max (max (rs.1.1 * rs.2.1) (rs.1.1 * rs.2.2))
                        (max (rs.1.2 * rs.2.1) (rs.1.2 * rs.2.2)) with hMmax_def
    -- p < each corner (as rationals).
    have hp_c1 : p < rs.1.1 * rs.2.1 := by exact_mod_cast h11.1
    have hp_c2 : p < rs.1.1 * rs.2.2 := by exact_mod_cast h12.1
    have hp_c3 : p < rs.1.2 * rs.2.1 := by exact_mod_cast h21.1
    have hp_c4 : p < rs.1.2 * rs.2.2 := by exact_mod_cast h22.1
    have hc1_q : rs.1.1 * rs.2.1 < q := by exact_mod_cast h11.2
    have hc2_q : rs.1.1 * rs.2.2 < q := by exact_mod_cast h12.2
    have hc3_q : rs.1.2 * rs.2.1 < q := by exact_mod_cast h21.2
    have hc4_q : rs.1.2 * rs.2.2 < q := by exact_mod_cast h22.2
    have hp_Mmin : p < M_min := by
      rw [hMmin_def]; exact lt_min (lt_min hp_c1 hp_c2) (lt_min hp_c3 hp_c4)
    have hMmax_q : M_max < q := by
      rw [hMmax_def]; exact max_lt (max_lt hc1_q hc2_q) (max_lt hc3_q hc4_q)
    have hMmin_Mmax : M_min ≤ M_max := by
      rw [hMmin_def, hMmax_def]
      calc min (min (rs.1.1 * rs.2.1) (rs.1.1 * rs.2.2))
             (min (rs.1.2 * rs.2.1) (rs.1.2 * rs.2.2)) ≤ rs.1.1 * rs.2.1 :=
            (min_le_left _ _).trans (min_le_left _ _)
        _ ≤ max (max (rs.1.1 * rs.2.1) (rs.1.1 * rs.2.2))
              (max (rs.1.2 * rs.2.1) (rs.1.2 * rs.2.2)) :=
            (le_max_left _ _).trans (le_max_left _ _)
    -- Pick interpolant rationals p' ∈ (p, M_min), q' ∈ (M_max, q).
    set p' : ℚ := (p + M_min) / 2
    set q' : ℚ := (M_max + q) / 2
    have hp_p' : p < p' := by show p < (p + M_min) / 2; linarith
    have hp'_Mmin : p' < M_min := by show (p + M_min) / 2 < M_min; linarith
    have hMmax_q' : M_max < q' := by show M_max < (M_max + q) / 2; linarith
    have hq'_q : q' < q := by show (M_max + q) / 2 < q; linarith
    have hp'_q' : p' < q' := hp'_Mmin.trans_le (hMmin_Mmax.trans hMmax_q'.le)
    -- MulCond (p', q') rs: from bilinear extremum.
    have hcond' : MulCond (p', q') rs := by
      intro x y hx1 hx2 hy1 hy2
      have hmin_key := min_corners_le_mul
        ((rs.1.1 : ℚ) : ℝ) ((rs.1.2 : ℚ) : ℝ)
        ((rs.2.1 : ℚ) : ℝ) ((rs.2.2 : ℚ) : ℝ)
        x y hx1 hx2 hy1 hy2
      have hmax_key := mul_le_max_corners
        ((rs.1.1 : ℚ) : ℝ) ((rs.1.2 : ℚ) : ℝ)
        ((rs.2.1 : ℚ) : ℝ) ((rs.2.2 : ℚ) : ℝ)
        x y hx1 hx2 hy1 hy2
      -- The helpers give bounds via the 4 corner products (in ℝ).
      -- We unfold M_min/M_max and compare, using that rational cast preserves <.
      refine ⟨?_, ?_⟩
      · -- p' < x*y via p' < M_min ≤ x*y (at ℝ level).
        have : ((p' : ℚ) : ℝ) < x * y := by
          refine lt_of_lt_of_le ?_ hmin_key
          push_cast
          have hp'_Mmin_ℝ : ((p' : ℚ) : ℝ) < ((M_min : ℚ) : ℝ) := by exact_mod_cast hp'_Mmin
          show ((p' : ℚ) : ℝ) < _
          have heq : ((M_min : ℚ) : ℝ) =
              min (min (((rs.1.1 : ℚ) : ℝ) * ((rs.2.1 : ℚ) : ℝ))
                    (((rs.1.1 : ℚ) : ℝ) * ((rs.2.2 : ℚ) : ℝ)))
                  (min (((rs.1.2 : ℚ) : ℝ) * ((rs.2.1 : ℚ) : ℝ))
                    (((rs.1.2 : ℚ) : ℝ) * ((rs.2.2 : ℚ) : ℝ))) := by
            rw [hMmin_def]; push_cast; rfl
          rw [← heq]; exact hp'_Mmin_ℝ
        exact this
      · have : x * y < ((q' : ℚ) : ℝ) := by
          refine lt_of_le_of_lt hmax_key ?_
          push_cast
          have hMmax_q'_ℝ : ((M_max : ℚ) : ℝ) < ((q' : ℚ) : ℝ) := by exact_mod_cast hMmax_q'
          show _ < ((q' : ℚ) : ℝ)
          have heq : ((M_max : ℚ) : ℝ) =
              max (max (((rs.1.1 : ℚ) : ℝ) * ((rs.2.1 : ℚ) : ℝ))
                    (((rs.1.1 : ℚ) : ℝ) * ((rs.2.2 : ℚ) : ℝ)))
                  (max (((rs.1.2 : ℚ) : ℝ) * ((rs.2.1 : ℚ) : ℝ))
                    (((rs.1.2 : ℚ) : ℝ) * ((rs.2.2 : ℚ) : ℝ))) := by
            rw [hMmax_def]; push_cast; rfl
          rw [← heq]; exact hMmax_q'_ℝ
        exact this
    -- Now: tmul ≤ mulFun (p', q') ≤ σiSup over interpolants.
    have htmul_le : SigmaFrame.Tensor.tmul (gen rs.1.1 rs.1.2) (gen rs.2.1 rs.2.2) ≤
        mulFun (p', q') := by
      unfold mulFun
      have hle := SigmaCompleteLattice.le_σiSup
        (fun (r' : RealGen × RealGen) =>
          if MulCond (p', q') r'
          then SigmaFrame.Tensor.tmul (gen r'.1.1 r'.1.2) (gen r'.2.1 r'.2.2)
          else ⊥) rs
      calc SigmaFrame.Tensor.tmul (gen rs.1.1 rs.1.2) (gen rs.2.1 rs.2.2)
          = (if MulCond (p', q') rs
              then SigmaFrame.Tensor.tmul (gen rs.1.1 rs.1.2) (gen rs.2.1 rs.2.2)
              else ⊥) := (if_pos hcond').symm
        _ ≤ _ := hle
    have hfun_le : mulFun (p', q') ≤ SigmaCompleteLattice.σiSup
        (fun b : RealGen =>
          if p < b.1 ∧ b.1 < b.2 ∧ b.2 < q
            then mulFun b else (⊥ : Reals ⊗σ Reals)) := by
      have hle := SigmaCompleteLattice.le_σiSup
        (fun b : RealGen =>
          if p < b.1 ∧ b.1 < b.2 ∧ b.2 < q
            then mulFun b else (⊥ : Reals ⊗σ Reals)) (p', q')
      calc mulFun (p', q')
          = (if p < (p', q').1 ∧ (p', q').1 < (p', q').2 ∧ (p', q').2 < q
              then mulFun (p', q') else (⊥ : Reals ⊗σ Reals)) :=
            (if_pos ⟨hp_p', hp'_q', hq'_q⟩).symm
        _ ≤ _ := hle
    exact htmul_le.trans hfun_le
  · -- σiSup over interpolants of mulFun ≤ mulFun (p, q)
    apply SigmaCompleteLattice.σiSup_le
    intro b
    by_cases hb : p < b.1 ∧ b.1 < b.2 ∧ b.2 < q
    swap
    · simp [hb]
    rw [if_pos hb]
    obtain ⟨hpb1, _, hb2q⟩ := hb
    unfold mulFun
    apply SigmaCompleteLattice.σiSup_le
    intro rs
    by_cases hcond : MulCond b rs
    swap
    · simp [hcond]
    rw [if_pos hcond]
    -- MulCond (b.1, b.2) rs and p < b.1, b.2 < q imply MulCond (p, q) rs.
    have hcond' : MulCond (p, q) rs := by
      refine hcond.mono ⟨?_, ?_⟩
      · show ((p : ℚ) : ℝ) ≤ ((b.1 : ℚ) : ℝ); exact_mod_cast hpb1.le
      · show ((b.2 : ℚ) : ℝ) ≤ ((q : ℚ) : ℝ); exact_mod_cast hb2q.le
    have hle := SigmaCompleteLattice.le_σiSup
      (fun (r' : RealGen × RealGen) =>
        if MulCond (p, q) r'
        then SigmaFrame.Tensor.tmul (gen r'.1.1 r'.1.2) (gen r'.2.1 r'.2.2)
        else ⊥) rs
    calc SigmaFrame.Tensor.tmul (gen rs.1.1 rs.1.2) (gen rs.2.1 rs.2.2)
        = (if MulCond (p, q) rs
            then SigmaFrame.Tensor.tmul (gen rs.1.1 rs.1.2) (gen rs.2.1 rs.2.2)
            else ⊥) := (if_pos hcond').symm
      _ ≤ _ := hle

/-! ### R4 (top)

`⊤ = ⋁σ over (p, q) of mulFun (p, q)`.

Each rectangle tmul `tmul (gen ab.1 ab.2) (gen cd.1 cd.2)` fits inside some
`mulFun (p, q)` by taking `p = M_min - 1, q = M_max + 1` where M_min/M_max
are the rectangle's corner-product min/max. -/

private theorem mulFun_R4 :
    FreeσFrame.lift mulFun (⊤ : FreeσFrame RealGen) =
      FreeσFrame.lift mulFun
        (SigmaCompleteLattice.σiSup (fun (pq : RealGen) => FreeσFrame.unit pq)) := by
  classical
  rw [map_top, SigmaFrameHom.map_σiSup]
  have hbody : (fun pq : RealGen =>
      FreeσFrame.lift mulFun (FreeσFrame.unit pq)) =
      (fun pq : RealGen => mulFun pq) := by
    funext pq; rw [lift_mulFun_unit]
  rw [hbody]
  apply le_antisymm
  · -- ⊤ ≤ σiSup over pq of mulFun pq
    have key : (⊤ : Reals ⊗σ Reals) = SigmaCompleteLattice.σiSup (fun ab : RealGen =>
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
    -- tmul (gen ab.1 ab.2) (gen cd.1 cd.2) fits in mulFun (M_min - 1, M_max + 1).
    set P : ℚ := min (min (ab.1 * cd.1) (ab.1 * cd.2))
                    (min (ab.2 * cd.1) (ab.2 * cd.2)) - 1 with hP_def
    set Q : ℚ := max (max (ab.1 * cd.1) (ab.1 * cd.2))
                    (max (ab.2 * cd.1) (ab.2 * cd.2)) + 1 with hQ_def
    -- Show MulCond (P, Q) (ab, cd).
    have hcond : MulCond (P, Q) (ab, cd) := by
      intro x y hx1 hx2 hy1 hy2
      have hmin_key := min_corners_le_mul
        ((ab.1 : ℚ) : ℝ) ((ab.2 : ℚ) : ℝ)
        ((cd.1 : ℚ) : ℝ) ((cd.2 : ℚ) : ℝ)
        x y hx1 hx2 hy1 hy2
      have hmax_key := mul_le_max_corners
        ((ab.1 : ℚ) : ℝ) ((ab.2 : ℚ) : ℝ)
        ((cd.1 : ℚ) : ℝ) ((cd.2 : ℚ) : ℝ)
        x y hx1 hx2 hy1 hy2
      refine ⟨?_, ?_⟩
      · -- P < x*y via P < M_min ≤ x*y.
        refine lt_of_lt_of_le ?_ hmin_key
        rw [hP_def]; push_cast; linarith
      · refine lt_of_le_of_lt hmax_key ?_
        rw [hQ_def]; push_cast; linarith
    have htmul_le : SigmaFrame.Tensor.tmul (gen ab.1 ab.2) (gen cd.1 cd.2) ≤
        mulFun (P, Q) := by
      unfold mulFun
      have hle := SigmaCompleteLattice.le_σiSup
        (fun (rs : RealGen × RealGen) =>
          if MulCond (P, Q) rs
          then SigmaFrame.Tensor.tmul (gen rs.1.1 rs.1.2) (gen rs.2.1 rs.2.2)
          else ⊥) (ab, cd)
      calc SigmaFrame.Tensor.tmul (gen ab.1 ab.2) (gen cd.1 cd.2)
          = (if MulCond (P, Q) (ab, cd)
              then SigmaFrame.Tensor.tmul (gen ((ab, cd)).1.1 ((ab, cd)).1.2)
                (gen ((ab, cd)).2.1 ((ab, cd)).2.2)
              else ⊥) := (if_pos hcond).symm
        _ ≤ _ := hle
    have hfun_le : mulFun (P, Q) ≤
        SigmaCompleteLattice.σiSup (fun pq : RealGen => mulFun pq) :=
      SigmaCompleteLattice.le_σiSup _ (P, Q)
    exact htmul_le.trans hfun_le
  · exact le_top

/-! ### R2 (overlap union) — easy direction

`mulFun (p, q) ⊔ mulFun (r, s) ≤ mulFun (p, s)` when `p ≤ r < q ≤ s`.
Each summand's tubes widen: `(p, q) ⊆ (p, s)` and `(r, s) ⊆ (p, s)`. -/

theorem mulFun_sup_le_mulFun (p q r s : ℚ) (h₁ : p ≤ r) (h₃ : q ≤ s) :
    mulFun (p, q) ⊔ mulFun (r, s) ≤ mulFun (p, s) := by
  classical
  apply sup_le
  · unfold mulFun
    apply SigmaCompleteLattice.σiSup_le
    intro i
    by_cases hi : MulCond (p, q) i
    swap
    · simp [hi]
    rw [if_pos hi]
    have hi' : MulCond (p, s) i :=
      MulCond.mono (pq := (p, q)) (pq' := (p, s))
        ⟨le_rfl, by show ((q : ℚ) : ℝ) ≤ ((s : ℚ) : ℝ); exact_mod_cast h₃⟩ hi
    have hle := SigmaCompleteLattice.le_σiSup
      (fun (rs : RealGen × RealGen) =>
        if MulCond (p, s) rs
        then SigmaFrame.Tensor.tmul (gen rs.1.1 rs.1.2) (gen rs.2.1 rs.2.2)
        else ⊥) i
    calc SigmaFrame.Tensor.tmul (gen i.1.1 i.1.2) (gen i.2.1 i.2.2)
        = (if MulCond (p, s) i
            then SigmaFrame.Tensor.tmul (gen i.1.1 i.1.2) (gen i.2.1 i.2.2)
            else ⊥) := (if_pos hi').symm
      _ ≤ _ := hle
  · unfold mulFun
    apply SigmaCompleteLattice.σiSup_le
    intro i
    by_cases hi : MulCond (r, s) i
    swap
    · simp [hi]
    rw [if_pos hi]
    have hi' : MulCond (p, s) i :=
      MulCond.mono (pq := (r, s)) (pq' := (p, s))
        ⟨by show ((p : ℚ) : ℝ) ≤ ((r : ℚ) : ℝ); exact_mod_cast h₁, le_rfl⟩ hi
    have hle := SigmaCompleteLattice.le_σiSup
      (fun (rs : RealGen × RealGen) =>
        if MulCond (p, s) rs
        then SigmaFrame.Tensor.tmul (gen rs.1.1 rs.1.2) (gen rs.2.1 rs.2.2)
        else ⊥) i
    calc SigmaFrame.Tensor.tmul (gen i.1.1 i.1.2) (gen i.2.1 i.2.2)
        = (if MulCond (p, s) i
            then SigmaFrame.Tensor.tmul (gen i.1.1 i.1.2) (gen i.2.1 i.2.2)
            else ⊥) := (if_pos hi').symm
      _ ≤ _ := hle

/-! ### R2 — hard direction: rectangle subdivision

Given a non-degenerate rectangle `rs = ((r', t'), (s', u'))` with `MulCond (p, s)
rs`, we subdivide into fine-enough sub-rectangles so that each sub-rect's image
has range < `q - r`. This forces each sub-rect to fit one of the two sub-tubes
`(p, q)` or `(r, s)` (since fitting neither would force range ≥ `q - r`).

The **bilinear range bound**: for a sub-rect `[a, a'] × [b, b']` with all
coordinates bounded by `B` in absolute value, any two points `(x, y), (x', y')`
in the closed sub-rect satisfy `|x*y - x'*y'| ≤ B·(a' - a) + B·(b' - b)`. This
follows from `|xy - x'y'| ≤ |x - x'|·|y| + |x'|·|y - y'|`. -/

/-- Absolute bound lemma for rational products: for `a, a', b, b' ∈ ℚ` with
`|a|, |a'|, |b|, |b'| ≤ B`, the difference of any two corner products is
bounded by `B · (|a - a'| + |b - b'|)`. Used to show sub-rect's image range
shrinks with sub-rect dimensions. -/
private lemma mul_corner_diff_abs (a a' b b' B : ℚ)
    (hB_nonneg : 0 ≤ B)
    (habs_a : |a| ≤ B) (habs_a' : |a'| ≤ B) (habs_b : |b| ≤ B) (habs_b' : |b'| ≤ B) :
    |a * b - a' * b'| ≤ B * |a - a'| + B * |b - b'| := by
  have expand : a * b - a' * b' = b * (a - a') + a' * (b - b') := by ring
  rw [expand]
  calc |b * (a - a') + a' * (b - b')|
      ≤ |b * (a - a')| + |a' * (b - b')| := abs_add_le _ _
    _ = |b| * |a - a'| + |a'| * |b - b'| := by rw [abs_mul, abs_mul]
    _ ≤ B * |a - a'| + B * |b - b'| := by
        gcongr

private lemma mulFun_case_helper (p q r s r'' t'' s'' u'' : ℚ)
    (h₂ : r < q) (hcond : MulCond (p, s) ((r'', t''), (s'', u'')))
    (hrt : r'' < t'') (hsu : s'' < u'') :
    SigmaFrame.Tensor.tmul (gen r'' t'') (gen s'' u'') ≤
      mulFun (p, q) ⊔ mulFun (r, s) := by
  classical
  -- Coordinate absolute-value bound `B ≥ 1` on `|r''|, |t''|, |s''|, |u''|`.
  set B : ℚ := max 1 (max (max |r''| |t''|) (max |s''| |u''|)) with hB_def
  have hB_pos : (0 : ℚ) < B :=
    lt_of_lt_of_le (by norm_num : (0 : ℚ) < 1) (by rw [hB_def]; exact le_max_left _ _)
  have hB_nonneg : (0 : ℚ) ≤ B := hB_pos.le
  have hB_r'' : |r''| ≤ B := by
    rw [hB_def]
    exact le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) (le_max_right _ _)
  have hB_t'' : |t''| ≤ B := by
    rw [hB_def]
    exact le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) (le_max_right _ _)
  have hB_s'' : |s''| ≤ B := by
    rw [hB_def]
    exact le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) (le_max_right _ _)
  have hB_u'' : |u''| ≤ B := by
    rw [hB_def]
    exact le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) (le_max_right _ _)
  have hqr : (0 : ℚ) < q - r := sub_pos.mpr h₂
  have hrt_pos : (0 : ℚ) < t'' - r'' := sub_pos.mpr hrt
  have hsu_pos : (0 : ℚ) < u'' - s'' := sub_pos.mpr hsu
  obtain ⟨N, hN⟩ : ∃ N : ℕ, (8 * B * (t'' - r'') / (q - r) : ℚ) < N := exists_nat_gt _
  obtain ⟨M, hM⟩ : ∃ M : ℕ, (8 * B * (u'' - s'') / (q - r) : ℚ) < M := exists_nat_gt _
  set x : ℕ → ℚ := fun k => r'' + (k : ℚ) * (t'' - r'') / (N + 2) with hx_def
  set y : ℕ → ℚ := fun l => s'' + (l : ℚ) * (u'' - s'') / (M + 2) with hy_def
  have hNp : (0 : ℚ) < (N : ℚ) + 2 := by positivity
  have hMp : (0 : ℚ) < (M : ℚ) + 2 := by positivity
  have hx_mono : StrictMono x := by
    intro i j hij
    simp only [hx_def]
    have hij' : ((i : ℕ) : ℚ) < (j : ℕ) := by exact_mod_cast hij
    have hmul : ((i : ℕ) : ℚ) * (t'' - r'') < ((j : ℕ) : ℚ) * (t'' - r'') :=
      mul_lt_mul_of_pos_right hij' hrt_pos
    have hdiv : ((i : ℕ) : ℚ) * (t'' - r'') / ((N : ℚ) + 2) <
        ((j : ℕ) : ℚ) * (t'' - r'') / ((N : ℚ) + 2) :=
      div_lt_div_of_pos_right hmul hNp
    linarith
  have hy_mono : StrictMono y := by
    intro i j hij
    simp only [hy_def]
    have hij' : ((i : ℕ) : ℚ) < (j : ℕ) := by exact_mod_cast hij
    have hmul : ((i : ℕ) : ℚ) * (u'' - s'') < ((j : ℕ) : ℚ) * (u'' - s'') :=
      mul_lt_mul_of_pos_right hij' hsu_pos
    have hdiv : ((i : ℕ) : ℚ) * (u'' - s'') / ((M : ℚ) + 2) <
        ((j : ℕ) : ℚ) * (u'' - s'') / ((M : ℚ) + 2) :=
      div_lt_div_of_pos_right hmul hMp
    linarith
  have hx0 : x 0 = r'' := by simp [hx_def]
  have hxN : x (N + 2) = t'' := by
    simp only [hx_def]
    push_cast; field_simp; ring
  have hy0 : y 0 = s'' := by simp [hy_def]
  have hyM : y (M + 2) = u'' := by
    simp only [hy_def]
    push_cast; field_simp; ring
  have hgen1 : gen r'' t'' =
      (Finset.range (N + 1)).sup (fun k : ℕ => gen (x k) (x (k + 2))) := by
    rw [← hx0, ← hxN]; exact (gen_chain_sup x hx_mono N).symm
  have hgen2 : gen s'' u'' =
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
  -- Sub-rect boundary values.
  have ha_lt : x k < x (k + 2) := hx_mono (by omega)
  have hb_lt : y l < y (l + 2) := hy_mono (by omega)
  have ha_ge : r'' ≤ x k := hx0 ▸ hx_mono.monotone (Nat.zero_le _)
  have ha'_le : x (k + 2) ≤ t'' := hxN ▸ hx_mono.monotone (by omega)
  have hb_ge : s'' ≤ y l := hy0 ▸ hy_mono.monotone (Nat.zero_le _)
  have hb'_le : y (l + 2) ≤ u'' := hyM ▸ hy_mono.monotone (by omega)
  have hxwidth : x (k + 2) - x k = 2 * (t'' - r'') / ((N : ℚ) + 2) := by
    simp only [hx_def]; push_cast; ring
  have hywidth : y (l + 2) - y l = 2 * (u'' - s'') / ((M : ℚ) + 2) := by
    simp only [hy_def]; push_cast; ring
  have hxbound : B * (x (k + 2) - x k) < (q - r) / 4 := by
    rw [hxwidth]
    have hN' : (8 * B * (t'' - r'') / (q - r) : ℚ) < (N : ℚ) + 2 := by linarith
    rw [div_lt_iff₀ hqr] at hN'
    -- hN' : 8 * B * (t'' - r'') < (q - r) * (N + 2)
    -- Goal: B * (2 * (t'' - r'') / (N + 2)) < (q - r) / 4
    have hrt'' : 0 ≤ t'' - r'' := hrt_pos.le
    rw [show B * (2 * (t'' - r'') / ((N : ℚ) + 2)) =
          (2 * B * (t'' - r'')) / ((N : ℚ) + 2) by ring]
    rw [div_lt_div_iff₀ hNp (by linarith : (0 : ℚ) < 4)]
    linarith
  have hybound : B * (y (l + 2) - y l) < (q - r) / 4 := by
    rw [hywidth]
    have hM' : (8 * B * (u'' - s'') / (q - r) : ℚ) < (M : ℚ) + 2 := by linarith
    rw [div_lt_iff₀ hqr] at hM'
    have hsu'' : 0 ≤ u'' - s'' := hsu_pos.le
    rw [show B * (2 * (u'' - s'') / ((M : ℚ) + 2)) =
          (2 * B * (u'' - s'')) / ((M : ℚ) + 2) by ring]
    rw [div_lt_div_iff₀ hMp (by linarith : (0 : ℚ) < 4)]
    linarith
  have hsubcond : MulCond (p, s) ((x k, x (k + 2)), (y l, y (l + 2))) := by
    apply MulCond.sub (pq := (p, s)) (rs := ((r'', t''), (s'', u'')))
      (rs' := ((x k, x (k + 2)), (y l, y (l + 2))))
    · refine ⟨?_, ?_, ?_, ?_⟩
      · show ((r'' : ℚ) : ℝ) ≤ ((x k : ℚ) : ℝ); exact_mod_cast ha_ge
      · show ((x (k + 2) : ℚ) : ℝ) ≤ ((t'' : ℚ) : ℝ); exact_mod_cast ha'_le
      · show ((s'' : ℚ) : ℝ) ≤ ((y l : ℚ) : ℝ); exact_mod_cast hb_ge
      · show ((y (l + 2) : ℚ) : ℝ) ≤ ((u'' : ℚ) : ℝ); exact_mod_cast hb'_le
    · exact hcond
  -- Abs bounds on sub-rect coords, each ≤ B.
  have hxk_le_t'' : x k ≤ t'' := ha_lt.le.trans ha'_le
  have hxk'_ge_r'' : r'' ≤ x (k + 2) := ha_ge.trans ha_lt.le
  have hyl_le_u'' : y l ≤ u'' := hb_lt.le.trans hb'_le
  have hyl'_ge_s'' : s'' ≤ y (l + 2) := hb_ge.trans hb_lt.le
  have habs_xk : |x k| ≤ B := by
    rw [abs_le]; refine ⟨?_, ?_⟩
    · linarith [neg_abs_le r'', hB_r'', ha_ge]
    · linarith [le_abs_self t'', hB_t'', hxk_le_t'']
  have habs_xk' : |x (k + 2)| ≤ B := by
    rw [abs_le]; refine ⟨?_, ?_⟩
    · linarith [neg_abs_le r'', hB_r'', hxk'_ge_r'']
    · linarith [le_abs_self t'', hB_t'', ha'_le]
  have habs_yl : |y l| ≤ B := by
    rw [abs_le]; refine ⟨?_, ?_⟩
    · linarith [neg_abs_le s'', hB_s'', hb_ge]
    · linarith [le_abs_self u'', hB_u'', hyl_le_u'']
  have habs_yl' : |y (l + 2)| ≤ B := by
    rw [abs_le]; refine ⟨?_, ?_⟩
    · linarith [neg_abs_le s'', hB_s'', hyl'_ge_s'']
    · linarith [le_abs_self u'', hB_u'', hb'_le]
  -- Corner products of sub-rect at rational level.
  have hsub_corner_11 : p < x k * y l ∧ x k * y l < s := by
    have h := hsubcond (x k : ℝ) (y l : ℝ) le_rfl (by exact_mod_cast ha_lt.le)
      le_rfl (by exact_mod_cast hb_lt.le)
    exact ⟨by exact_mod_cast h.1, by exact_mod_cast h.2⟩
  have hsub_corner_12 : p < x k * y (l + 2) ∧ x k * y (l + 2) < s := by
    have h := hsubcond (x k : ℝ) (y (l + 2) : ℝ) le_rfl (by exact_mod_cast ha_lt.le)
      (by exact_mod_cast hb_lt.le) le_rfl
    exact ⟨by exact_mod_cast h.1, by exact_mod_cast h.2⟩
  have hsub_corner_21 : p < x (k + 2) * y l ∧ x (k + 2) * y l < s := by
    have h := hsubcond (x (k + 2) : ℝ) (y l : ℝ) (by exact_mod_cast ha_lt.le) le_rfl
      le_rfl (by exact_mod_cast hb_lt.le)
    exact ⟨by exact_mod_cast h.1, by exact_mod_cast h.2⟩
  have hsub_corner_22 : p < x (k + 2) * y (l + 2) ∧ x (k + 2) * y (l + 2) < s := by
    have h := hsubcond (x (k + 2) : ℝ) (y (l + 2) : ℝ)
      (by exact_mod_cast ha_lt.le) le_rfl (by exact_mod_cast hb_lt.le) le_rfl
    exact ⟨by exact_mod_cast h.1, by exact_mod_cast h.2⟩
  -- Case split: sub-rect fits (p, q) OR (r, s). If neither, then some corner ≥ q and
  -- some corner ≤ r, so their difference is ≥ q - r. But bilinear bound gives ≤ B(h+k)
  -- < (q-r)/2. Contradiction.
  have hcase : (∀ i j : Bool, let a := if i then x k else x (k + 2)
                  let b := if j then y l else y (l + 2)
                  a * b < q) ∨
               (∀ i j : Bool, let a := if i then x k else x (k + 2)
                  let b := if j then y l else y (l + 2)
                  r < a * b) := by
    by_contra hneither
    push_neg at hneither
    obtain ⟨hnot_all_lt_q, hnot_all_gt_r⟩ := hneither
    obtain ⟨i₁, j₁, hgeq⟩ := hnot_all_lt_q
    obtain ⟨i₂, j₂, hler⟩ := hnot_all_gt_r
    -- hgeq: (corner at (i₁, j₁)) ≥ q. hler: (corner at (i₂, j₂)) ≤ r.
    -- Difference ≥ q - r. But bilinear bound ≤ B(|Δx| + |Δy|) ≤ B * 2h + B * 2k... wait
    -- |corner1 - corner2| ≤ B |a₁ - a₂| + B |b₁ - b₂| ≤ B h + B k (since a,a' ∈ {x k, x(k+2)}).
    set a₁ : ℚ := if i₁ then x k else x (k + 2)
    set b₁ : ℚ := if j₁ then y l else y (l + 2)
    set a₂ : ℚ := if i₂ then x k else x (k + 2)
    set b₂ : ℚ := if j₂ then y l else y (l + 2)
    have hax_bound : |a₁| ≤ B := by
      simp only [a₁]; split_ifs <;> assumption
    have hax'_bound : |a₂| ≤ B := by
      simp only [a₂]; split_ifs <;> assumption
    have hby_bound : |b₁| ≤ B := by
      simp only [b₁]; split_ifs <;> assumption
    have hby'_bound : |b₂| ≤ B := by
      simp only [b₂]; split_ifs <;> assumption
    have hdiff_a : |a₁ - a₂| ≤ x (k + 2) - x k := by
      rw [abs_sub_le_iff]
      refine ⟨?_, ?_⟩ <;> · simp only [a₁, a₂]; split_ifs <;> linarith [ha_lt.le]
    have hdiff_b : |b₁ - b₂| ≤ y (l + 2) - y l := by
      rw [abs_sub_le_iff]
      refine ⟨?_, ?_⟩ <;> · simp only [b₁, b₂]; split_ifs <;> linarith [hb_lt.le]
    have hdiff : |a₁ * b₁ - a₂ * b₂| ≤
        B * (x (k + 2) - x k) + B * (y (l + 2) - y l) := by
      calc |a₁ * b₁ - a₂ * b₂|
          ≤ B * |a₁ - a₂| + B * |b₁ - b₂| :=
            mul_corner_diff_abs a₁ a₂ b₁ b₂ B hB_nonneg hax_bound hax'_bound hby_bound hby'_bound
        _ ≤ B * (x (k + 2) - x k) + B * (y (l + 2) - y l) := by
            gcongr
    -- a₁ * b₁ ≥ q, a₂ * b₂ ≤ r, so (a₁ * b₁) - (a₂ * b₂) ≥ q - r.
    have hdiff_ge : q - r ≤ a₁ * b₁ - a₂ * b₂ := by
      show q - r ≤ a₁ * b₁ - a₂ * b₂
      have h1 : q ≤ a₁ * b₁ := by
        show q ≤ a₁ * b₁
        simp only [a₁, b₁] at *
        split_ifs at hgeq ⊢ <;> linarith
      have h2 : a₂ * b₂ ≤ r := by
        show a₂ * b₂ ≤ r
        simp only [a₂, b₂] at *
        split_ifs at hler ⊢ <;> linarith
      linarith
    have hdiff_ge' : q - r ≤ |a₁ * b₁ - a₂ * b₂| := hdiff_ge.trans (le_abs_self _)
    linarith
  -- Helper: derive MulCond (pL, qR) from hypothesis on corners, using bilinear extremum.
  have hderive_cond : ∀ (pL qR : ℚ),
      (pL < x k * y l) → (pL < x k * y (l + 2)) →
      (pL < x (k + 2) * y l) → (pL < x (k + 2) * y (l + 2)) →
      (x k * y l < qR) → (x k * y (l + 2) < qR) →
      (x (k + 2) * y l < qR) → (x (k + 2) * y (l + 2) < qR) →
      MulCond (pL, qR) ((x k, x (k + 2)), (y l, y (l + 2))) := by
    intro pL qR h11 h12 h21 h22 h11' h12' h21' h22' xr yr hxr1 hxr2 hyr1 hyr2
    refine ⟨?_, ?_⟩
    · have hmin_le := min_corners_le_mul ((x k : ℚ) : ℝ) ((x (k + 2) : ℚ) : ℝ)
        ((y l : ℚ) : ℝ) ((y (l + 2) : ℚ) : ℝ) xr yr hxr1 hxr2 hyr1 hyr2
      have hmin_gt : ((pL : ℚ) : ℝ) <
          min (min (((x k : ℚ) : ℝ) * ((y l : ℚ) : ℝ))
                   (((x k : ℚ) : ℝ) * ((y (l + 2) : ℚ) : ℝ)))
              (min (((x (k + 2) : ℚ) : ℝ) * ((y l : ℚ) : ℝ))
                   (((x (k + 2) : ℚ) : ℝ) * ((y (l + 2) : ℚ) : ℝ))) := by
        refine lt_min (lt_min ?_ ?_) (lt_min ?_ ?_)
        · exact_mod_cast h11
        · exact_mod_cast h12
        · exact_mod_cast h21
        · exact_mod_cast h22
      exact hmin_gt.trans_le hmin_le
    · have hmax_ge := mul_le_max_corners ((x k : ℚ) : ℝ) ((x (k + 2) : ℚ) : ℝ)
        ((y l : ℚ) : ℝ) ((y (l + 2) : ℚ) : ℝ) xr yr hxr1 hxr2 hyr1 hyr2
      have hmax_lt : max (max (((x k : ℚ) : ℝ) * ((y l : ℚ) : ℝ))
                              (((x k : ℚ) : ℝ) * ((y (l + 2) : ℚ) : ℝ)))
                         (max (((x (k + 2) : ℚ) : ℝ) * ((y l : ℚ) : ℝ))
                              (((x (k + 2) : ℚ) : ℝ) * ((y (l + 2) : ℚ) : ℝ))) <
                    ((qR : ℚ) : ℝ) := by
        refine max_lt (max_lt ?_ ?_) (max_lt ?_ ?_)
        · exact_mod_cast h11'
        · exact_mod_cast h12'
        · exact_mod_cast h21'
        · exact_mod_cast h22'
      exact hmax_ge.trans_lt hmax_lt
  rcases hcase with hA | hB_case
  · -- Case A: all corners < q. MulCond (p, q) holds.
    have hA11 := hA true true
    have hA12 := hA true false
    have hA21 := hA false true
    have hA22 := hA false false
    simp only at hA11 hA12 hA21 hA22
    have hmulcond_pq : MulCond (p, q) ((x k, x (k + 2)), (y l, y (l + 2))) :=
      hderive_cond p q hsub_corner_11.1 hsub_corner_12.1 hsub_corner_21.1
        hsub_corner_22.1 hA11 hA12 hA21 hA22
    apply le_sup_of_le_left
    unfold mulFun
    have hle := SigmaCompleteLattice.le_σiSup
      (fun (rs : RealGen × RealGen) =>
        if MulCond (p, q) rs
        then SigmaFrame.Tensor.tmul (gen rs.1.1 rs.1.2) (gen rs.2.1 rs.2.2)
        else ⊥) ((x k, x (k + 2)), (y l, y (l + 2)))
    calc SigmaFrame.Tensor.tmul (gen (x k) (x (k + 2))) (gen (y l) (y (l + 2)))
        = (if MulCond (p, q) ((x k, x (k + 2)), (y l, y (l + 2)))
            then SigmaFrame.Tensor.tmul
              (gen (x k) (x (k + 2))) (gen (y l) (y (l + 2)))
            else ⊥) := (if_pos hmulcond_pq).symm
      _ ≤ _ := hle
  · -- Case B: all corners > r. MulCond (r, s) holds.
    have hB11 := hB_case true true
    have hB12 := hB_case true false
    have hB21 := hB_case false true
    have hB22 := hB_case false false
    simp only at hB11 hB12 hB21 hB22
    have hmulcond_rs : MulCond (r, s) ((x k, x (k + 2)), (y l, y (l + 2))) :=
      hderive_cond r s hB11 hB12 hB21 hB22 hsub_corner_11.2 hsub_corner_12.2
        hsub_corner_21.2 hsub_corner_22.2
    apply le_sup_of_le_right
    unfold mulFun
    have hle := SigmaCompleteLattice.le_σiSup
      (fun (rs : RealGen × RealGen) =>
        if MulCond (r, s) rs
        then SigmaFrame.Tensor.tmul (gen rs.1.1 rs.1.2) (gen rs.2.1 rs.2.2)
        else ⊥) ((x k, x (k + 2)), (y l, y (l + 2)))
    calc SigmaFrame.Tensor.tmul (gen (x k) (x (k + 2))) (gen (y l) (y (l + 2)))
        = (if MulCond (r, s) ((x k, x (k + 2)), (y l, y (l + 2)))
            then SigmaFrame.Tensor.tmul
              (gen (x k) (x (k + 2))) (gen (y l) (y (l + 2)))
            else ⊥) := (if_pos hmulcond_rs).symm
      _ ≤ _ := hle

/-! ### R2 for `mulFun` (overlap-union relation) -/

private theorem mulFun_R2 (p q r s : ℚ) (h₁ : p ≤ r) (h₂ : r < q) (h₃ : q ≤ s) :
    FreeσFrame.lift mulFun (formalInterval p q ⊔ formalInterval r s) =
      FreeσFrame.lift mulFun (formalInterval p s) := by
  classical
  rw [show formalInterval p q = FreeσFrame.unit (p, q) from rfl,
      show formalInterval r s = FreeσFrame.unit (r, s) from rfl,
      show formalInterval p s = FreeσFrame.unit (p, s) from rfl,
      SigmaFrameHom.map_sup, lift_mulFun_unit, lift_mulFun_unit, lift_mulFun_unit]
  apply le_antisymm
  · exact mulFun_sup_le_mulFun p q r s h₁ h₃
  · -- Hard direction.
    unfold mulFun
    apply SigmaCompleteLattice.σiSup_le
    intro rs
    by_cases hcond : MulCond (p, s) rs
    swap
    · simp [hcond]
    rw [if_pos hcond]
    -- Degenerate factors collapse to ⊥.
    by_cases hdeg1 : rs.1.2 ≤ rs.1.1
    · rw [gen_eq_bot_of_ge hdeg1, SigmaFrame.Tensor.tmul_def,
          SigmaFrameHom.map_bot, bot_inf_eq]; exact bot_le
    by_cases hdeg2 : rs.2.2 ≤ rs.2.1
    · rw [gen_eq_bot_of_ge hdeg2, SigmaFrame.Tensor.tmul_def (a := gen rs.1.1 rs.1.2),
          SigmaFrameHom.map_bot, inf_bot_eq]; exact bot_le
    push_neg at hdeg1 hdeg2
    exact mulFun_case_helper p q r s rs.1.1 rs.1.2 rs.2.1 rs.2.2 h₂ hcond hdeg1 hdeg2

/-! ### Density helper for classical-bridge direction

Given a real point `(x, y)` with `p < x*y < q`, we can find a rational
rectangle `[r, t] × [s, u]` containing `(x, y)` whose closed image lies
strictly inside `(p, q)`. Used by `toOpensProd_comp_mulHom` (classical
bridge, Q.3). -/

lemma exists_MulCond_rect_of_lt (p q : ℚ) (x y : ℝ)
    (hp : (p : ℝ) < x * y) (hq : x * y < (q : ℝ)) :
    ∃ r t s u : ℚ, MulCond (p, q) ((r, t), (s, u)) ∧
      (r : ℝ) < x ∧ x < (t : ℝ) ∧ (s : ℝ) < y ∧ y < (u : ℝ) := by
  have hΔ : (0 : ℝ) < min (x * y - p) (q - x * y) :=
    lt_min (by linarith) (by linarith)
  set C : ℝ := |x| + |y| + 1 with hC_def
  have hC_pos : (0 : ℝ) < C := by
    have h1 : (0 : ℝ) ≤ |x| := abs_nonneg _
    have h2 : (0 : ℝ) ≤ |y| := abs_nonneg _
    linarith
  have hbound_pos : (0 : ℝ) < min 1 (min (x * y - p) (q - x * y) / C) :=
    lt_min (by norm_num) (div_pos hΔ hC_pos)
  obtain ⟨ε, hε_pos, hε_bound⟩ := exists_rat_btwn hbound_pos
  have hε_le_one : (ε : ℝ) ≤ 1 := hε_bound.le.trans (min_le_left _ _)
  have hε_mul_C : (ε : ℝ) * C < min (x * y - p) (q - x * y) := by
    have hε_div : (ε : ℝ) < min (x * y - p) (q - x * y) / C :=
      hε_bound.trans_le (min_le_right _ _)
    rw [lt_div_iff₀ hC_pos] at hε_div
    exact hε_div
  have hε_pos_ℝ : (0 : ℝ) < (ε : ℝ) := hε_pos
  obtain ⟨r, hr1, hr2⟩ := exists_rat_btwn (show x - (ε : ℝ) < x by linarith)
  obtain ⟨t, ht1, ht2⟩ := exists_rat_btwn (show x < x + (ε : ℝ) by linarith)
  obtain ⟨s, hs1, hs2⟩ := exists_rat_btwn (show y - (ε : ℝ) < y by linarith)
  obtain ⟨u, hu1, hu2⟩ := exists_rat_btwn (show y < y + (ε : ℝ) by linarith)
  refine ⟨r, t, s, u, ?_, hr2, ht1, hs2, hu1⟩
  -- Verify MulCond (p, q) ((r, t), (s, u)).
  intro x' y' hx1 hx2 hy1 hy2
  -- (x', y') in closed rect, so |x' - x| ≤ ε, |y' - y| ≤ ε.
  have hx'_close : |x' - x| ≤ (ε : ℝ) := by
    rw [abs_sub_le_iff]; refine ⟨?_, ?_⟩ <;> linarith
  have hy'_close : |y' - y| ≤ (ε : ℝ) := by
    rw [abs_sub_le_iff]; refine ⟨?_, ?_⟩ <;> linarith
  -- Bound |x' * y' - x * y| ≤ ε * C via:
  -- x'y' - xy = x(y' - y) + y(x' - x) + (x' - x)(y' - y)
  have habs_xy : |x' * y' - x * y| ≤ (ε : ℝ) * C := by
    have hid : x' * y' - x * y = x * (y' - y) + y * (x' - x) + (x' - x) * (y' - y) := by
      ring
    calc |x' * y' - x * y|
        = |x * (y' - y) + y * (x' - x) + (x' - x) * (y' - y)| := by rw [hid]
      _ ≤ |x * (y' - y) + y * (x' - x)| + |(x' - x) * (y' - y)| := abs_add_le _ _
      _ ≤ |x * (y' - y)| + |y * (x' - x)| + |(x' - x) * (y' - y)| := by
          have := abs_add_le (x * (y' - y)) (y * (x' - x)); linarith
      _ = |x| * |y' - y| + |y| * |x' - x| + |x' - x| * |y' - y| := by
          rw [abs_mul, abs_mul, abs_mul]
      _ ≤ |x| * (ε : ℝ) + |y| * (ε : ℝ) + (ε : ℝ) * (ε : ℝ) := by
          gcongr
      _ = (ε : ℝ) * (|x| + |y| + (ε : ℝ)) := by ring
      _ ≤ (ε : ℝ) * C := by
          have : |x| + |y| + (ε : ℝ) ≤ C := by rw [hC_def]; linarith
          exact mul_le_mul_of_nonneg_left this hε_pos_ℝ.le
  -- Now x' * y' ∈ (xy - ε*C, xy + ε*C) ⊆ (p, q).
  refine ⟨?_, ?_⟩
  · -- p < x' * y'
    have hlb : x * y - (ε : ℝ) * C ≤ x' * y' := by
      have h1 : -((ε : ℝ) * C) ≤ x' * y' - x * y := by
        have h2 := neg_abs_le (x' * y' - x * y)
        linarith
      linarith
    have hε_lb : (ε : ℝ) * C < x * y - (p : ℝ) := hε_mul_C.trans_le (min_le_left _ _)
    linarith
  · -- x' * y' < q
    have hub : x' * y' ≤ x * y + (ε : ℝ) * C := by
      have h1 : x' * y' - x * y ≤ (ε : ℝ) * C := (le_abs_self _).trans habs_xy
      linarith
    have hε_ub : (ε : ℝ) * C < (q : ℝ) - x * y := hε_mul_C.trans_le (min_le_right _ _)
    linarith

/-! ### Assembling `mulFun_respects` and defining `Reals.mulHom` -/

/-- `mulFun` respects all four Banaschewski–Mulvey relations. -/
theorem mulFun_respects {x y : FreeσFrame RealGen} (h : Reals.relation x y) :
    FreeσFrame.lift mulFun x = FreeσFrame.lift mulFun y := by
  cases h with
  | R1 p q r s => exact mulFun_R1 p q r s
  | R2 p q r s h₁ h₂ h₃ => exact mulFun_R2 p q r s h₁ h₂ h₃
  | R3 p q => exact mulFun_R3 p q
  | R4 => exact mulFun_R4

/-- Pointfree multiplication on 𝔏(ℝ) as a σ-frame hom: `mulHom` sends each
rational-interval generator `gen p q` to the σiSup of `gen r t ⊗' gen s u`
over rectangles `(r, t) × (s, u)` contained in the preimage `*⁻¹((p, q))`.
Classically this is the preimage hom of `* : ℝ × ℝ → ℝ`.

The arithmetic operation on continuous real-valued functions is `Reals.C.mul`
(defined in `Reals.MulOps`); `mulHom` is the underlying structural map and is
rarely called directly. -/
noncomputable def mulHom : Reals →σ Reals ⊗σ Reals :=
  Reals.lift mulFun mulFun_respects

@[simp] theorem mulHom_gen (p q : ℚ) :
    mulHom (gen p q) = mulFun (p, q) :=
  Reals.lift_gen mulFun mulFun_respects p q

end Reals
