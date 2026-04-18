/-
Copyright (c) 2026 LocaleLean contributors. All rights reserved.
Released under Apache 2.0 license.
-/
import LocaleLean.Reals.Mul
import LocaleLean.Reals.AddOps

/-!
# Operations on pointfree multiplication: classical bridge

**Q.3 of the binary-multiplication arc.** Validates `Reals.mulHom` against the
classical preimage of `* : ℝ × ℝ → ℝ`, mirroring the addition story from
`Reals.AddOps` but for multiplication. Commutativity, identity, and `C.mul`
land in Q.4.

## Main definitions

* `Reals.continuousMul` — `* : ℝ × ℝ → ℝ` as a `ContinuousMap`.
* `Reals.mulOpens` — preimage hom `Opens ℝ →σ Opens (ℝ × ℝ)` of classical `*`.
* `Reals.mulClassical` — classical preimage hom `Reals →σ Opens (ℝ × ℝ)`.

## Main results

* `Reals.toOpensProd_comp_mulHom : toOpensProd.comp mulHom = mulClassical` —
  the pointfree `mulHom` spatializes to the classical preimage hom.
-/

universe u

open TopologicalSpace SigmaFrame
open scoped SigmaFrame

namespace Reals

/-! ### Classical-bridge compatibility for multiplication -/

/-- Classical `* : ℝ × ℝ → ℝ` packaged as a `ContinuousMap`. -/
noncomputable def continuousMul : C(ℝ × ℝ, ℝ) :=
  ⟨fun p => p.1 * p.2, continuous_mul⟩

@[simp] theorem continuousMul_apply (xy : ℝ × ℝ) :
    continuousMul xy = xy.1 * xy.2 := rfl

/-- Preimage hom `Opens ℝ →σ Opens (ℝ × ℝ)` induced by classical multiplication. -/
noncomputable def mulOpens : Opens ℝ →σ Opens (ℝ × ℝ) :=
  SigmaFrameHom.ofFrameHom (Opens.comap continuousMul)

@[simp] theorem mulOpens_coe (U : Opens ℝ) :
    (mulOpens U : Set (ℝ × ℝ)) = continuousMul ⁻¹' (U : Set ℝ) := rfl

/-- Classical preimage hom `Reals →σ Opens (ℝ × ℝ)`: spatialize then pull back
along classical multiplication. Sends each generator `gen p q` to the open
hyperbolic tube `{(x, y) : p < x * y < q}`. -/
noncomputable def mulClassical : Reals →σ Opens (ℝ × ℝ) :=
  mulOpens.comp toOpens

theorem mulClassical_gen_coe (p q : ℚ) :
    (mulClassical (gen p q) : Set (ℝ × ℝ)) =
      {xy : ℝ × ℝ | (p : ℝ) < xy.1 * xy.2 ∧ xy.1 * xy.2 < (q : ℝ)} := by
  change (mulOpens (toOpens (gen p q)) : Set (ℝ × ℝ)) = _
  rw [toOpens_gen, mulOpens_coe]
  ext ⟨x, y⟩
  simp only [intervalOpens_coe, Set.mem_preimage, continuousMul_apply,
    Set.mem_Ioo, Set.mem_setOf_eq]

/-- Pushing `toOpensProd` through `mulFun`: a σ-frame hom preserves σiSup and
⊥, so the if-then-else structure is preserved. -/
theorem toOpensProd_mulFun (p q : ℚ) :
    toOpensProd (mulFun (p, q)) =
      SigmaCompleteLattice.σiSup (fun (rs : RealGen × RealGen) =>
        open Classical in
        if MulCond (p, q) rs
        then toOpensProd
          (SigmaFrame.Tensor.tmul (gen rs.1.1 rs.1.2) (gen rs.2.1 rs.2.2))
        else (⊥ : Opens (ℝ × ℝ))) := by
  classical
  unfold mulFun
  rw [SigmaFrameHom.map_σiSup]
  congr 1
  funext rs
  by_cases h : MulCond (p, q) rs
  · rw [if_pos h, if_pos h]
  · rw [if_neg h, if_neg h, SigmaFrameHom.map_bot]

/-- **Headline**: the pointfree `mulHom` spatializes to `mulClassical`. Proof
by extensionality on generators: on `gen p q` both sides are (classically) the
hyperbolic tube `{(x, y) : p < x*y < q}`, the LHS via a σiSup of rectangles
satisfying `MulCond`, the RHS by direct preimage. -/
theorem toOpensProd_comp_mulHom : toOpensProd.comp mulHom = mulClassical := by
  classical
  apply hom_ext
  intro p q
  rw [SigmaFrameHom.comp_apply, mulHom_gen, toOpensProd_mulFun]
  apply Opens.ext
  rw [mulClassical_gen_coe]
  apply Set.eq_of_subset_of_subset
  · -- ⊆: rectangles with MulCond have closed image ⊆ (p, q); open ⊆ closed.
    intro ⟨x, y⟩ hmem
    obtain ⟨n, hmem_n⟩ := (Opens.mem_iSup (α := ℝ × ℝ)).mp hmem
    rcases hEnc : Encodable.decode (α := RealGen × RealGen) n with _ | rs
    · simp [hEnc] at hmem_n
    simp only [hEnc] at hmem_n
    by_cases hcond : MulCond (p, q) rs
    · rw [if_pos hcond] at hmem_n
      have hmem_rect : (x, y) ∈ (Set.Ioo ((rs.1.1 : ℚ) : ℝ) ((rs.1.2 : ℚ) : ℝ))
          ×ˢ (Set.Ioo ((rs.2.1 : ℚ) : ℝ) ((rs.2.2 : ℚ) : ℝ)) := by
        rw [← toOpensProd_tmul_gen_coe]; exact hmem_n
      obtain ⟨⟨hr_lt, hx_lt⟩, ⟨hs_lt, hy_lt⟩⟩ := hmem_rect
      exact hcond x y hr_lt.le hx_lt.le hs_lt.le hy_lt.le
    · rw [if_neg hcond] at hmem_n
      exact absurd hmem_n (Set.notMem_empty _)
  · -- ⊇: density via `exists_MulCond_rect_of_lt`.
    intro ⟨x, y⟩ hxy
    obtain ⟨hp_lt, h_lt_q⟩ := hxy
    obtain ⟨r, t, s, u, hmul_cond, hr2, ht1, hs2, hu1⟩ :=
      exists_MulCond_rect_of_lt p q x y hp_lt h_lt_q
    have hrect : (x, y) ∈
        (toOpensProd (SigmaFrame.Tensor.tmul (gen r t) (gen s u)) : Set (ℝ × ℝ)) := by
      rw [toOpensProd_tmul_gen_coe]
      exact ⟨⟨hr2, ht1⟩, ⟨hs2, hu1⟩⟩
    have hle := SigmaCompleteLattice.le_σiSup
      (fun (rs : RealGen × RealGen) =>
        if MulCond (p, q) rs
        then toOpensProd
          (SigmaFrame.Tensor.tmul (gen rs.1.1 rs.1.2) (gen rs.2.1 rs.2.2))
        else (⊥ : Opens (ℝ × ℝ))) ((r, t), (s, u))
    apply hle
    change (x, y) ∈ (if MulCond (p, q) ((r, t), (s, u))
      then toOpensProd (SigmaFrame.Tensor.tmul (gen r t) (gen s u))
      else (⊥ : Opens (ℝ × ℝ)) : Opens (ℝ × ℝ)).carrier
    rw [if_pos hmul_cond]
    exact hrect

/-! ### Commutativity: `swap ∘ mulHom = mulHom`

The σ-frame hom `swap : Reals ⊗σ Reals →σ Reals ⊗σ Reals` swaps factors.
Applied to `mulHom`, it reindexes the σiSup via `rs ↔ swap(rs)`, and
`MulCond` is symmetric under swap (multiplication commutes). -/

theorem swap_comp_mulHom :
    (SigmaFrame.Tensor.swap : Reals ⊗σ Reals →σ Reals ⊗σ Reals).comp mulHom =
      mulHom := by
  classical
  apply hom_ext
  intro p q
  simp only [SigmaFrameHom.comp_apply, mulHom_gen]
  unfold mulFun
  rw [SigmaFrameHom.map_σiSup]
  apply le_antisymm
  · apply SigmaCompleteLattice.σiSup_le
    intro rs
    by_cases hcond : MulCond (p, q) rs
    · rw [if_pos hcond, SigmaFrame.Tensor.swap_tmul]
      have hcond' : MulCond (p, q) (rs.2, rs.1) := hcond.swap
      have hle := SigmaCompleteLattice.le_σiSup
        (fun (r's : RealGen × RealGen) =>
          if MulCond (p, q) r's
          then SigmaFrame.Tensor.tmul (gen r's.1.1 r's.1.2) (gen r's.2.1 r's.2.2)
          else (⊥ : Reals ⊗σ Reals)) (rs.2, rs.1)
      calc SigmaFrame.Tensor.tmul (gen rs.2.1 rs.2.2) (gen rs.1.1 rs.1.2)
          = (if MulCond (p, q) (rs.2, rs.1)
              then SigmaFrame.Tensor.tmul (gen (rs.2, rs.1).1.1 (rs.2, rs.1).1.2)
                (gen (rs.2, rs.1).2.1 (rs.2, rs.1).2.2)
              else (⊥ : Reals ⊗σ Reals)) := (if_pos hcond').symm
        _ ≤ _ := hle
    · rw [if_neg hcond, SigmaFrameHom.map_bot]; exact bot_le
  · apply SigmaCompleteLattice.σiSup_le
    intro r's
    by_cases hcond' : MulCond (p, q) r's
    · rw [if_pos hcond']
      have hcond : MulCond (p, q) (r's.2, r's.1) := hcond'.swap
      have hle := SigmaCompleteLattice.le_σiSup
        (fun (rs : RealGen × RealGen) =>
          (SigmaFrame.Tensor.swap : Reals ⊗σ Reals →σ Reals ⊗σ Reals)
            (if MulCond (p, q) rs
              then SigmaFrame.Tensor.tmul (gen rs.1.1 rs.1.2) (gen rs.2.1 rs.2.2)
              else (⊥ : Reals ⊗σ Reals)))
        (r's.2, r's.1)
      calc SigmaFrame.Tensor.tmul (gen r's.1.1 r's.1.2) (gen r's.2.1 r's.2.2)
          = SigmaFrame.Tensor.swap
              (SigmaFrame.Tensor.tmul (gen r's.2.1 r's.2.2) (gen r's.1.1 r's.1.2)) := by
            rw [SigmaFrame.Tensor.swap_tmul]
        _ = (SigmaFrame.Tensor.swap : Reals ⊗σ Reals →σ Reals ⊗σ Reals)
              (if MulCond (p, q) (r's.2, r's.1)
                then SigmaFrame.Tensor.tmul (gen (r's.2, r's.1).1.1 (r's.2, r's.1).1.2)
                  (gen (r's.2, r's.1).2.1 (r's.2, r's.1).2.2)
                else (⊥ : Reals ⊗σ Reals)) := by rw [if_pos hcond]
        _ ≤ _ := hle
    · rw [if_neg hcond']; exact bot_le

/-! ### Binary multiplication on pointfree continuous real-valued functions -/

namespace C

variable {X : Type u} [SigmaFrame X]

/-- Binary multiplication on continuous real-valued functions:
`C.mul f g := (Tensor.lift f g).comp mulHom`. Classically `x ↦ f(x) * g(x)`. -/
noncomputable def mul (f g : C X) : C X :=
  (SigmaFrame.Tensor.lift f g).comp Reals.mulHom

/-- Computation on a generator: `C.mul f g (gen p q)` expands to a σiSup over
rectangles satisfying `MulCond (p, q)`. -/
theorem mul_apply_gen (f g : C X) (p q : ℚ) :
    C.mul f g (gen p q) =
      SigmaCompleteLattice.σiSup (fun (rs : RealGen × RealGen) =>
        open Classical in
        if MulCond (p, q) rs
        then f (gen rs.1.1 rs.1.2) ⊓ g (gen rs.2.1 rs.2.2)
        else (⊥ : X)) := by
  classical
  change (SigmaFrame.Tensor.lift f g).comp Reals.mulHom (gen p q) = _
  rw [SigmaFrameHom.comp_apply, mulHom_gen]
  unfold mulFun
  rw [SigmaFrameHom.map_σiSup]
  congr 1
  funext rs
  by_cases hcond : MulCond (p, q) rs
  · rw [if_pos hcond, if_pos hcond, SigmaFrame.Tensor.lift_tmul]
  · rw [if_neg hcond, if_neg hcond, SigmaFrameHom.map_bot]

/-- **Commutativity** of `C.mul`: `C.mul f g = C.mul g f`, via
`lift_comp_swap` and `swap_comp_mulHom`. -/
theorem mul_comm (f g : C X) : C.mul f g = C.mul g f := by
  change (SigmaFrame.Tensor.lift f g).comp Reals.mulHom =
    (SigmaFrame.Tensor.lift g f).comp Reals.mulHom
  rw [← SigmaFrame.Tensor.lift_comp_swap f g, SigmaFrameHom.comp_assoc,
      swap_comp_mulHom]

/-- `C.mul` commutes with post-composition by any σ-frame hom. -/
theorem comp_mul {X Y : Type*} [SigmaFrame X] [SigmaFrame Y]
    (h : X →σ Y) (f g : C X) :
    h.comp (C.mul f g) = C.mul (h.comp f) (h.comp g) := by
  change h.comp ((SigmaFrame.Tensor.lift f g).comp Reals.mulHom) =
    (SigmaFrame.Tensor.lift (h.comp f) (h.comp g)).comp Reals.mulHom
  rw [← SigmaFrameHom.comp_assoc, SigmaFrame.Tensor.comp_lift]

/-- **Constants multiply**: `C.mul (ofReal x) (ofReal y) = ofReal (x * y)`. -/
theorem mul_ofReal_ofReal (x y : ℝ) :
    C.mul (ofReal x : C X) (ofReal y) = (ofReal (x * y) : C X) := by
  classical
  apply Reals.hom_ext
  intro p q
  rw [C.mul_apply_gen]
  by_cases hpq : (p : ℝ) < x * y ∧ x * y < (q : ℝ)
  · -- Positive: RHS = ⊤. Find rectangle with MulCond + (x, y) inside.
    rw [ofReal_gen_of_mem _ _ _ hpq]
    obtain ⟨hp_lt, h_lt_q⟩ := hpq
    obtain ⟨r, t, s, u, hmul_cond, hr2, ht1, hs2, hu1⟩ :=
      exists_MulCond_rect_of_lt p q x y hp_lt h_lt_q
    -- The term at ((r, t), (s, u)) is ⊤ ⊓ ⊤ = ⊤.
    have hterm_top : (ofReal x : C X) (gen r t) ⊓ (ofReal y : C X) (gen s u) = ⊤ := by
      rw [ofReal_gen_of_mem x r t ⟨hr2, ht1⟩,
          ofReal_gen_of_mem y s u ⟨hs2, hu1⟩, inf_top_eq]
    refine le_antisymm le_top ?_
    have hle := SigmaCompleteLattice.le_σiSup
      (fun (rs : RealGen × RealGen) =>
        if MulCond (p, q) rs
        then (ofReal x : C X) (gen rs.1.1 rs.1.2) ⊓ (ofReal y) (gen rs.2.1 rs.2.2)
        else (⊥ : X)) ((r, t), (s, u))
    calc (⊤ : X) = (ofReal x : C X) (gen r t) ⊓ (ofReal y) (gen s u) := hterm_top.symm
      _ = (if MulCond (p, q) ((r, t), (s, u))
            then (ofReal x : C X) (gen ((r, t), (s, u)).1.1 ((r, t), (s, u)).1.2) ⊓
              (ofReal y) (gen ((r, t), (s, u)).2.1 ((r, t), (s, u)).2.2)
            else (⊥ : X)) := (if_pos hmul_cond).symm
      _ ≤ _ := hle
  · -- Negative: RHS = ⊥. Show each term in σiSup is ⊥.
    rw [ofReal_gen_of_not_mem _ _ _ hpq]
    refine le_antisymm ?_ bot_le
    apply SigmaCompleteLattice.σiSup_le
    intro rs
    by_cases hcond : MulCond (p, q) rs
    · rw [if_pos hcond]
      by_cases h1 : ((rs.1.1 : ℚ) : ℝ) < x ∧ x < ((rs.1.2 : ℚ) : ℝ)
      · by_cases h2 : ((rs.2.1 : ℚ) : ℝ) < y ∧ y < ((rs.2.2 : ℚ) : ℝ)
        · -- Both in rects: MulCond at (x, y) gives p < x*y < q, contradicting hpq.
          exfalso; apply hpq
          exact hcond x y h1.1.le h1.2.le h2.1.le h2.2.le
        · rw [ofReal_gen_of_not_mem y rs.2.1 rs.2.2 h2, inf_bot_eq]
      · rw [ofReal_gen_of_not_mem x rs.1.1 rs.1.2 h1, bot_inf_eq]
    · rw [if_neg hcond]

/-- **PointOfReal bridge for multiplication**: if `pt : Point X` classically
evaluates `f` to `a` and `g` to `b`, then it evaluates `C.mul f g` to `a * b`. -/
theorem mul_of_pointOfReal {pt : Point X} {f g : C X} {a b : ℝ}
    (hf : pt.comp f = pointOfReal a) (hg : pt.comp g = pointOfReal b) :
    pt.comp (C.mul f g) = pointOfReal (a * b) := by
  calc pt.comp (C.mul f g)
      = C.mul (pt.comp f) (pt.comp g) := C.comp_mul pt f g
    _ = C.mul (pointOfReal a) (pointOfReal b) := by rw [hf, hg]
    _ = C.mul (ofReal a : C Prop) (ofReal b) := by
        rw [ofReal_Prop_eq_pointOfReal, ofReal_Prop_eq_pointOfReal]
    _ = (ofReal (a * b) : C Prop) := mul_ofReal_ofReal a b
    _ = pointOfReal (a * b) := ofReal_Prop_eq_pointOfReal _

/-! ### Identity: `C.mul f (ofReal 1) = f`

For any continuous `f`, multiplying by the constant `1` is the identity.

**Forward `≤`**: each rectangle `rs` with `MulCond (p, q) rs` + `1 ∈ (s, u)`
forces `[r, t] ⊆ (p, q)` (evaluate at y = 1), hence `f (gen r t) ≤ f (gen p q)`.

**Backward `≥`**: by R3, `f (gen p q) = σiSup_{(r, t) interp of (p, q)} f (gen r t)`.
For each interpolant, construct `(s, u)` near 1 small enough that
`MulCond (p, q) ((r, t), (s, u))` holds. -/

theorem mul_ofReal_one (f : C X) : C.mul f (ofReal 1) = f := by
  classical
  apply Reals.hom_ext
  intro p q
  rw [C.mul_apply_gen]
  apply le_antisymm
  · -- LHS ≤ f (gen p q): each σiSup term is ≤ f (gen p q).
    apply SigmaCompleteLattice.σiSup_le
    intro rs
    by_cases hcond : MulCond (p, q) rs
    · rw [if_pos hcond]
      -- Degenerate rs.1 → f (gen rs.1.1 rs.1.2) = ⊥; trivially ≤.
      by_cases hdeg1 : rs.1.2 ≤ rs.1.1
      · rw [gen_eq_bot_of_ge hdeg1, SigmaFrameHom.map_bot, bot_inf_eq]
        exact bot_le
      push_neg at hdeg1
      have hdeg1_le : ((rs.1.1 : ℚ) : ℝ) ≤ ((rs.1.2 : ℚ) : ℝ) := by exact_mod_cast hdeg1.le
      by_cases h2 : ((rs.2.1 : ℚ) : ℝ) < 1 ∧ (1 : ℝ) < ((rs.2.2 : ℚ) : ℝ)
      · rw [ofReal_gen_of_mem 1 rs.2.1 rs.2.2 h2, inf_top_eq]
        -- MulCond at y = 1: `p < x < q` for all x ∈ [rs.1.1, rs.1.2].
        -- At corners x = rs.1.1, rs.1.2: `p < rs.1.1 ∧ rs.1.2 < q`.
        have hxr : (p : ℝ) < ((rs.1.1 : ℚ) : ℝ) := by
          have h := hcond ((rs.1.1 : ℚ) : ℝ) 1 le_rfl hdeg1_le h2.1.le h2.2.le
          rw [mul_one] at h; exact h.1
        have hxt : ((rs.1.2 : ℚ) : ℝ) < (q : ℝ) := by
          have h := hcond ((rs.1.2 : ℚ) : ℝ) 1 hdeg1_le le_rfl h2.1.le h2.2.le
          rw [mul_one] at h; exact h.2
        have hpr : p ≤ rs.1.1 := by exact_mod_cast hxr.le
        have htq : rs.1.2 ≤ q := by exact_mod_cast hxt.le
        exact SigmaFrameHomClass.monotone f (gen_le_gen hpr htq)
      · rw [ofReal_gen_of_not_mem 1 rs.2.1 rs.2.2 h2, inf_bot_eq]
        exact bot_le
    · rw [if_neg hcond]; exact bot_le
  · -- f (gen p q) ≤ LHS: use R3 to decompose f (gen p q), then for each
    -- interpolant (r, t), construct (s, u) near 1 s.t. MulCond (p, q) ((r, t), (s, u)).
    rw [gen_eq_σiSup_interp p q, SigmaFrameHom.map_σiSup]
    apply SigmaCompleteLattice.σiSup_le
    intro b
    by_cases hb : p < b.1 ∧ b.1 < b.2 ∧ b.2 < q
    · rw [if_pos hb]
      obtain ⟨hpb1, hb1b2, hb2q⟩ := hb
      -- Construct (s, u) close to 1 such that MulCond (p, q) ((b.1, b.2), (s, u)).
      -- Pick ε ∈ (0, min((b.1 - p)/B, (q - b.2)/B)) rational.
      set B : ℚ := max 1 (max |b.1| |b.2|) with hB_def
      have hB_pos : (0 : ℚ) < B :=
        lt_of_lt_of_le (by norm_num : (0 : ℚ) < 1) (by rw [hB_def]; exact le_max_left _ _)
      have hB_r : |b.1| ≤ B := by
        rw [hB_def]; exact (le_max_left _ _).trans (le_max_right _ _)
      have hB_t : |b.2| ≤ B := by
        rw [hB_def]; exact (le_max_right _ _).trans (le_max_right _ _)
      have h_rp : (0 : ℚ) < b.1 - p := sub_pos.mpr hpb1
      have h_qt : (0 : ℚ) < q - b.2 := sub_pos.mpr hb2q
      set ε : ℚ := min ((b.1 - p) / B / 2) ((q - b.2) / B / 2) with hε_def
      have hε_pos : (0 : ℚ) < ε := by
        rw [hε_def]
        exact lt_min (by positivity) (by positivity)
      have hε_bound1 : B * ε < b.1 - p := by
        rw [hε_def]
        have h : B * ((b.1 - p) / B / 2) < b.1 - p := by
          rw [show B * ((b.1 - p) / B / 2) = (b.1 - p) / 2 by field_simp]
          linarith
        calc B * min ((b.1 - p) / B / 2) ((q - b.2) / B / 2)
            ≤ B * ((b.1 - p) / B / 2) :=
              mul_le_mul_of_nonneg_left (min_le_left _ _) hB_pos.le
          _ < b.1 - p := h
      have hε_bound2 : B * ε < q - b.2 := by
        rw [hε_def]
        have h : B * ((q - b.2) / B / 2) < q - b.2 := by
          rw [show B * ((q - b.2) / B / 2) = (q - b.2) / 2 by field_simp]
          linarith
        calc B * min ((b.1 - p) / B / 2) ((q - b.2) / B / 2)
            ≤ B * ((q - b.2) / B / 2) :=
              mul_le_mul_of_nonneg_left (min_le_right _ _) hB_pos.le
          _ < q - b.2 := h
      set s : ℚ := 1 - ε with hs_def
      set u : ℚ := 1 + ε with hu_def
      have hs_lt : s < 1 := by rw [hs_def]; linarith
      have hu_gt : (1 : ℚ) < u := by rw [hu_def]; linarith
      -- Verify MulCond (p, q) ((b.1, b.2), (s, u)).
      have hcond : MulCond (p, q) ((b.1, b.2), (s, u)) := by
        intro x y hx1 hx2 hy1 hy2
        have hs_lt_ℝ : ((s : ℚ) : ℝ) ≤ y := hy1
        have hy_le_u_ℝ : y ≤ ((u : ℚ) : ℝ) := hy2
        -- |y - 1| ≤ ε.
        have hy_close : |y - 1| ≤ ((ε : ℚ) : ℝ) := by
          rw [abs_sub_le_iff]
          refine ⟨?_, ?_⟩
          · have : ((u : ℚ) : ℝ) = 1 + ((ε : ℚ) : ℝ) := by rw [hu_def]; push_cast; ring
            linarith
          · have : ((s : ℚ) : ℝ) = 1 - ((ε : ℚ) : ℝ) := by rw [hs_def]; push_cast; ring
            linarith
        -- |x| ≤ B via x ∈ [b.1, b.2] and hB bounds.
        have hB_nonneg : (0 : ℚ) ≤ B := hB_pos.le
        have hx_abs : |x| ≤ ((B : ℚ) : ℝ) := by
          rw [abs_le]
          have hBabsb1 : ((|b.1| : ℚ) : ℝ) ≤ ((B : ℚ) : ℝ) := by exact_mod_cast hB_r
          have hBabsb2 : ((|b.2| : ℚ) : ℝ) ≤ ((B : ℚ) : ℝ) := by exact_mod_cast hB_t
          refine ⟨?_, ?_⟩
          · have h1 : -((|b.1| : ℚ) : ℝ) ≤ ((b.1 : ℚ) : ℝ) := by
              have h := neg_abs_le (b.1 : ℚ); exact_mod_cast h
            linarith [hx1]
          · have h1 : ((b.2 : ℚ) : ℝ) ≤ ((|b.2| : ℚ) : ℝ) := by
              have h := le_abs_self (b.2 : ℚ); exact_mod_cast h
            linarith [hx2]
        -- |x*y - x| = |x| * |y - 1| ≤ B * ε.
        have hxy_x : |x * y - x| ≤ ((B : ℚ) : ℝ) * ((ε : ℚ) : ℝ) := by
          have : x * y - x = x * (y - 1) := by ring
          rw [this, abs_mul]
          exact mul_le_mul hx_abs hy_close (abs_nonneg _)
            (by exact_mod_cast hB_pos.le)
        -- Bounds: x ∈ [b.1, b.2], so x * y - x ∈ [-Bε, Bε], so x*y ∈ [b.1 - Bε, b.2 + Bε].
        have hxy_lb : ((b.1 : ℚ) : ℝ) - ((B : ℚ) : ℝ) * ((ε : ℚ) : ℝ) ≤ x * y := by
          have h1 : -(((B : ℚ) : ℝ) * ((ε : ℚ) : ℝ)) ≤ x * y - x := by
            have := neg_abs_le (x * y - x); linarith
          linarith [hx1]
        have hxy_ub : x * y ≤ ((b.2 : ℚ) : ℝ) + ((B : ℚ) : ℝ) * ((ε : ℚ) : ℝ) := by
          have h1 : x * y - x ≤ ((B : ℚ) : ℝ) * ((ε : ℚ) : ℝ) :=
            (le_abs_self _).trans hxy_x
          linarith [hx2]
        refine ⟨?_, ?_⟩
        · -- p < x * y via p + Bε < b.1 ≤ x*y + Bε, so p < x*y.
          have hBε_lt : ((B : ℚ) : ℝ) * ((ε : ℚ) : ℝ) < ((b.1 : ℚ) : ℝ) - ((p : ℚ) : ℝ) := by
            have := hε_bound1
            have : ((B * ε : ℚ) : ℝ) < ((b.1 - p : ℚ) : ℝ) := by exact_mod_cast this
            push_cast at this; exact this
          linarith
        · -- x*y < q via x*y ≤ b.2 + Bε < q.
          have hBε_lt : ((B : ℚ) : ℝ) * ((ε : ℚ) : ℝ) < ((q : ℚ) : ℝ) - ((b.2 : ℚ) : ℝ) := by
            have := hε_bound2
            have : ((B * ε : ℚ) : ℝ) < ((q - b.2 : ℚ) : ℝ) := by exact_mod_cast this
            push_cast at this; exact this
          linarith
      have h1_mem : ((s : ℚ) : ℝ) < (1 : ℝ) ∧ (1 : ℝ) < ((u : ℚ) : ℝ) := by
        refine ⟨?_, ?_⟩
        · exact_mod_cast hs_lt
        · exact_mod_cast hu_gt
      -- Now: f (gen b.1 b.2) ≤ σiSup at index ((b.1, b.2), (s, u)).
      change f (gen b.1 b.2) ≤ _
      have hle := SigmaCompleteLattice.le_σiSup
        (fun (rs : RealGen × RealGen) =>
          if MulCond (p, q) rs
          then f (gen rs.1.1 rs.1.2) ⊓ (ofReal (1 : ℝ) : C X) (gen rs.2.1 rs.2.2)
          else (⊥ : X)) ((b.1, b.2), (s, u))
      calc f (gen b.1 b.2)
          = f (gen b.1 b.2) ⊓ ⊤ := (inf_top_eq _).symm
        _ = f (gen b.1 b.2) ⊓ (ofReal (1 : ℝ) : C X) (gen s u) := by
            rw [ofReal_gen_of_mem 1 s u h1_mem]
        _ = (if MulCond (p, q) ((b.1, b.2), (s, u))
              then f (gen b.1 b.2) ⊓ (ofReal (1 : ℝ) : C X) (gen s u)
              else (⊥ : X)) := (if_pos hcond).symm
        _ ≤ _ := hle
    · rw [if_neg hb, SigmaFrameHom.map_bot]; exact bot_le

/-! ### Mathlib-friendly instances for multiplication on `C X` -/

noncomputable instance : One (C X) := ⟨ofReal 1⟩
noncomputable instance : Mul (C X) := ⟨C.mul⟩

theorem one_def : (1 : C X) = ofReal 1 := rfl
theorem mul_def (f g : C X) : f * g = C.mul f g := rfl

@[simp] theorem ofReal_one_eq_one : (ofReal 1 : C X) = 1 := rfl

@[simp] theorem mul_one' (f : C X) : f * 1 = f := mul_ofReal_one f

@[simp] theorem one_mul' (f : C X) : (1 : C X) * f = f := by
  show C.mul 1 f = f
  rw [C.mul_comm]; exact mul_ofReal_one f

theorem mul_comm' (f g : C X) : f * g = g * f := C.mul_comm f g

@[simp] theorem ofReal_mul (x y : ℝ) :
    (ofReal (x * y) : C X) = ofReal x * ofReal y :=
  (mul_ofReal_ofReal x y).symm

/-! ### `f * 0 = 0` pointfreely

Parallel to `C.add_neg_eq_ofReal_zero` (the "no ghost" result for additive
inverses), multiplication by zero also collapses exactly pointfreely. The
argument:

- For `p < 0 < q`: `ofReal 0 (gen p q) = ⊤`. We show LHS = ⊤ by covering
  every bounded rectangle in `Reals` via sub-rectangles `(r, t) × (-ε, ε)`
  with `ε` small. Each such sub-rectangle has `MulCond (p, q)` (corners close
  to 0) AND contains `0 ∈ (s, u)`, so `(ofReal 0)(gen s u) = ⊤`.
- For `¬(p < 0 < q)`: any rs with `s < 0 < u` forced by `MulCond (p, q)` at
  `y = 0` would require `p < 0 < q`, contradicting. So σiSup collapses.

**Slogan (mirroring `f + (-f) = 0`):** multiplication's preimage `*⁻¹((p, q))`
for `0 ∈ (p, q)` contains the entire x-axis, and rational rectangles near
the x-axis (with small y-width) cover it cofinally. -/

theorem mul_ofReal_zero (f : C X) : C.mul f (ofReal 0) = (ofReal 0 : C X) := by
  classical
  apply Reals.hom_ext
  intro p q
  rw [C.mul_apply_gen]
  by_cases hpq : (p : ℝ) < 0 ∧ (0 : ℝ) < (q : ℝ)
  · -- p < 0 < q: RHS = ⊤. Show LHS = ⊤ via cofinal coverage.
    rw [ofReal_gen_of_mem 0 p q hpq]
    obtain ⟨hp_neg, hq_pos⟩ := hpq
    refine le_antisymm le_top ?_
    -- Use basis decomposition: ⊤ : X = f ⊤ = f (σiSup gens) = σiSup f(gens).
    rw [show (⊤ : X) = f (⊤ : Reals) from (SigmaFrameHom.map_top f).symm,
        show (⊤ : Reals) = SigmaCompleteLattice.σiSup
          (fun b : RealGen => gen b.1 b.2) from by rw [top_eq_σiSup_gen]; rfl,
        SigmaFrameHom.map_σiSup]
    apply SigmaCompleteLattice.σiSup_le
    intro b
    -- f (gen b.1 b.2): want ≤ σiSup over rs (cond + 0 ∈ (s, u)) of f (gen r t) ⊓ ⊤.
    -- Pick rs = ((b.1, b.2), (s, u)) with s, u near 0.
    by_cases hdeg : b.2 ≤ b.1
    · rw [gen_eq_bot_of_ge hdeg, SigmaFrameHom.map_bot]; exact bot_le
    push_neg at hdeg
    -- B bounds |b.1|, |b.2|. B ≥ 1.
    set B : ℚ := max 1 (max |b.1| |b.2|) with hB_def
    have hB_pos : (0 : ℚ) < B :=
      lt_of_lt_of_le (by norm_num : (0 : ℚ) < 1) (by rw [hB_def]; exact le_max_left _ _)
    have hB_ge_one : (1 : ℚ) ≤ B := by rw [hB_def]; exact le_max_left _ _
    have hB_b1 : |b.1| ≤ B := by
      rw [hB_def]; exact (le_max_left _ _).trans (le_max_right _ _)
    have hB_b2 : |b.2| ≤ B := by
      rw [hB_def]; exact (le_max_right _ _).trans (le_max_right _ _)
    -- Rational positives -p, q.
    have hp_neg_ℚ : p < 0 := by exact_mod_cast hp_neg
    have hq_pos_ℚ : (0 : ℚ) < q := by exact_mod_cast hq_pos
    set δ : ℚ := min (-p) q with hδ_def
    have hδ_pos : (0 : ℚ) < δ := by rw [hδ_def]; exact lt_min (by linarith) hq_pos_ℚ
    -- Pick ε < δ / B / 2, rational positive.
    set ε : ℚ := δ / B / 2 with hε_def
    have hε_pos : (0 : ℚ) < ε := by rw [hε_def]; positivity
    have hε_mul_B : B * ε < δ := by
      rw [hε_def, show B * (δ / B / 2) = δ / 2 by field_simp]
      linarith
    have hε_mul_B_lt_neg_p : B * ε < -p := hε_mul_B.trans_le (by rw [hδ_def]; exact min_le_left _ _)
    have hε_mul_B_lt_q : B * ε < q := hε_mul_B.trans_le (by rw [hδ_def]; exact min_le_right _ _)
    set s : ℚ := -ε with hs_def
    set u : ℚ := ε with hu_def
    have hs_neg : s < 0 := by rw [hs_def]; linarith
    have hu_pos : (0 : ℚ) < u := by rw [hu_def]; exact hε_pos
    -- Verify MulCond (p, q) ((b.1, b.2), (s, u)).
    have hmul_cond : MulCond (p, q) ((b.1, b.2), (s, u)) := by
      intro x y hx1 hx2 hy1 hy2
      have hy_abs : |y| ≤ ((ε : ℚ) : ℝ) := by
        rw [abs_le]
        refine ⟨?_, ?_⟩
        · have : ((s : ℚ) : ℝ) = -((ε : ℚ) : ℝ) := by rw [hs_def]; push_cast; ring
          linarith
        · have : ((u : ℚ) : ℝ) = ((ε : ℚ) : ℝ) := by rw [hu_def]
          linarith
      have hx_abs : |x| ≤ ((B : ℚ) : ℝ) := by
        rw [abs_le]
        have hBabsb1 : ((|b.1| : ℚ) : ℝ) ≤ ((B : ℚ) : ℝ) := by exact_mod_cast hB_b1
        have hBabsb2 : ((|b.2| : ℚ) : ℝ) ≤ ((B : ℚ) : ℝ) := by exact_mod_cast hB_b2
        refine ⟨?_, ?_⟩
        · have h1 : -((|b.1| : ℚ) : ℝ) ≤ ((b.1 : ℚ) : ℝ) := by
            have h := neg_abs_le (b.1 : ℚ); exact_mod_cast h
          linarith [hx1]
        · have h1 : ((b.2 : ℚ) : ℝ) ≤ ((|b.2| : ℚ) : ℝ) := by
            have h := le_abs_self (b.2 : ℚ); exact_mod_cast h
          linarith [hx2]
      have hxy_abs : |x * y| ≤ ((B : ℚ) : ℝ) * ((ε : ℚ) : ℝ) := by
        rw [abs_mul]; exact mul_le_mul hx_abs hy_abs (abs_nonneg _)
          (by exact_mod_cast hB_pos.le)
      have hBε_lt_neg_p : ((B : ℚ) : ℝ) * ((ε : ℚ) : ℝ) < -((p : ℚ) : ℝ) := by
        have : ((B * ε : ℚ) : ℝ) < ((-p : ℚ) : ℝ) := by exact_mod_cast hε_mul_B_lt_neg_p
        push_cast at this; linarith
      have hBε_lt_q : ((B : ℚ) : ℝ) * ((ε : ℚ) : ℝ) < ((q : ℚ) : ℝ) := by
        exact_mod_cast hε_mul_B_lt_q
      refine ⟨?_, ?_⟩
      · -- p < x*y: |x*y| < -p, so -(x*y) < -p, so p < x*y.
        have hxy_ge : -(((B : ℚ) : ℝ) * ((ε : ℚ) : ℝ)) ≤ x * y := by
          have := neg_abs_le (x * y); linarith
        linarith
      · -- x*y < q: |x*y| < q.
        have hxy_le : x * y ≤ ((B : ℚ) : ℝ) * ((ε : ℚ) : ℝ) :=
          (le_abs_self _).trans hxy_abs
        linarith
    have h0_mem : ((s : ℚ) : ℝ) < 0 ∧ (0 : ℝ) < ((u : ℚ) : ℝ) := by
      refine ⟨?_, ?_⟩
      · exact_mod_cast hs_neg
      · exact_mod_cast hu_pos
    -- f (gen b.1 b.2) ≤ σiSup at index ((b.1, b.2), (s, u)).
    change f (gen b.1 b.2) ≤ _
    have hle := SigmaCompleteLattice.le_σiSup
      (fun (rs : RealGen × RealGen) =>
        if MulCond (p, q) rs
        then f (gen rs.1.1 rs.1.2) ⊓ (ofReal (0 : ℝ) : C X) (gen rs.2.1 rs.2.2)
        else (⊥ : X)) ((b.1, b.2), (s, u))
    calc f (gen b.1 b.2)
        = f (gen b.1 b.2) ⊓ ⊤ := (inf_top_eq _).symm
      _ = f (gen b.1 b.2) ⊓ (ofReal (0 : ℝ) : C X) (gen s u) := by
          rw [ofReal_gen_of_mem 0 s u h0_mem]
      _ = (if MulCond (p, q) ((b.1, b.2), (s, u))
            then f (gen b.1 b.2) ⊓ (ofReal (0 : ℝ) : C X) (gen s u)
            else (⊥ : X)) := (if_pos hmul_cond).symm
      _ ≤ _ := hle
  · -- ¬(p < 0 < q): RHS = ⊥. Each σiSup term forces MulCond ⇒ 0 ∈ (s, u) ⇒ p < 0 < q.
    rw [ofReal_gen_of_not_mem 0 p q hpq]
    refine le_antisymm ?_ bot_le
    apply SigmaCompleteLattice.σiSup_le
    intro rs
    by_cases hcond : MulCond (p, q) rs
    · rw [if_pos hcond]
      -- Degenerate rs.1 → f (gen) = ⊥.
      by_cases hdeg1 : rs.1.2 ≤ rs.1.1
      · rw [gen_eq_bot_of_ge hdeg1, SigmaFrameHom.map_bot, bot_inf_eq]
      push_neg at hdeg1
      by_cases h2 : ((rs.2.1 : ℚ) : ℝ) < 0 ∧ (0 : ℝ) < ((rs.2.2 : ℚ) : ℝ)
      · -- 0 ∈ (s, u): MulCond at (rs.1.1, 0) gives p < 0 < q, contradicting hpq.
        exfalso; apply hpq
        have h := hcond (rs.1.1 : ℝ) 0 le_rfl (by exact_mod_cast hdeg1.le)
          h2.1.le h2.2.le
        rw [mul_zero] at h; exact h
      · rw [ofReal_gen_of_not_mem 0 rs.2.1 rs.2.2 h2, inf_bot_eq]
    · rw [if_neg hcond]

/-- `0 * f = 0` via commutativity and `mul_ofReal_zero`. -/
theorem zero_mul' (f : C X) : ((0 : C X)) * f = 0 := by
  show C.mul 0 f = 0
  rw [C.mul_comm]
  exact mul_ofReal_zero f

/-- `f * 0 = 0` in notation. -/
@[simp] theorem mul_zero' (f : C X) : f * (0 : C X) = 0 := mul_ofReal_zero f

/-- `MulZeroClass` instance: `0 * f = 0 ∧ f * 0 = 0`. -/
noncomputable instance : MulZeroClass (C X) where
  mul := C.mul
  zero := ofReal 0
  zero_mul := zero_mul'
  mul_zero := mul_zero'

/-! ### Q.5 — Distributivity

`C.mul f (C.add g h) = C.add (C.mul f g) (C.mul f h)`.

**Two directions, each via a different reorganization:**

- **`RHS ≤ LHS`** (`add_mul_le_mul_add`): For each RHS index `(PQ, r1s1, r2s2)`
  with all conditions, reorganize via `gen_inf_gen` (merging the two `f`-
  applications) + `add_apply_gen_ge_inf` (Minkowski-sum) into an LHS contrib at
  `((max r1 r2, min t1 t2), (s1+s2, u1+u2))`. `MulCond (p, q)` follows from
  decomposing `y ∈ closed Minkowski sum` as `y = y₁ + y₂`.

- **`LHS ≤ RHS`** (`mul_add_le_add_mul`): Sub-divide `rs.1 = (a, b)` into
  `N+2` overlapping doublets via `gen_chain_sup`. For each piece `[x_k, x_{k+2}]`
  of width `w`, the corner-product min `m_i_k` over `[x_k, x_{k+2}] × Y_i`
  decouples from the joint min `J_k` (over `[x_k, x_{k+2}] × Mink`) by at most
  `2B·w` where `B` bounds `|s_i|, |u_i|`. Pick `w = δ/(8B)` and `ε = δ/8` with
  `δ = min(J_full - p, q - K_full) > 0` so `m_i_k - ε < x*y_i` (MulCond) and
  `(m_1_k - ε) + (m_2_k - ε) > p` (AddCond). -/

/-- **Q.5 (easy direction)**: `C.add (C.mul f g) (C.mul f h) ≤ C.mul f (C.add g h)`,
applied to a generator. The full hom inequality version follows by extensionality
once both directions are in place. -/
theorem add_mul_le_mul_add (f g h : C X) (p q : ℚ) :
    C.add (C.mul f g) (C.mul f h) (gen p q) ≤
      C.mul f (C.add g h) (gen p q) := by
  classical
  rw [C.add_apply_gen]
  apply SigmaCompleteLattice.σiSup_le
  intro PQ
  by_cases hPQ : AddCond (p, q) PQ
  swap
  · rw [if_neg hPQ]; exact bot_le
  rw [if_pos hPQ, C.mul_apply_gen, C.mul_apply_gen]
  rw [SigmaCompleteLattice.σiSup_inf_eq]
  apply SigmaCompleteLattice.σiSup_le
  intro r1s1
  rw [SigmaCompleteLattice.inf_σiSup_eq]
  apply SigmaCompleteLattice.σiSup_le
  intro r2s2
  by_cases hcond1 : MulCond PQ.1 r1s1
  swap
  · rw [if_neg hcond1, bot_inf_eq]; exact bot_le
  by_cases hcond2 : MulCond PQ.2 r2s2
  swap
  · rw [if_neg hcond2, inf_bot_eq]; exact bot_le
  rw [if_pos hcond1, if_pos hcond2]
  -- Goal: f(gen r1s1.1.1 r1s1.1.2) ⊓ g(gen r1s1.2.1 r1s1.2.2)
  --       ⊓ (f(gen r2s2.1.1 r2s2.1.2) ⊓ h(gen r2s2.2.1 r2s2.2.2))
  --       ≤ C.mul f (C.add g h) (gen p q)
  -- Handle degenerate r1s1.2: g(gen ...) = ⊥, contrib = ⊥, trivially ≤.
  by_cases hdeg1' : r1s1.2.2 ≤ r1s1.2.1
  · have hgbot : g (gen r1s1.2.1 r1s1.2.2) = (⊥ : X) := by
      rw [gen_eq_bot_of_ge hdeg1']; exact SigmaFrameHom.map_bot g
    rw [hgbot]; simp
  push_neg at hdeg1'
  by_cases hdeg2' : r2s2.2.2 ≤ r2s2.2.1
  · have hhbot : h (gen r2s2.2.1 r2s2.2.2) = (⊥ : X) := by
      rw [gen_eq_bot_of_ge hdeg2']; exact SigmaFrameHom.map_bot h
    rw [hhbot]; simp
  push_neg at hdeg2'
  set r1 := r1s1.1.1
  set t1 := r1s1.1.2
  set s1 := r1s1.2.1 with hs1_def
  set u1 := r1s1.2.2 with hu1_def
  set r2 := r2s2.1.1
  set t2 := r2s2.1.2
  set s2 := r2s2.2.1 with hs2_def
  set u2 := r2s2.2.2 with hu2_def
  have hdeg1 : s1 < u1 := hdeg1'
  have hdeg2 : s2 < u2 := hdeg2'
  -- Reorganize meets and merge the two f-applications via gen_inf_gen.
  have hreorg :
      f (gen r1 t1) ⊓ g (gen s1 u1) ⊓ (f (gen r2 t2) ⊓ h (gen s2 u2))
        = (f (gen r1 t1) ⊓ f (gen r2 t2)) ⊓ (g (gen s1 u1) ⊓ h (gen s2 u2)) := by
    grind
  have hfmeet :
      f (gen r1 t1) ⊓ f (gen r2 t2) = f (gen (max r1 r2) (min t1 t2)) := by
    rw [← SigmaFrameHom.map_inf, gen_inf_gen]
  rw [hreorg, hfmeet]
  -- Now: f(gen meet) ⊓ (g ⊓ h) ≤ f(gen meet) ⊓ C.add g h(gen Minkowski) ≤ LHS.
  have hgh_le : g (gen s1 u1) ⊓ h (gen s2 u2) ≤
      C.add g h (gen (s1 + s2) (u1 + u2)) := add_apply_gen_ge_inf g h s1 u1 s2 u2
  -- Verify MulCond (p, q) on the prospective LHS index.
  have hmulcond :
      MulCond (p, q) ((max r1 r2, min t1 t2), (s1 + s2, u1 + u2)) := by
    intro x y hxa hxb hyc hyd
    -- x ∈ closed [max r1 r2, min t1 t2] ⊆ closed [r1, t1] ∩ closed [r2, t2].
    have hx_in_1_l : ((r1 : ℚ) : ℝ) ≤ x := by
      have hle : ((r1 : ℚ) : ℝ) ≤ ((max r1 r2 : ℚ) : ℝ) := by
        push_cast; exact le_max_left _ _
      linarith
    have hx_in_1_u : x ≤ ((t1 : ℚ) : ℝ) := by
      have hle : ((min t1 t2 : ℚ) : ℝ) ≤ ((t1 : ℚ) : ℝ) := by
        push_cast; exact min_le_left _ _
      linarith
    have hx_in_2_l : ((r2 : ℚ) : ℝ) ≤ x := by
      have hle : ((r2 : ℚ) : ℝ) ≤ ((max r1 r2 : ℚ) : ℝ) := by
        push_cast; exact le_max_right _ _
      linarith
    have hx_in_2_u : x ≤ ((t2 : ℚ) : ℝ) := by
      have hle : ((min t1 t2 : ℚ) : ℝ) ≤ ((t2 : ℚ) : ℝ) := by
        push_cast; exact min_le_right _ _
      linarith
    -- y ∈ closed [s1 + s2, u1 + u2]. Decompose y = y₁ + y₂.
    have hyc_real : ((s1 : ℚ) : ℝ) + ((s2 : ℚ) : ℝ) ≤ y := by
      have h := hyc; push_cast at h; exact h
    have hyd_real : y ≤ ((u1 : ℚ) : ℝ) + ((u2 : ℚ) : ℝ) := by
      have h := hyd; push_cast at h; exact h
    set y1 := max ((s1 : ℚ) : ℝ) (y - ((u2 : ℚ) : ℝ)) with hy1_def
    set y2 := y - y1 with hy2_def
    have hy12_sum : y1 + y2 = y := by rw [hy2_def]; ring
    have hy1_lb : ((s1 : ℚ) : ℝ) ≤ y1 := by rw [hy1_def]; exact le_max_left _ _
    have hs1u1_real : ((s1 : ℚ) : ℝ) ≤ ((u1 : ℚ) : ℝ) := by exact_mod_cast hdeg1.le
    have hs2u2_real : ((s2 : ℚ) : ℝ) ≤ ((u2 : ℚ) : ℝ) := by exact_mod_cast hdeg2.le
    -- y₁ ≤ u1.
    have hy1_ub : y1 ≤ ((u1 : ℚ) : ℝ) := by
      rw [hy1_def, max_le_iff]
      refine ⟨hs1u1_real, ?_⟩
      linarith
    -- y₂ = y - y1 = min (y - s1) u2.
    have hy2_eq : y2 = min (y - ((s1 : ℚ) : ℝ)) ((u2 : ℚ) : ℝ) := by
      rw [hy2_def, hy1_def]
      rcases le_or_gt ((s1 : ℚ) : ℝ) (y - ((u2 : ℚ) : ℝ)) with h | h
      · rw [max_eq_right h]
        have : y - (y - ((u2 : ℚ) : ℝ)) = ((u2 : ℚ) : ℝ) := by ring
        rw [this]
        rw [min_eq_right]
        linarith
      · rw [max_eq_left h.le]
        rw [min_eq_left]
        linarith
    -- y₂ ≥ s2.
    have hy2_lb : ((s2 : ℚ) : ℝ) ≤ y2 := by
      rw [hy2_eq, le_min_iff]
      refine ⟨?_, hs2u2_real⟩
      linarith
    -- y₂ ≤ u2.
    have hy2_ub : y2 ≤ ((u2 : ℚ) : ℝ) := by
      rw [hy2_eq]; exact min_le_right _ _
    -- Apply MulCond on r1s1 to (x, y1).
    have h1 := hcond1 x y1 hx_in_1_l hx_in_1_u hy1_lb hy1_ub
    -- Apply MulCond on r2s2 to (x, y2).
    have h2 := hcond2 x y2 hx_in_2_l hx_in_2_u hy2_lb hy2_ub
    -- Combine: x * y = x * (y1 + y2) = x * y1 + x * y2.
    have hxy_eq : x * y = x * y1 + x * y2 := by
      rw [← hy12_sum]; ring
    refine ⟨?_, ?_⟩
    · -- p < x * y.
      have hPQ_l : ((p : ℚ) : ℝ) < ((PQ.1.1 : ℚ) : ℝ) + ((PQ.2.1 : ℚ) : ℝ) := by
        have h := hPQ.1
        have : ((p : ℚ) : ℝ) < ((PQ.1.1 + PQ.2.1 : ℚ) : ℝ) := by exact_mod_cast h
        push_cast at this; exact this
      rw [hxy_eq]; linarith [h1.1, h2.1]
    · -- x * y < q.
      have hPQ_u : ((PQ.1.2 : ℚ) : ℝ) + ((PQ.2.2 : ℚ) : ℝ) < ((q : ℚ) : ℝ) := by
        have h := hPQ.2
        have : ((PQ.1.2 + PQ.2.2 : ℚ) : ℝ) < ((q : ℚ) : ℝ) := by exact_mod_cast h
        push_cast at this; exact this
      rw [hxy_eq]; linarith [h1.2, h2.2]
  -- Now: chain through the LHS contrib.
  calc f (gen (max r1 r2) (min t1 t2)) ⊓ (g (gen s1 u1) ⊓ h (gen s2 u2))
      ≤ f (gen (max r1 r2) (min t1 t2)) ⊓ C.add g h (gen (s1 + s2) (u1 + u2)) := by
        gcongr
    _ ≤ _ := by
        -- This is the LHS contrib at index ((max r1 r2, min t1 t2), (s1+s2, u1+u2)).
        have hle := SigmaCompleteLattice.le_σiSup
          (fun (rs : RealGen × RealGen) =>
            if MulCond (p, q) rs
            then f (gen rs.1.1 rs.1.2) ⊓ C.add g h (gen rs.2.1 rs.2.2)
            else (⊥ : X))
          ((max r1 r2, min t1 t2), (s1 + s2, u1 + u2))
        calc f (gen (max r1 r2) (min t1 t2)) ⊓ C.add g h (gen (s1 + s2) (u1 + u2))
            = (if MulCond (p, q)
                  ((max r1 r2, min t1 t2), (s1 + s2, u1 + u2))
                then f (gen ((max r1 r2, min t1 t2), (s1 + s2, u1 + u2)).1.1
                          ((max r1 r2, min t1 t2), (s1 + s2, u1 + u2)).1.2)
                  ⊓ C.add g h (gen ((max r1 r2, min t1 t2), (s1 + s2, u1 + u2)).2.1
                                ((max r1 r2, min t1 t2), (s1 + s2, u1 + u2)).2.2)
                else (⊥ : X)) := (if_pos hmulcond).symm
          _ ≤ _ := hle.trans (le_of_eq (C.mul_apply_gen f (C.add g h) p q).symm)

/-! ### Decoupled min/max gap helpers and the LHS ≤ RHS direction

The decoupled-min lemma captures: `min(a+c, b+d) ≤ min a b + min c d + (|a-b|+|c-d|)`.
This says the joint min is bounded above by the decoupled min plus an oscillation
correction. Used to verify `AddCond` for the sub-piece's `PQ_k`. -/

private lemma min_decoupled_gap (a b c d : ℚ) :
    min (a + c) (b + d) ≤ min a b + min c d + (|a - b| + |c - d|) := by
  have ha_le : a ≤ min a b + |a - b| := by
    rcases le_total a b with h | h
    · rw [min_eq_left h]; linarith [abs_nonneg (a - b)]
    · rw [min_eq_right h, abs_of_nonneg (sub_nonneg.mpr h)]; linarith
  have hb_le : b ≤ min a b + |a - b| := by
    rcases le_total a b with h | h
    · rw [min_eq_left h, abs_of_nonpos (sub_nonpos.mpr h), neg_sub]; linarith
    · rw [min_eq_right h]; linarith [abs_nonneg (a - b)]
  have hc_le : c ≤ min c d + |c - d| := by
    rcases le_total c d with h | h
    · rw [min_eq_left h]; linarith [abs_nonneg (c - d)]
    · rw [min_eq_right h, abs_of_nonneg (sub_nonneg.mpr h)]; linarith
  have hd_le : d ≤ min c d + |c - d| := by
    rcases le_total c d with h | h
    · rw [min_eq_left h, abs_of_nonpos (sub_nonpos.mpr h), neg_sub]; linarith
    · rw [min_eq_right h]; linarith [abs_nonneg (c - d)]
  rcases le_total (a + c) (b + d) with h | h
  · rw [min_eq_left h]; linarith
  · rw [min_eq_right h]; linarith

private lemma max_decoupled_gap (a b c d : ℚ) :
    max a b + max c d ≤ max (a + c) (b + d) + (|a - b| + |c - d|) := by
  have hab1 : max a b ≤ a + |a - b| := by
    rcases le_total a b with h | h
    · rw [max_eq_right h, abs_of_nonpos (sub_nonpos.mpr h), neg_sub]; linarith
    · rw [max_eq_left h]; linarith [abs_nonneg (a - b)]
  have hab2 : max a b ≤ b + |a - b| := by
    rcases le_total a b with h | h
    · rw [max_eq_right h]; linarith [abs_nonneg (a - b)]
    · rw [max_eq_left h, abs_of_nonneg (sub_nonneg.mpr h)]; linarith
  have hcd1 : max c d ≤ c + |c - d| := by
    rcases le_total c d with h | h
    · rw [max_eq_right h, abs_of_nonpos (sub_nonpos.mpr h), neg_sub]; linarith
    · rw [max_eq_left h]; linarith [abs_nonneg (c - d)]
  have hcd2 : max c d ≤ d + |c - d| := by
    rcases le_total c d with h | h
    · rw [max_eq_right h]; linarith [abs_nonneg (c - d)]
    · rw [max_eq_left h, abs_of_nonneg (sub_nonneg.mpr h)]; linarith
  rcases le_total (a + c) (b + d) with h | h
  · rw [max_eq_right h]; linarith
  · rw [max_eq_left h]; linarith

/-- σ-frame hom preserves `Finset.sup` (induction on Finset using `map_sup` and
`map_bot`). -/
private lemma SigmaFrameHom.map_finset_sup_aux {α β : Type*}
    [SigmaFrame α] [SigmaFrame β] (f : α →σ β) (s : Finset ℕ) (g : ℕ → α) :
    f (s.sup g) = s.sup (fun i => f (g i)) := by
  induction s using Finset.cons_induction with
  | empty => simp [_root_.SigmaFrameHom.map_bot]
  | cons a s ha ih =>
    rw [Finset.sup_cons, Finset.sup_cons, _root_.SigmaFrameHom.map_sup, ih]

/-! ### LHS ≤ RHS direction (Q.5 hard) -/

/-- **Q.5 (hard direction)**: `C.mul f (C.add g h) ≤ C.add (C.mul f g) (C.mul f h)`,
applied to a generator. Sub-divides `rs.1` into pieces fine enough that the
decoupled corner-min gap is dominated by the strict `MulCond` margin. -/
theorem mul_add_le_add_mul (f g h : C X) (p q : ℚ) :
    C.mul f (C.add g h) (gen p q) ≤
      C.add (C.mul f g) (C.mul f h) (gen p q) := by
  classical
  rw [C.mul_apply_gen]
  apply SigmaCompleteLattice.σiSup_le
  intro rs
  by_cases hcond : MulCond (p, q) rs
  swap
  · rw [if_neg hcond]; exact bot_le
  rw [if_pos hcond]
  rw [C.add_apply_gen]
  rw [SigmaCompleteLattice.inf_σiSup_eq]
  apply SigmaCompleteLattice.σiSup_le
  intro r's
  by_cases hadd : AddCond rs.2 r's
  swap
  · rw [if_neg hadd, inf_bot_eq]; exact bot_le
  rw [if_pos hadd]
  -- Goal: f(gen rs.1.1 rs.1.2) ⊓ (g(gen r's.1.1 r's.1.2) ⊓ h(gen r's.2.1 r's.2.2)) ≤
  --       C.add (C.mul f g) (C.mul f h) (gen p q)
  set a := rs.1.1 with ha_def
  set b := rs.1.2 with hb_def
  set s1 := r's.1.1 with hs1_def
  set u1 := r's.1.2 with hu1_def
  set s2 := r's.2.1 with hs2_def
  set u2 := r's.2.2 with hu2_def
  -- Degenerate handling.
  by_cases hdeg_x : b ≤ a
  · have hbot : f (gen a b) = (⊥ : X) := by
      rw [gen_eq_bot_of_ge hdeg_x]; exact SigmaFrameHom.map_bot f
    rw [hbot]; simp
  push_neg at hdeg_x
  by_cases hdeg_1 : u1 ≤ s1
  · have hbot : g (gen s1 u1) = (⊥ : X) := by
      rw [gen_eq_bot_of_ge hdeg_1]; exact SigmaFrameHom.map_bot g
    rw [hbot]; simp
  push_neg at hdeg_1
  by_cases hdeg_2 : u2 ≤ s2
  · have hbot : h (gen s2 u2) = (⊥ : X) := by
      rw [gen_eq_bot_of_ge hdeg_2]; exact SigmaFrameHom.map_bot h
    rw [hbot]; simp
  push_neg at hdeg_2
  -- Non-degenerate: a < b, s1 < u1, s2 < u2.
  have hwidth_pos : (0 : ℚ) < b - a := sub_pos.mpr hdeg_x
  -- Coordinate bound B for s1, u1, s2, u2.
  set B : ℚ := max 1 (max (max |s1| |u1|) (max |s2| |u2|)) with hB_def
  have hB_pos : (0 : ℚ) < B :=
    lt_of_lt_of_le (by norm_num : (0 : ℚ) < 1) (by rw [hB_def]; exact le_max_left _ _)
  have hB_ge_1 : (1 : ℚ) ≤ B := by rw [hB_def]; exact le_max_left _ _
  have hB_s1 : |s1| ≤ B := by
    rw [hB_def]
    exact (le_max_left _ _).trans ((le_max_left _ _).trans (le_max_right _ _))
  have hB_u1 : |u1| ≤ B := by
    rw [hB_def]
    exact (le_max_right _ _).trans ((le_max_left _ _).trans (le_max_right _ _))
  have hB_s2 : |s2| ≤ B := by
    rw [hB_def]
    exact (le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
  have hB_u2 : |u2| ≤ B := by
    rw [hB_def]
    exact (le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
  -- AddCond hadd in real-coercion form, for use in MulCond reasoning.
  have hadd_lo : ((rs.2.1 : ℚ) : ℝ) < ((s1 + s2 : ℚ) : ℝ) := by
    have h := hadd.1; exact_mod_cast h
  have hadd_hi : ((u1 + u2 : ℚ) : ℝ) < ((rs.2.2 : ℚ) : ℝ) := by
    have h := hadd.2; exact_mod_cast h
  -- J_full and K_full as min/max of 4 corners of [a, b] × [s1+s2, u1+u2].
  set J_full : ℚ :=
    min (min (a*(s1+s2)) (a*(u1+u2))) (min (b*(s1+s2)) (b*(u1+u2))) with hJ_def
  set K_full : ℚ :=
    max (max (a*(s1+s2)) (a*(u1+u2))) (max (b*(s1+s2)) (b*(u1+u2))) with hK_def
  -- Each corner is in the strict tube (p, q) by MulCond hcond on rs.
  have hcorner_in_tube : ∀ (x' z : ℚ), x' = a ∨ x' = b → z = s1 + s2 ∨ z = u1 + u2 →
      (p : ℚ) < x' * z ∧ x' * z < q := by
    intro x' z hx' hz
    have hab_le : ((a : ℚ) : ℝ) ≤ ((b : ℚ) : ℝ) := by exact_mod_cast hdeg_x.le
    have hxa_real_lo : ((rs.1.1 : ℚ) : ℝ) ≤ (x' : ℝ) := by
      rcases hx' with h | h
      · rw [h]
      · rw [h]; exact hab_le
    have hxa_real_hi : (x' : ℝ) ≤ ((rs.1.2 : ℚ) : ℝ) := by
      rcases hx' with h | h
      · rw [h]; exact hab_le
      · rw [h]
    have hsu_sum_le : ((s1 + s2 : ℚ) : ℝ) ≤ ((u1 + u2 : ℚ) : ℝ) := by
      exact_mod_cast (add_le_add hdeg_1.le hdeg_2.le)
    have hzm_lo : ((s1 + s2 : ℚ) : ℝ) ≤ (z : ℝ) := by
      rcases hz with h | h
      · rw [h]
      · rw [h]; exact hsu_sum_le
    have hzm_hi : (z : ℝ) ≤ ((u1 + u2 : ℚ) : ℝ) := by
      rcases hz with h | h
      · rw [h]; exact hsu_sum_le
      · rw [h]
    -- z ∈ closed Mink ⊆ closed rs.2 (via AddCond strict bounds).
    have hz_lo : ((rs.2.1 : ℚ) : ℝ) ≤ (z : ℝ) := hadd_lo.le.trans hzm_lo
    have hz_hi : (z : ℝ) ≤ ((rs.2.2 : ℚ) : ℝ) := hzm_hi.trans hadd_hi.le
    have hxz := hcond x' z hxa_real_lo hxa_real_hi hz_lo hz_hi
    constructor
    · have := hxz.1; exact_mod_cast this
    · have := hxz.2; exact_mod_cast this
  -- J_full > p strictly: each of 4 corner products > p.
  have hJ_gt_p : (p : ℚ) < J_full := by
    rw [hJ_def]
    refine lt_min (lt_min ?_ ?_) (lt_min ?_ ?_)
    · exact (hcorner_in_tube a (s1 + s2) (Or.inl rfl) (Or.inl rfl)).1
    · exact (hcorner_in_tube a (u1 + u2) (Or.inl rfl) (Or.inr rfl)).1
    · exact (hcorner_in_tube b (s1 + s2) (Or.inr rfl) (Or.inl rfl)).1
    · exact (hcorner_in_tube b (u1 + u2) (Or.inr rfl) (Or.inr rfl)).1
  have hK_lt_q : K_full < q := by
    rw [hK_def]
    refine max_lt (max_lt ?_ ?_) (max_lt ?_ ?_)
    · exact (hcorner_in_tube a (s1 + s2) (Or.inl rfl) (Or.inl rfl)).2
    · exact (hcorner_in_tube a (u1 + u2) (Or.inl rfl) (Or.inr rfl)).2
    · exact (hcorner_in_tube b (s1 + s2) (Or.inr rfl) (Or.inl rfl)).2
    · exact (hcorner_in_tube b (u1 + u2) (Or.inr rfl) (Or.inr rfl)).2
  set δ : ℚ := min (J_full - p) (q - K_full) with hδ_def
  have hδ_pos : (0 : ℚ) < δ := lt_min (sub_pos.mpr hJ_gt_p) (sub_pos.mpr hK_lt_q)
  -- Pick N : ℕ with (b - a) * 16 * B / δ < N (gives sufficient sub-division).
  obtain ⟨N, hN⟩ : ∃ N : ℕ, (16 * B * (b - a) / δ : ℚ) < N := exists_nat_gt _
  -- Define x_k chain.
  set x : ℕ → ℚ := fun k => a + k * (b - a) / (N + 2) with hx_def
  have hN_pos : (0 : ℚ) < (N : ℚ) + 2 := by positivity
  have hx_mono : StrictMono x := by
    intro i j hij
    simp only [hx_def]
    have hij' : ((i : ℕ) : ℚ) < (j : ℕ) := by exact_mod_cast hij
    have hmul : ((i : ℕ) : ℚ) * (b - a) < ((j : ℕ) : ℚ) * (b - a) :=
      mul_lt_mul_of_pos_right hij' hwidth_pos
    have hdiv : ((i : ℕ) : ℚ) * (b - a) / ((N : ℚ) + 2) <
        ((j : ℕ) : ℚ) * (b - a) / ((N : ℚ) + 2) :=
      div_lt_div_of_pos_right hmul hN_pos
    linarith
  have hx0 : x 0 = a := by simp [hx_def]
  have hxN : x (N + 2) = b := by
    simp only [hx_def]; push_cast; field_simp; ring
  have hgen_split :
      gen a b = (Finset.range (N + 1)).sup (fun k : ℕ => gen (x k) (x (k + 2))) := by
    rw [← hx0, ← hxN]; exact (gen_chain_sup x hx_mono N).symm
  -- Apply f and distribute via map_finset_sup_aux.
  rw [hgen_split, SigmaFrameHom.map_finset_sup_aux]
  -- Goal: (Finset.range (N+1)).sup (fun k => f (gen (x k) (x (k+2))))
  --       ⊓ (g (gen s1 u1) ⊓ h (gen s2 u2)) ≤ RHS.
  rw [Finset.sup_inf_distrib_right]
  apply Finset.sup_le
  intro k hk
  have hk_le : k ≤ N := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  have hpiece_lt : x k < x (k + 2) := hx_mono (by omega)
  have hpiece_ge_a : a ≤ x k := hx0 ▸ hx_mono.monotone (Nat.zero_le _)
  have hpiece_le_b : x (k + 2) ≤ b := hxN ▸ hx_mono.monotone (by omega)
  have hpiece_width : x (k + 2) - x k = 2 * (b - a) / ((N : ℚ) + 2) := by
    simp only [hx_def]; push_cast; ring
  -- Bound for B * (x_{k+2} - x_k) < δ / 8.
  have hBwidth : B * (x (k + 2) - x k) < δ / 8 := by
    rw [hpiece_width]
    have hN' : (16 * B * (b - a) / δ : ℚ) < (N : ℚ) + 2 := by linarith
    have hnonneg : 0 ≤ b - a := hwidth_pos.le
    rw [div_lt_iff₀ hδ_pos] at hN'
    -- hN' : 16 * B * (b - a) < ((N : ℚ) + 2) * δ
    rw [show B * (2 * (b - a) / ((N : ℚ) + 2)) = (2 * B * (b - a)) / ((N : ℚ) + 2) by ring]
    rw [div_lt_div_iff₀ hN_pos (by linarith : (0 : ℚ) < 8)]
    linarith
  -- Define corner-product mins/maxes for the piece.
  set m1_k : ℚ :=
    min (min (x k * s1) (x k * u1)) (min (x (k+2) * s1) (x (k+2) * u1)) with hm1_def
  set M1_k : ℚ :=
    max (max (x k * s1) (x k * u1)) (max (x (k+2) * s1) (x (k+2) * u1)) with hM1_def
  set m2_k : ℚ :=
    min (min (x k * s2) (x k * u2)) (min (x (k+2) * s2) (x (k+2) * u2)) with hm2_def
  set M2_k : ℚ :=
    max (max (x k * s2) (x k * u2)) (max (x (k+2) * s2) (x (k+2) * u2)) with hM2_def
  -- Pick ε.
  set ε : ℚ := δ / 8 with hε_def
  have hε_pos : (0 : ℚ) < ε := by rw [hε_def]; linarith
  -- Define PQ_k.
  set PQ_k : RealGen × RealGen :=
    ((m1_k - ε, M1_k + ε), (m2_k - ε, M2_k + ε)) with hPQ_def
  -- Universal corner-pair bound: For ANY (xa, ya, xb, yb) where xa, xb ∈ {x_k, x_{k+2}},
  -- ya ∈ {s1, u1}, yb ∈ {s2, u2}, the sum xa*ya + xb*yb is bounded below by
  -- J_full - B*piece-width. Argument: xa*ya + xb*yb = xa*(ya+yb) + (xb-xa)*yb;
  -- xa*(ya+yb) ≥ J_full (via min_corners_le_mul on closed [a,b] × Mink); and
  -- |(xb-xa)*yb| ≤ B*piece-width.
  have hxk_le_b : x k ≤ b := hpiece_lt.le.trans hpiece_le_b
  have ha_le_xkp2 : a ≤ x (k+2) := hpiece_ge_a.trans hpiece_lt.le
  have hpiece_real_a_lo : ((a : ℚ) : ℝ) ≤ ((x k : ℚ) : ℝ) := by exact_mod_cast hpiece_ge_a
  have hpiece_real_a_hi : ((x k : ℚ) : ℝ) ≤ ((b : ℚ) : ℝ) := by exact_mod_cast hxk_le_b
  have hpiece_real_b_lo : ((a : ℚ) : ℝ) ≤ ((x (k+2) : ℚ) : ℝ) := by exact_mod_cast ha_le_xkp2
  have hpiece_real_b_hi : ((x (k+2) : ℚ) : ℝ) ≤ ((b : ℚ) : ℝ) := by exact_mod_cast hpiece_le_b
  have hs1u1_real : ((s1 : ℚ) : ℝ) ≤ ((u1 : ℚ) : ℝ) := by exact_mod_cast hdeg_1.le
  have hs2u2_real : ((s2 : ℚ) : ℝ) ≤ ((u2 : ℚ) : ℝ) := by exact_mod_cast hdeg_2.le
  have hsu_sum_le_real : ((s1 + s2 : ℚ) : ℝ) ≤ ((u1 + u2 : ℚ) : ℝ) := by
    push_cast; linarith
  -- min_corners_le_mul on [a, b] × [s1+s2, u1+u2] in ℝ.
  have hJ_full_le_xz : ∀ (xa za : ℝ),
      ((a : ℚ) : ℝ) ≤ xa → xa ≤ ((b : ℚ) : ℝ) →
      ((s1 + s2 : ℚ) : ℝ) ≤ za → za ≤ ((u1 + u2 : ℚ) : ℝ) →
      ((J_full : ℚ) : ℝ) ≤ xa * za := by
    intro xa za hxa hxb hza hzb
    have hmin := min_corners_le_mul ((a : ℚ) : ℝ) ((b : ℚ) : ℝ)
      ((s1 + s2 : ℚ) : ℝ) ((u1 + u2 : ℚ) : ℝ) xa za hxa hxb hza hzb
    -- J_full = min of 4 corners (in ℚ); cast to ℝ matches.
    have hJ_cast : ((J_full : ℚ) : ℝ) =
        min (min (((a : ℚ) : ℝ) * ((s1 + s2 : ℚ) : ℝ))
                 (((a : ℚ) : ℝ) * ((u1 + u2 : ℚ) : ℝ)))
            (min (((b : ℚ) : ℝ) * ((s1 + s2 : ℚ) : ℝ))
                 (((b : ℚ) : ℝ) * ((u1 + u2 : ℚ) : ℝ))) := by
      push_cast [hJ_def]; rfl
    rw [hJ_cast]
    exact hmin
  -- mul_le_max_corners on [a, b] × [s1+s2, u1+u2] in ℝ for upper.
  have hxz_le_K_full : ∀ (xa za : ℝ),
      ((a : ℚ) : ℝ) ≤ xa → xa ≤ ((b : ℚ) : ℝ) →
      ((s1 + s2 : ℚ) : ℝ) ≤ za → za ≤ ((u1 + u2 : ℚ) : ℝ) →
      xa * za ≤ ((K_full : ℚ) : ℝ) := by
    intro xa za hxa hxb hza hzb
    have hmax := mul_le_max_corners ((a : ℚ) : ℝ) ((b : ℚ) : ℝ)
      ((s1 + s2 : ℚ) : ℝ) ((u1 + u2 : ℚ) : ℝ) xa za hxa hxb hza hzb
    have hK_cast : ((K_full : ℚ) : ℝ) =
        max (max (((a : ℚ) : ℝ) * ((s1 + s2 : ℚ) : ℝ))
                 (((a : ℚ) : ℝ) * ((u1 + u2 : ℚ) : ℝ)))
            (max (((b : ℚ) : ℝ) * ((s1 + s2 : ℚ) : ℝ))
                 (((b : ℚ) : ℝ) * ((u1 + u2 : ℚ) : ℝ))) := by
      push_cast [hK_def]; rfl
    rw [hK_cast]
    exact hmax
  have hwidth_nn_real : (0 : ℝ) ≤ ((x (k+2) - x k : ℚ) : ℝ) := by
    have : (0 : ℚ) ≤ x (k+2) - x k := by linarith [hpiece_lt.le]
    exact_mod_cast this
  -- Helper: any element of {x k, x (k+2)} is in [a, b] (real).
  have hx_in : ∀ xa : ℚ, xa = x k ∨ xa = x (k+2) →
      ((a : ℚ) : ℝ) ≤ ((xa : ℚ) : ℝ) ∧ ((xa : ℚ) : ℝ) ≤ ((b : ℚ) : ℝ) := by
    intro xa hxa
    rcases hxa with h | h
    · rw [h]; exact ⟨hpiece_real_a_lo, hpiece_real_a_hi⟩
    · rw [h]; exact ⟨hpiece_real_b_lo, hpiece_real_b_hi⟩
  -- Helper: ya + yb is in [s1+s2, u1+u2].
  have hyab_in : ∀ ya yb : ℚ, (ya = s1 ∨ ya = u1) → (yb = s2 ∨ yb = u2) →
      ((s1 + s2 : ℚ) : ℝ) ≤ ((ya + yb : ℚ) : ℝ) ∧
      ((ya + yb : ℚ) : ℝ) ≤ ((u1 + u2 : ℚ) : ℝ) := by
    intro ya yb hya hyb
    have hya_in : ((s1 : ℚ) : ℝ) ≤ ((ya : ℚ) : ℝ) ∧ ((ya : ℚ) : ℝ) ≤ ((u1 : ℚ) : ℝ) := by
      rcases hya with h | h <;> rw [h]
      · exact ⟨le_refl _, hs1u1_real⟩
      · exact ⟨hs1u1_real, le_refl _⟩
    have hyb_in : ((s2 : ℚ) : ℝ) ≤ ((yb : ℚ) : ℝ) ∧ ((yb : ℚ) : ℝ) ≤ ((u2 : ℚ) : ℝ) := by
      rcases hyb with h | h <;> rw [h]
      · exact ⟨le_refl _, hs2u2_real⟩
      · exact ⟨hs2u2_real, le_refl _⟩
    push_cast
    refine ⟨?_, ?_⟩ <;> linarith [hya_in.1, hya_in.2, hyb_in.1, hyb_in.2]
  -- Helper: |xb - xa| ≤ piece-width (in ℝ) for xa, xb ∈ {x_k, x_{k+2}}.
  have hxab_diff : ∀ xa xb : ℚ, (xa = x k ∨ xa = x (k+2)) →
      (xb = x k ∨ xb = x (k+2)) →
      |((xb : ℚ) : ℝ) - ((xa : ℚ) : ℝ)| ≤ ((x (k+2) - x k : ℚ) : ℝ) := by
    intro xa xb hxa hxb
    have hwpos : (0 : ℚ) ≤ x (k+2) - x k := by linarith [hpiece_lt.le]
    have hxk_le_kp2 : x k ≤ x (k+2) := hpiece_lt.le
    have hxa_lb : x k ≤ xa := by
      rcases hxa with h | h <;> rw [h] <;> linarith
    have hxa_ub : xa ≤ x (k+2) := by
      rcases hxa with h | h <;> rw [h] <;> linarith
    have hxb_lb : x k ≤ xb := by
      rcases hxb with h | h <;> rw [h] <;> linarith
    have hxb_ub : xb ≤ x (k+2) := by
      rcases hxb with h | h <;> rw [h] <;> linarith
    have h_rat : |xb - xa| ≤ x (k+2) - x k := by
      rw [abs_le]
      refine ⟨?_, ?_⟩ <;> linarith
    have h_real : (((|xb - xa| : ℚ)) : ℝ) ≤ ((x (k+2) - x k : ℚ) : ℝ) := by
      exact_mod_cast h_rat
    have h_cast : (((|xb - xa| : ℚ)) : ℝ) = |((xb : ℚ) : ℝ) - ((xa : ℚ) : ℝ)| := by
      rw [Rat.cast_abs]; push_cast; rfl
    linarith [h_real, h_cast]
  -- Helper: |yb| ≤ B for yb ∈ {s2, u2}.
  have hyb_abs_bound : ∀ yb : ℚ, (yb = s2 ∨ yb = u2) →
      |((yb : ℚ) : ℝ)| ≤ ((B : ℚ) : ℝ) := by
    intro yb hyb
    rcases hyb with h | h <;> rw [h]
    · exact_mod_cast hB_s2
    · exact_mod_cast hB_u2
  -- Universal corner-pair LOWER bound.
  have h_pair_lower :
      ∀ (xa xb ya yb : ℚ),
        (xa = x k ∨ xa = x (k+2)) → (xb = x k ∨ xb = x (k+2)) →
        (ya = s1 ∨ ya = u1) → (yb = s2 ∨ yb = u2) →
        J_full - B * (x (k+2) - x k) ≤ xa * ya + xb * yb := by
    intro xa xb ya yb hxa hxb hya hyb
    obtain ⟨hxa_lo, hxa_hi⟩ := hx_in xa hxa
    obtain ⟨hyab_lo, hyab_hi⟩ := hyab_in ya yb hya hyb
    have hxa_yab : ((J_full : ℚ) : ℝ) ≤ ((xa : ℚ) : ℝ) * ((ya + yb : ℚ) : ℝ) :=
      hJ_full_le_xz _ _ hxa_lo hxa_hi hyab_lo hyab_hi
    have h_decomp : ((xa : ℚ) : ℝ) * ((ya : ℚ) : ℝ) + ((xb : ℚ) : ℝ) * ((yb : ℚ) : ℝ) =
        ((xa : ℚ) : ℝ) * ((ya + yb : ℚ) : ℝ) +
        (((xb : ℚ) : ℝ) - ((xa : ℚ) : ℝ)) * ((yb : ℚ) : ℝ) := by
      push_cast; ring
    have hxb_diff := hxab_diff xa xb hxa hxb
    have hyb_abs := hyb_abs_bound yb hyb
    have h_correction_abs : |(((xb : ℚ) : ℝ) - ((xa : ℚ) : ℝ)) * ((yb : ℚ) : ℝ)| ≤
        ((B : ℚ) : ℝ) * ((x (k+2) - x k : ℚ) : ℝ) := by
      rw [abs_mul]
      calc |((xb : ℚ) : ℝ) - ((xa : ℚ) : ℝ)| * |((yb : ℚ) : ℝ)|
          ≤ ((x (k+2) - x k : ℚ) : ℝ) * ((B : ℚ) : ℝ) :=
            mul_le_mul hxb_diff hyb_abs (abs_nonneg _) hwidth_nn_real
        _ = ((B : ℚ) : ℝ) * ((x (k+2) - x k : ℚ) : ℝ) := by ring
    have h_correction_lb :
        -(((B : ℚ) : ℝ) * ((x (k+2) - x k : ℚ) : ℝ)) ≤
        (((xb : ℚ) : ℝ) - ((xa : ℚ) : ℝ)) * ((yb : ℚ) : ℝ) := by
      have := neg_abs_le ((((xb : ℚ) : ℝ) - ((xa : ℚ) : ℝ)) * ((yb : ℚ) : ℝ))
      linarith
    have h_real_step : ((J_full : ℚ) : ℝ) - ((B : ℚ) : ℝ) * ((x (k+2) - x k : ℚ) : ℝ) ≤
        ((xa : ℚ) : ℝ) * ((ya : ℚ) : ℝ) + ((xb : ℚ) : ℝ) * ((yb : ℚ) : ℝ) := by
      linarith [hxa_yab, h_correction_lb, h_decomp]
    have h_real : ((J_full - B * (x (k+2) - x k) : ℚ) : ℝ) ≤
        ((xa * ya + xb * yb : ℚ) : ℝ) := by
      have hcast1 : ((J_full - B * (x (k+2) - x k) : ℚ) : ℝ) =
          ((J_full : ℚ) : ℝ) - ((B : ℚ) : ℝ) * ((x (k+2) - x k : ℚ) : ℝ) := by
        push_cast; ring
      have hcast2 : ((xa * ya + xb * yb : ℚ) : ℝ) =
          ((xa : ℚ) : ℝ) * ((ya : ℚ) : ℝ) + ((xb : ℚ) : ℝ) * ((yb : ℚ) : ℝ) := by
        push_cast; ring
      rw [hcast1, hcast2]; exact h_real_step
    exact_mod_cast h_real
  -- Symmetric upper bound.
  have h_pair_upper :
      ∀ (xa xb ya yb : ℚ),
        (xa = x k ∨ xa = x (k+2)) → (xb = x k ∨ xb = x (k+2)) →
        (ya = s1 ∨ ya = u1) → (yb = s2 ∨ yb = u2) →
        xa * ya + xb * yb ≤ K_full + B * (x (k+2) - x k) := by
    intro xa xb ya yb hxa hxb hya hyb
    obtain ⟨hxa_lo, hxa_hi⟩ := hx_in xa hxa
    obtain ⟨hyab_lo, hyab_hi⟩ := hyab_in ya yb hya hyb
    have hxa_yab : ((xa : ℚ) : ℝ) * ((ya + yb : ℚ) : ℝ) ≤ ((K_full : ℚ) : ℝ) :=
      hxz_le_K_full _ _ hxa_lo hxa_hi hyab_lo hyab_hi
    have h_decomp : ((xa : ℚ) : ℝ) * ((ya : ℚ) : ℝ) + ((xb : ℚ) : ℝ) * ((yb : ℚ) : ℝ) =
        ((xa : ℚ) : ℝ) * ((ya + yb : ℚ) : ℝ) +
        (((xb : ℚ) : ℝ) - ((xa : ℚ) : ℝ)) * ((yb : ℚ) : ℝ) := by
      push_cast; ring
    have hxb_diff := hxab_diff xa xb hxa hxb
    have hyb_abs := hyb_abs_bound yb hyb
    have h_correction_abs : |(((xb : ℚ) : ℝ) - ((xa : ℚ) : ℝ)) * ((yb : ℚ) : ℝ)| ≤
        ((B : ℚ) : ℝ) * ((x (k+2) - x k : ℚ) : ℝ) := by
      rw [abs_mul]
      calc |((xb : ℚ) : ℝ) - ((xa : ℚ) : ℝ)| * |((yb : ℚ) : ℝ)|
          ≤ ((x (k+2) - x k : ℚ) : ℝ) * ((B : ℚ) : ℝ) :=
            mul_le_mul hxb_diff hyb_abs (abs_nonneg _) hwidth_nn_real
        _ = ((B : ℚ) : ℝ) * ((x (k+2) - x k : ℚ) : ℝ) := by ring
    have h_correction_ub :
        (((xb : ℚ) : ℝ) - ((xa : ℚ) : ℝ)) * ((yb : ℚ) : ℝ) ≤
        ((B : ℚ) : ℝ) * ((x (k+2) - x k : ℚ) : ℝ) :=
      (le_abs_self _).trans h_correction_abs
    have h_real_step : ((xa : ℚ) : ℝ) * ((ya : ℚ) : ℝ) + ((xb : ℚ) : ℝ) * ((yb : ℚ) : ℝ) ≤
        ((K_full : ℚ) : ℝ) + ((B : ℚ) : ℝ) * ((x (k+2) - x k : ℚ) : ℝ) := by
      linarith [hxa_yab, h_correction_ub, h_decomp]
    have h_real : ((xa * ya + xb * yb : ℚ) : ℝ) ≤
        ((K_full + B * (x (k+2) - x k) : ℚ) : ℝ) := by
      have hcast1 : ((xa * ya + xb * yb : ℚ) : ℝ) =
          ((xa : ℚ) : ℝ) * ((ya : ℚ) : ℝ) + ((xb : ℚ) : ℝ) * ((yb : ℚ) : ℝ) := by
        push_cast; ring
      have hcast2 : ((K_full + B * (x (k+2) - x k) : ℚ) : ℝ) =
          ((K_full : ℚ) : ℝ) + ((B : ℚ) : ℝ) * ((x (k+2) - x k : ℚ) : ℝ) := by
        push_cast; ring
      rw [hcast1, hcast2]; exact h_real_step
    exact_mod_cast h_real
  -- m1_k as one of 4 corners.
  have hm1_choice : m1_k = x k * s1 ∨ m1_k = x k * u1
                    ∨ m1_k = x (k+2) * s1 ∨ m1_k = x (k+2) * u1 := by
    rw [hm1_def]
    rcases le_total (min (x k * s1) (x k * u1)) (min (x (k+2) * s1) (x (k+2) * u1))
      with h12 | h12
    · rw [min_eq_left h12]
      rcases le_total (x k * s1) (x k * u1) with h | h
      · left; exact min_eq_left h
      · right; left; exact min_eq_right h
    · rw [min_eq_right h12]
      rcases le_total (x (k+2) * s1) (x (k+2) * u1) with h | h
      · right; right; left; exact min_eq_left h
      · right; right; right; exact min_eq_right h
  have hm2_choice : m2_k = x k * s2 ∨ m2_k = x k * u2
                    ∨ m2_k = x (k+2) * s2 ∨ m2_k = x (k+2) * u2 := by
    rw [hm2_def]
    rcases le_total (min (x k * s2) (x k * u2)) (min (x (k+2) * s2) (x (k+2) * u2))
      with h12 | h12
    · rw [min_eq_left h12]
      rcases le_total (x k * s2) (x k * u2) with h | h
      · left; exact min_eq_left h
      · right; left; exact min_eq_right h
    · rw [min_eq_right h12]
      rcases le_total (x (k+2) * s2) (x (k+2) * u2) with h | h
      · right; right; left; exact min_eq_left h
      · right; right; right; exact min_eq_right h
  -- Symmetric for max.
  have hM1_choice : M1_k = x k * s1 ∨ M1_k = x k * u1
                    ∨ M1_k = x (k+2) * s1 ∨ M1_k = x (k+2) * u1 := by
    rw [hM1_def]
    rcases le_total (max (x k * s1) (x k * u1)) (max (x (k+2) * s1) (x (k+2) * u1))
      with h12 | h12
    · rw [max_eq_right h12]
      rcases le_total (x (k+2) * s1) (x (k+2) * u1) with h | h
      · right; right; right; exact max_eq_right h
      · right; right; left; exact max_eq_left h
    · rw [max_eq_left h12]
      rcases le_total (x k * s1) (x k * u1) with h | h
      · right; left; exact max_eq_right h
      · left; exact max_eq_left h
  have hM2_choice : M2_k = x k * s2 ∨ M2_k = x k * u2
                    ∨ M2_k = x (k+2) * s2 ∨ M2_k = x (k+2) * u2 := by
    rw [hM2_def]
    rcases le_total (max (x k * s2) (x k * u2)) (max (x (k+2) * s2) (x (k+2) * u2))
      with h12 | h12
    · rw [max_eq_right h12]
      rcases le_total (x (k+2) * s2) (x (k+2) * u2) with h | h
      · right; right; right; exact max_eq_right h
      · right; right; left; exact max_eq_left h
    · rw [max_eq_left h12]
      rcases le_total (x k * s2) (x k * u2) with h | h
      · right; left; exact max_eq_right h
      · left; exact max_eq_left h
  have h_addcond : AddCond (p, q) PQ_k := by
    refine ⟨?_, ?_⟩
    · -- p < (m1_k - ε) + (m2_k - ε).
      change p < (m1_k - ε) + (m2_k - ε)
      -- Apply h_pair_lower with m1_k = corner, m2_k = corner.
      have h_lb : J_full - B * (x (k+2) - x k) ≤ m1_k + m2_k := by
        rcases hm1_choice with h1 | h1 | h1 | h1 <;>
          rcases hm2_choice with h2 | h2 | h2 | h2 <;>
            rw [h1, h2] <;> first
              | exact h_pair_lower _ _ _ _ (Or.inl rfl) (Or.inl rfl) (Or.inl rfl) (Or.inl rfl)
              | exact h_pair_lower _ _ _ _ (Or.inl rfl) (Or.inl rfl) (Or.inl rfl) (Or.inr rfl)
              | exact h_pair_lower _ _ _ _ (Or.inl rfl) (Or.inl rfl) (Or.inr rfl) (Or.inl rfl)
              | exact h_pair_lower _ _ _ _ (Or.inl rfl) (Or.inl rfl) (Or.inr rfl) (Or.inr rfl)
              | exact h_pair_lower _ _ _ _ (Or.inl rfl) (Or.inr rfl) (Or.inl rfl) (Or.inl rfl)
              | exact h_pair_lower _ _ _ _ (Or.inl rfl) (Or.inr rfl) (Or.inl rfl) (Or.inr rfl)
              | exact h_pair_lower _ _ _ _ (Or.inl rfl) (Or.inr rfl) (Or.inr rfl) (Or.inl rfl)
              | exact h_pair_lower _ _ _ _ (Or.inl rfl) (Or.inr rfl) (Or.inr rfl) (Or.inr rfl)
              | exact h_pair_lower _ _ _ _ (Or.inr rfl) (Or.inl rfl) (Or.inl rfl) (Or.inl rfl)
              | exact h_pair_lower _ _ _ _ (Or.inr rfl) (Or.inl rfl) (Or.inl rfl) (Or.inr rfl)
              | exact h_pair_lower _ _ _ _ (Or.inr rfl) (Or.inl rfl) (Or.inr rfl) (Or.inl rfl)
              | exact h_pair_lower _ _ _ _ (Or.inr rfl) (Or.inl rfl) (Or.inr rfl) (Or.inr rfl)
              | exact h_pair_lower _ _ _ _ (Or.inr rfl) (Or.inr rfl) (Or.inl rfl) (Or.inl rfl)
              | exact h_pair_lower _ _ _ _ (Or.inr rfl) (Or.inr rfl) (Or.inl rfl) (Or.inr rfl)
              | exact h_pair_lower _ _ _ _ (Or.inr rfl) (Or.inr rfl) (Or.inr rfl) (Or.inl rfl)
              | exact h_pair_lower _ _ _ _ (Or.inr rfl) (Or.inr rfl) (Or.inr rfl) (Or.inr rfl)
      -- Combine with: J_full ≥ p + δ, B*piece-width < δ/8, ε = δ/8. Hence:
      -- m1_k + m2_k ≥ J_full - B*piece-width > p + δ - δ/8 = p + 7δ/8.
      -- m1_k + m2_k - 2ε > p + 7δ/8 - δ/4 = p + 5δ/8 > p. ✓
      have hJ_ge_p_plus : p + δ ≤ J_full := by
        have := min_le_left (J_full - p) (q - K_full)
        change δ ≤ J_full - p at this
        linarith
      linarith [hε_def, hJ_ge_p_plus, h_lb, hBwidth, hδ_pos]
    · -- (M1_k + ε) + (M2_k + ε) < q.
      change (M1_k + ε) + (M2_k + ε) < q
      have h_ub : M1_k + M2_k ≤ K_full + B * (x (k+2) - x k) := by
        rcases hM1_choice with h1 | h1 | h1 | h1 <;>
          rcases hM2_choice with h2 | h2 | h2 | h2 <;>
            rw [h1, h2] <;> first
              | exact h_pair_upper _ _ _ _ (Or.inl rfl) (Or.inl rfl) (Or.inl rfl) (Or.inl rfl)
              | exact h_pair_upper _ _ _ _ (Or.inl rfl) (Or.inl rfl) (Or.inl rfl) (Or.inr rfl)
              | exact h_pair_upper _ _ _ _ (Or.inl rfl) (Or.inl rfl) (Or.inr rfl) (Or.inl rfl)
              | exact h_pair_upper _ _ _ _ (Or.inl rfl) (Or.inl rfl) (Or.inr rfl) (Or.inr rfl)
              | exact h_pair_upper _ _ _ _ (Or.inl rfl) (Or.inr rfl) (Or.inl rfl) (Or.inl rfl)
              | exact h_pair_upper _ _ _ _ (Or.inl rfl) (Or.inr rfl) (Or.inl rfl) (Or.inr rfl)
              | exact h_pair_upper _ _ _ _ (Or.inl rfl) (Or.inr rfl) (Or.inr rfl) (Or.inl rfl)
              | exact h_pair_upper _ _ _ _ (Or.inl rfl) (Or.inr rfl) (Or.inr rfl) (Or.inr rfl)
              | exact h_pair_upper _ _ _ _ (Or.inr rfl) (Or.inl rfl) (Or.inl rfl) (Or.inl rfl)
              | exact h_pair_upper _ _ _ _ (Or.inr rfl) (Or.inl rfl) (Or.inl rfl) (Or.inr rfl)
              | exact h_pair_upper _ _ _ _ (Or.inr rfl) (Or.inl rfl) (Or.inr rfl) (Or.inl rfl)
              | exact h_pair_upper _ _ _ _ (Or.inr rfl) (Or.inl rfl) (Or.inr rfl) (Or.inr rfl)
              | exact h_pair_upper _ _ _ _ (Or.inr rfl) (Or.inr rfl) (Or.inl rfl) (Or.inl rfl)
              | exact h_pair_upper _ _ _ _ (Or.inr rfl) (Or.inr rfl) (Or.inl rfl) (Or.inr rfl)
              | exact h_pair_upper _ _ _ _ (Or.inr rfl) (Or.inr rfl) (Or.inr rfl) (Or.inl rfl)
              | exact h_pair_upper _ _ _ _ (Or.inr rfl) (Or.inr rfl) (Or.inr rfl) (Or.inr rfl)
      have hK_le_q_minus : K_full ≤ q - δ := by
        have := min_le_right (J_full - p) (q - K_full)
        change δ ≤ q - K_full at this
        linarith
      linarith [hε_def, hK_le_q_minus, h_ub, hBwidth, hδ_pos]
  -- MulCond PQ_k.1 ((x k, x (k+2)), (s1, u1)).
  have h_mulcond_1 : MulCond PQ_k.1 ((x k, x (k+2)), (s1, u1)) := by
    intro x' y hxa hxb hys hyu
    refine ⟨?_, ?_⟩
    · -- m1_k - ε < x' * y. Use min_corners_le_mul.
      have hmin := min_corners_le_mul ((x k : ℚ) : ℝ) ((x (k+2) : ℚ) : ℝ)
        ((s1 : ℚ) : ℝ) ((u1 : ℚ) : ℝ) x' y hxa hxb hys hyu
      have hm1_cast : ((m1_k : ℚ) : ℝ) =
          min (min (((x k : ℚ) : ℝ) * ((s1 : ℚ) : ℝ))
                   (((x k : ℚ) : ℝ) * ((u1 : ℚ) : ℝ)))
              (min (((x (k+2) : ℚ) : ℝ) * ((s1 : ℚ) : ℝ))
                   (((x (k+2) : ℚ) : ℝ) * ((u1 : ℚ) : ℝ))) := by
        push_cast [hm1_def]; rfl
      rw [show (((m1_k - ε : ℚ) : ℝ)) = ((m1_k : ℚ) : ℝ) - ((ε : ℚ) : ℝ) by push_cast; ring]
      rw [hm1_cast]
      have hε_pos_real : (0 : ℝ) < ((ε : ℚ) : ℝ) := by exact_mod_cast hε_pos
      linarith
    · have hmax := mul_le_max_corners ((x k : ℚ) : ℝ) ((x (k+2) : ℚ) : ℝ)
        ((s1 : ℚ) : ℝ) ((u1 : ℚ) : ℝ) x' y hxa hxb hys hyu
      have hM1_cast : ((M1_k : ℚ) : ℝ) =
          max (max (((x k : ℚ) : ℝ) * ((s1 : ℚ) : ℝ))
                   (((x k : ℚ) : ℝ) * ((u1 : ℚ) : ℝ)))
              (max (((x (k+2) : ℚ) : ℝ) * ((s1 : ℚ) : ℝ))
                   (((x (k+2) : ℚ) : ℝ) * ((u1 : ℚ) : ℝ))) := by
        push_cast [hM1_def]; rfl
      rw [show (((M1_k + ε : ℚ) : ℝ)) = ((M1_k : ℚ) : ℝ) + ((ε : ℚ) : ℝ) by push_cast; ring]
      rw [hM1_cast]
      have hε_pos_real : (0 : ℝ) < ((ε : ℚ) : ℝ) := by exact_mod_cast hε_pos
      linarith
  have h_mulcond_2 : MulCond PQ_k.2 ((x k, x (k+2)), (s2, u2)) := by
    intro x' y hxa hxb hys hyu
    refine ⟨?_, ?_⟩
    · have hmin := min_corners_le_mul ((x k : ℚ) : ℝ) ((x (k+2) : ℚ) : ℝ)
        ((s2 : ℚ) : ℝ) ((u2 : ℚ) : ℝ) x' y hxa hxb hys hyu
      have hm2_cast : ((m2_k : ℚ) : ℝ) =
          min (min (((x k : ℚ) : ℝ) * ((s2 : ℚ) : ℝ))
                   (((x k : ℚ) : ℝ) * ((u2 : ℚ) : ℝ)))
              (min (((x (k+2) : ℚ) : ℝ) * ((s2 : ℚ) : ℝ))
                   (((x (k+2) : ℚ) : ℝ) * ((u2 : ℚ) : ℝ))) := by
        push_cast [hm2_def]; rfl
      rw [show (((m2_k - ε : ℚ) : ℝ)) = ((m2_k : ℚ) : ℝ) - ((ε : ℚ) : ℝ) by push_cast; ring]
      rw [hm2_cast]
      have hε_pos_real : (0 : ℝ) < ((ε : ℚ) : ℝ) := by exact_mod_cast hε_pos
      linarith
    · have hmax := mul_le_max_corners ((x k : ℚ) : ℝ) ((x (k+2) : ℚ) : ℝ)
        ((s2 : ℚ) : ℝ) ((u2 : ℚ) : ℝ) x' y hxa hxb hys hyu
      have hM2_cast : ((M2_k : ℚ) : ℝ) =
          max (max (((x k : ℚ) : ℝ) * ((s2 : ℚ) : ℝ))
                   (((x k : ℚ) : ℝ) * ((u2 : ℚ) : ℝ)))
              (max (((x (k+2) : ℚ) : ℝ) * ((s2 : ℚ) : ℝ))
                   (((x (k+2) : ℚ) : ℝ) * ((u2 : ℚ) : ℝ))) := by
        push_cast [hM2_def]; rfl
      rw [show (((M2_k + ε : ℚ) : ℝ)) = ((M2_k : ℚ) : ℝ) + ((ε : ℚ) : ℝ) by push_cast; ring]
      rw [hM2_cast]
      have hε_pos_real : (0 : ℝ) < ((ε : ℚ) : ℝ) := by exact_mod_cast hε_pos
      linarith
  -- piece-LHS = f(gen (x k) (x (k+2))) ⊓ (g (gen s1 u1) ⊓ h (gen s2 u2))
  -- Want: ≤ C.add (C.mul f g) (C.mul f h) (gen p q).
  -- Find as term at index PQ_k in RHS's σiSup (with hadd_cond).
  have hRHS_term : (C.mul f g) (gen PQ_k.1.1 PQ_k.1.2) ⊓
      (C.mul f h) (gen PQ_k.2.1 PQ_k.2.2) ≤
      C.add (C.mul f g) (C.mul f h) (gen p q) := by
    rw [C.add_apply_gen]
    have hle := SigmaCompleteLattice.le_σiSup
      (fun (PQ : RealGen × RealGen) =>
        if AddCond (p, q) PQ
        then (C.mul f g) (gen PQ.1.1 PQ.1.2) ⊓ (C.mul f h) (gen PQ.2.1 PQ.2.2)
        else (⊥ : X)) PQ_k
    calc (C.mul f g) (gen PQ_k.1.1 PQ_k.1.2) ⊓ (C.mul f h) (gen PQ_k.2.1 PQ_k.2.2)
        = (if AddCond (p, q) PQ_k
            then (C.mul f g) (gen PQ_k.1.1 PQ_k.1.2) ⊓
                 (C.mul f h) (gen PQ_k.2.1 PQ_k.2.2)
            else (⊥ : X)) := (if_pos h_addcond).symm
      _ ≤ _ := hle
  -- piece-LHS ≤ (C.mul f g)(gen PQ_k.1) ⊓ (C.mul f h)(gen PQ_k.2).
  refine le_trans ?_ hRHS_term
  apply le_inf
  · -- piece ≤ (C.mul f g) (gen PQ_k.1.1 PQ_k.1.2).
    have hpiece_le_fg : f (gen (x k) (x (k + 2))) ⊓ (g (gen s1 u1) ⊓ h (gen s2 u2)) ≤
        f (gen (x k) (x (k + 2))) ⊓ g (gen s1 u1) := by
      have h1 : g (gen s1 u1) ⊓ h (gen s2 u2) ≤ g (gen s1 u1) := inf_le_left
      exact inf_le_inf_left _ h1
    rw [C.mul_apply_gen]
    have hle := SigmaCompleteLattice.le_σiSup
      (fun (rs' : RealGen × RealGen) =>
        if MulCond PQ_k.1 rs'
        then f (gen rs'.1.1 rs'.1.2) ⊓ g (gen rs'.2.1 rs'.2.2)
        else (⊥ : X))
      ((x k, x (k+2)), (s1, u1))
    calc f (gen (x k) (x (k + 2))) ⊓ (g (gen s1 u1) ⊓ h (gen s2 u2))
        ≤ f (gen (x k) (x (k + 2))) ⊓ g (gen s1 u1) := hpiece_le_fg
      _ = (if MulCond PQ_k.1 ((x k, x (k+2)), (s1, u1))
            then f (gen ((x k, x (k+2)), (s1, u1)).1.1 ((x k, x (k+2)), (s1, u1)).1.2) ⊓
                 g (gen ((x k, x (k+2)), (s1, u1)).2.1 ((x k, x (k+2)), (s1, u1)).2.2)
            else (⊥ : X)) := (if_pos h_mulcond_1).symm
      _ ≤ _ := hle
  · -- piece ≤ (C.mul f h) (gen PQ_k.2.1 PQ_k.2.2).
    have hpiece_le_fh : f (gen (x k) (x (k + 2))) ⊓ (g (gen s1 u1) ⊓ h (gen s2 u2)) ≤
        f (gen (x k) (x (k + 2))) ⊓ h (gen s2 u2) := by
      have h1 : g (gen s1 u1) ⊓ h (gen s2 u2) ≤ h (gen s2 u2) := inf_le_right
      exact inf_le_inf_left _ h1
    rw [C.mul_apply_gen]
    have hle := SigmaCompleteLattice.le_σiSup
      (fun (rs' : RealGen × RealGen) =>
        if MulCond PQ_k.2 rs'
        then f (gen rs'.1.1 rs'.1.2) ⊓ h (gen rs'.2.1 rs'.2.2)
        else (⊥ : X))
      ((x k, x (k+2)), (s2, u2))
    calc f (gen (x k) (x (k + 2))) ⊓ (g (gen s1 u1) ⊓ h (gen s2 u2))
        ≤ f (gen (x k) (x (k + 2))) ⊓ h (gen s2 u2) := hpiece_le_fh
      _ = (if MulCond PQ_k.2 ((x k, x (k+2)), (s2, u2))
            then f (gen ((x k, x (k+2)), (s2, u2)).1.1 ((x k, x (k+2)), (s2, u2)).1.2) ⊓
                 h (gen ((x k, x (k+2)), (s2, u2)).2.1 ((x k, x (k+2)), (s2, u2)).2.2)
            else (⊥ : X)) := (if_pos h_mulcond_2).symm
      _ ≤ _ := hle

/-! ### Q.6 — Associativity of `C.mul`

`C.mul (C.mul f g) h = C.mul f (C.mul g h)`.

**Strategy**: prove the LHS-direction inequality `(f * g) * h ≤ f * (g * h)`.
The reverse direction follows from `mul_comm` (no separate proof needed):
`f * (g * h) = (g * h) * f = (h * g) * f ≤ h * (g * f) = h * (f * g) = (f * g) * h`,
using two `mul_comm` flips, an inner `mul_comm`, and one application of the
LHS-direction lemma at permuted arguments `(h, g, f)`.

**LHS-direction proof** (inline below): for each LHS index
`(rs, r's)` with `MulCond (p, q) rs ∧ MulCond rs.1 r's` (i.e., the value is
`f(gen r's.1.1 r's.1.2) ⊓ g(gen r's.2.1 r's.2.2) ⊓ h(gen rs.2.1 rs.2.2)`),
embed into the symmetric RHS via:
- Outer index `((r's.1.1, r's.1.2), (S, U))`, inner `((r's.2.1, r's.2.2),
  (rs.2.1, rs.2.2))`.
- `m_yz, M_yz` := min/max of the 4 corner products `r's.2.{j} * rs.2.{k}`.
- `B` := `max(1, |r's.1.1|, |r's.1.2|)`.
- For each `ξ ∈ {r's.1.1, r's.1.2}`, the values `ξ * m_yz` and `ξ * M_yz` are
  in `(p, q)` strictly (4-way case split on which yz-corner achieves m_yz/M_yz,
  reducing each to a triple-product bound).
- `δ` := min slack of the 4 anchors `ξ * m_yz, ξ * M_yz` to either side of
  `(p, q)`. `ε := δ / (2*B + 2)`. `S := m_yz - ε, U := M_yz + ε`.
- Outer cond verifies via `min_corners_le_mul`/`mul_le_max_corners` + each
  outer corner is within `B*ε ≤ δ/2` of an anchor.
- Inner cond verifies via `min_corners_le_mul`/`mul_le_max_corners` + `S < m_yz`. -/

private lemma mul_assoc_le {X : Type u} [SigmaFrame X] (f g h : C X) :
    C.mul (C.mul f g) h ≤ C.mul f (C.mul g h) := by
  classical
  apply Reals.hom_le_of_gen
  intro p q
  rw [C.mul_apply_gen, C.mul_apply_gen]
  apply SigmaCompleteLattice.σiSup_le
  intro rs
  by_cases hOut : MulCond (p, q) rs
  swap
  · simp [hOut]
  rw [if_pos hOut, C.mul_apply_gen, SigmaCompleteLattice.σiSup_inf_eq]
  apply SigmaCompleteLattice.σiSup_le
  intro r's
  by_cases hIn : MulCond rs.1 r's
  swap
  · rw [if_neg hIn, bot_inf_eq]; exact bot_le
  rw [if_pos hIn]
  -- Goal: f(gen r's.1.1 r's.1.2) ⊓ g(gen r's.2.1 r's.2.2) ⊓ h(gen rs.2.1 rs.2.2)
  --     ≤ σiSup (fun rs' => if MulCond (p, q) rs' then f(gen rs'.1) ⊓ (C.mul g h)(gen rs'.2) else ⊥)
  -- Degeneracy handling: if any of the 3 inner rects is degenerate, term is ⊥.
  by_cases hxdeg : r's.1.2 ≤ r's.1.1
  · have : f (gen r's.1.1 r's.1.2) = ⊥ := by
      rw [gen_eq_bot_of_ge hxdeg, SigmaFrameHom.map_bot]
    rw [this, bot_inf_eq, bot_inf_eq]; exact bot_le
  by_cases hydeg : r's.2.2 ≤ r's.2.1
  · have : g (gen r's.2.1 r's.2.2) = ⊥ := by
      rw [gen_eq_bot_of_ge hydeg, SigmaFrameHom.map_bot]
    rw [this, inf_bot_eq, bot_inf_eq]; exact bot_le
  by_cases hzdeg : rs.2.2 ≤ rs.2.1
  · have : h (gen rs.2.1 rs.2.2) = ⊥ := by
      rw [gen_eq_bot_of_ge hzdeg, SigmaFrameHom.map_bot]
    rw [this, inf_bot_eq]; exact bot_le
  push_neg at hxdeg hydeg hzdeg
  have hxlt : (r's.1.1 : ℝ) ≤ r's.1.2 := by exact_mod_cast hxdeg.le
  have hylt : (r's.2.1 : ℝ) ≤ r's.2.2 := by exact_mod_cast hydeg.le
  have hzlt : (rs.2.1 : ℝ) ≤ rs.2.2 := by exact_mod_cast hzdeg.le
  -- Triple-product bound: for (x, y, z) in 3D rect, p < x*y*z < q.
  have h_triple : ∀ x y z : ℝ,
      (r's.1.1 : ℝ) ≤ x → x ≤ r's.1.2 →
      (r's.2.1 : ℝ) ≤ y → y ≤ r's.2.2 →
      (rs.2.1 : ℝ) ≤ z → z ≤ rs.2.2 →
      (p : ℝ) < x * y * z ∧ x * y * z < (q : ℝ) := by
    intro x y z hx1 hx2 hy1 hy2 hz1 hz2
    obtain ⟨hxy_lo, hxy_hi⟩ := hIn x y hx1 hx2 hy1 hy2
    exact hOut (x * y) z hxy_lo.le hxy_hi.le hz1 hz2
  -- Setup m_yz, M_yz, B.
  set m_yz : ℚ := min (min (r's.2.1 * rs.2.1) (r's.2.1 * rs.2.2))
                       (min (r's.2.2 * rs.2.1) (r's.2.2 * rs.2.2)) with hm_def
  set M_yz : ℚ := max (max (r's.2.1 * rs.2.1) (r's.2.1 * rs.2.2))
                       (max (r's.2.2 * rs.2.1) (r's.2.2 * rs.2.2)) with hM_def
  set B : ℚ := max 1 (max |r's.1.1| |r's.1.2|) with hB_def
  have hB_pos : (0 : ℚ) < B := by
    rw [hB_def]; exact lt_of_lt_of_le (by norm_num) (le_max_left _ _)
  have hB_nonneg : (0 : ℚ) ≤ B := hB_pos.le
  have h_r's11_abs_le_B : |r's.1.1| ≤ B := by
    rw [hB_def]; exact (le_max_left _ _).trans (le_max_right _ _)
  have h_r's12_abs_le_B : |r's.1.2| ≤ B := by
    rw [hB_def]; exact (le_max_right _ _).trans (le_max_right _ _)
  -- Bound r's.1.{i} (real) by ±B.
  have h_xi_abs_le : ∀ ξ : ℝ, (r's.1.1 : ℝ) ≤ ξ → ξ ≤ r's.1.2 → |ξ| ≤ (B : ℝ) := by
    intro ξ h1 h2
    have hL : -(B : ℝ) ≤ ξ := by
      have h_neg_B : -(B : ℝ) ≤ ((r's.1.1 : ℚ) : ℝ) := by
        have habs : (-|r's.1.1| : ℚ) ≤ r's.1.1 := neg_abs_le _
        have : -(B : ℚ) ≤ r's.1.1 :=
          (neg_le_neg h_r's11_abs_le_B).trans habs
        exact_mod_cast this
      exact h_neg_B.trans h1
    have hR : ξ ≤ (B : ℝ) := by
      have hr's12_le_B : ((r's.1.2 : ℚ) : ℝ) ≤ (B : ℝ) := by
        have habs : (r's.1.2 : ℚ) ≤ |r's.1.2| := le_abs_self _
        have : (r's.1.2 : ℚ) ≤ B := habs.trans h_r's12_abs_le_B
        exact_mod_cast this
      exact h2.trans hr's12_le_B
    exact abs_le.mpr ⟨hL, hR⟩
  -- Anchor bound: for any ξ ∈ x-rect (real) and yz-corner (yc, zc), p < ξ*yc*zc < q.
  have h_anchor : ∀ (ξ : ℝ) (yc zc : ℚ),
      (r's.1.1 : ℝ) ≤ ξ → ξ ≤ r's.1.2 →
      (yc = r's.2.1 ∨ yc = r's.2.2) →
      (zc = rs.2.1 ∨ zc = rs.2.2) →
      (p : ℝ) < ξ * yc * zc ∧ ξ * yc * zc < (q : ℝ) := by
    intro ξ yc zc hξ1 hξ2 hyc hzc
    apply h_triple ξ yc zc hξ1 hξ2
    · rcases hyc with rfl | rfl
      · exact le_refl _
      · exact hylt
    · rcases hyc with rfl | rfl
      · exact hylt
      · exact le_refl _
    · rcases hzc with rfl | rfl
      · exact le_refl _
      · exact hzlt
    · rcases hzc with rfl | rfl
      · exact hzlt
      · exact le_refl _
  -- Bound: for any ξ ∈ x-rect (real), p < ξ * m_yz < q. 4-way case split on m_yz.
  have h_xi_m_in_pq : ∀ ξ : ℝ, (r's.1.1 : ℝ) ≤ ξ → ξ ≤ r's.1.2 →
      (p : ℝ) < ξ * m_yz ∧ ξ * m_yz < (q : ℝ) := by
    intro ξ hξ1 hξ2
    rcases le_or_lt (min (r's.2.1 * rs.2.1) (r's.2.1 * rs.2.2))
                    (min (r's.2.2 * rs.2.1) (r's.2.2 * rs.2.2)) with h1 | h1
    · have hm1 : m_yz = min (r's.2.1 * rs.2.1) (r's.2.1 * rs.2.2) := by
        rw [hm_def, min_eq_left h1]
      rcases le_or_lt (r's.2.1 * rs.2.1) (r's.2.1 * rs.2.2) with h2 | h2
      · have hm : m_yz = r's.2.1 * rs.2.1 := by rw [hm1, min_eq_left h2]
        have hresult := h_anchor ξ r's.2.1 rs.2.1 hξ1 hξ2 (Or.inl rfl) (Or.inl rfl)
        rw [hm]; push_cast
        rw [show (ξ * ((r's.2.1 : ℝ) * (rs.2.1 : ℝ)) = ξ * r's.2.1 * rs.2.1) from by ring]
        exact hresult
      · have hm : m_yz = r's.2.1 * rs.2.2 := by rw [hm1, min_eq_right h2.le]
        have hresult := h_anchor ξ r's.2.1 rs.2.2 hξ1 hξ2 (Or.inl rfl) (Or.inr rfl)
        rw [hm]; push_cast
        rw [show (ξ * ((r's.2.1 : ℝ) * (rs.2.2 : ℝ)) = ξ * r's.2.1 * rs.2.2) from by ring]
        exact hresult
    · have hm1 : m_yz = min (r's.2.2 * rs.2.1) (r's.2.2 * rs.2.2) := by
        rw [hm_def, min_eq_right h1.le]
      rcases le_or_lt (r's.2.2 * rs.2.1) (r's.2.2 * rs.2.2) with h2 | h2
      · have hm : m_yz = r's.2.2 * rs.2.1 := by rw [hm1, min_eq_left h2]
        have hresult := h_anchor ξ r's.2.2 rs.2.1 hξ1 hξ2 (Or.inr rfl) (Or.inl rfl)
        rw [hm]; push_cast
        rw [show (ξ * ((r's.2.2 : ℝ) * (rs.2.1 : ℝ)) = ξ * r's.2.2 * rs.2.1) from by ring]
        exact hresult
      · have hm : m_yz = r's.2.2 * rs.2.2 := by rw [hm1, min_eq_right h2.le]
        have hresult := h_anchor ξ r's.2.2 rs.2.2 hξ1 hξ2 (Or.inr rfl) (Or.inr rfl)
        rw [hm]; push_cast
        rw [show (ξ * ((r's.2.2 : ℝ) * (rs.2.2 : ℝ)) = ξ * r's.2.2 * rs.2.2) from by ring]
        exact hresult
  -- Bound: for any ξ ∈ x-rect (real), p < ξ * M_yz < q. Symmetric to h_xi_m_in_pq.
  have h_xi_M_in_pq : ∀ ξ : ℝ, (r's.1.1 : ℝ) ≤ ξ → ξ ≤ r's.1.2 →
      (p : ℝ) < ξ * M_yz ∧ ξ * M_yz < (q : ℝ) := by
    intro ξ hξ1 hξ2
    rcases le_or_lt (max (r's.2.1 * rs.2.1) (r's.2.1 * rs.2.2))
                    (max (r's.2.2 * rs.2.1) (r's.2.2 * rs.2.2)) with h1 | h1
    · have hM1 : M_yz = max (r's.2.2 * rs.2.1) (r's.2.2 * rs.2.2) := by
        rw [hM_def, max_eq_right h1]
      rcases le_or_lt (r's.2.2 * rs.2.1) (r's.2.2 * rs.2.2) with h2 | h2
      · have hM : M_yz = r's.2.2 * rs.2.2 := by rw [hM1, max_eq_right h2]
        have hresult := h_anchor ξ r's.2.2 rs.2.2 hξ1 hξ2 (Or.inr rfl) (Or.inr rfl)
        rw [hM]; push_cast
        rw [show (ξ * ((r's.2.2 : ℝ) * (rs.2.2 : ℝ)) = ξ * r's.2.2 * rs.2.2) from by ring]
        exact hresult
      · have hM : M_yz = r's.2.2 * rs.2.1 := by rw [hM1, max_eq_left h2.le]
        have hresult := h_anchor ξ r's.2.2 rs.2.1 hξ1 hξ2 (Or.inr rfl) (Or.inl rfl)
        rw [hM]; push_cast
        rw [show (ξ * ((r's.2.2 : ℝ) * (rs.2.1 : ℝ)) = ξ * r's.2.2 * rs.2.1) from by ring]
        exact hresult
    · have hM1 : M_yz = max (r's.2.1 * rs.2.1) (r's.2.1 * rs.2.2) := by
        rw [hM_def, max_eq_left h1.le]
      rcases le_or_lt (r's.2.1 * rs.2.1) (r's.2.1 * rs.2.2) with h2 | h2
      · have hM : M_yz = r's.2.1 * rs.2.2 := by rw [hM1, max_eq_right h2]
        have hresult := h_anchor ξ r's.2.1 rs.2.2 hξ1 hξ2 (Or.inl rfl) (Or.inr rfl)
        rw [hM]; push_cast
        rw [show (ξ * ((r's.2.1 : ℝ) * (rs.2.2 : ℝ)) = ξ * r's.2.1 * rs.2.2) from by ring]
        exact hresult
      · have hM : M_yz = r's.2.1 * rs.2.1 := by rw [hM1, max_eq_left h2.le]
        have hresult := h_anchor ξ r's.2.1 rs.2.1 hξ1 hξ2 (Or.inl rfl) (Or.inl rfl)
        rw [hM]; push_cast
        rw [show (ξ * ((r's.2.1 : ℝ) * (rs.2.1 : ℝ)) = ξ * r's.2.1 * rs.2.1) from by ring]
        exact hresult
  -- Compute slack δ over 4 anchors, then ε.
  have h11m := h_xi_m_in_pq r's.1.1 (le_refl _) hxlt
  have h12m := h_xi_m_in_pq r's.1.2 hxlt (le_refl _)
  have h11M := h_xi_M_in_pq r's.1.1 (le_refl _) hxlt
  have h12M := h_xi_M_in_pq r's.1.2 hxlt (le_refl _)
  -- Slacks: each anchor a satisfies p < a < q. δ_min := min over (a - p) and (q - a).
  -- Pick rational δ > 0 with B*δ < min(slacks)/2.
  -- For convenience pick δ via real then approximate.
  set MIN_anchor : ℝ := min (min ((r's.1.1 : ℝ) * m_yz) ((r's.1.2 : ℝ) * m_yz))
                            (min ((r's.1.1 : ℝ) * M_yz) ((r's.1.2 : ℝ) * M_yz)) with hMINa_def
  set MAX_anchor : ℝ := max (max ((r's.1.1 : ℝ) * m_yz) ((r's.1.2 : ℝ) * m_yz))
                            (max ((r's.1.1 : ℝ) * M_yz) ((r's.1.2 : ℝ) * M_yz)) with hMAXa_def
  have hMINa_gt_p : (p : ℝ) < MIN_anchor := by
    rw [hMINa_def]
    exact lt_min (lt_min h11m.1 h12m.1) (lt_min h11M.1 h12M.1)
  have hMAXa_lt_q : MAX_anchor < (q : ℝ) := by
    rw [hMAXa_def]
    exact max_lt (max_lt h11m.2 h12m.2) (max_lt h11M.2 h12M.2)
  -- Pick rational ε > 0 with B*ε < min(MIN_anchor - p, q - MAX_anchor) / 2.
  have h_slack_real_pos : (0 : ℝ) < min (MIN_anchor - p) (q - MAX_anchor) := by
    apply lt_min <;> linarith
  obtain ⟨δ_rat, hδ_pos_rat, hδ_lt_real⟩ : ∃ δ : ℚ, (0 : ℚ) < δ ∧
      (B : ℝ) * δ < min (MIN_anchor - p) (q - MAX_anchor) / 2 := by
    have hB_real_pos : (0 : ℝ) < (B : ℝ) := by exact_mod_cast hB_pos
    have h_target_pos : (0 : ℝ) <
        min (MIN_anchor - p) (q - MAX_anchor) / (2 * (B : ℝ)) := by positivity
    obtain ⟨δ, hδ1, hδ2⟩ := exists_rat_btwn h_target_pos
    refine ⟨δ, by exact_mod_cast hδ1, ?_⟩
    have h_step : (B : ℝ) * δ < (B : ℝ) *
        (min (MIN_anchor - p) (q - MAX_anchor) / (2 * (B : ℝ))) :=
      mul_lt_mul_of_pos_left hδ2 hB_real_pos
    have h_simplify : (B : ℝ) * (min (MIN_anchor - p) (q - MAX_anchor) / (2 * (B : ℝ))) =
        min (MIN_anchor - p) (q - MAX_anchor) / 2 := by
      field_simp
    rw [h_simplify] at h_step
    exact h_step
  set ε : ℚ := δ_rat with hε_def
  have hε_pos : (0 : ℚ) < ε := hδ_pos_rat
  have hBε_lt_real : (B : ℝ) * ε < min (MIN_anchor - p) (q - MAX_anchor) / 2 := hδ_lt_real
  set S : ℚ := m_yz - ε with hS_def
  set U : ℚ := M_yz + ε with hU_def
  -- Verify INNER cond: MulCond (S, U) ((r's.2.1, r's.2.2), (rs.2.1, rs.2.2)).
  have h_inner_cond : MulCond (S, U) ((r's.2.1, r's.2.2), (rs.2.1, rs.2.2)) := by
    intro y z hy1 hy2 hz1 hz2
    have hm_le_yz : (m_yz : ℝ) ≤ y * z := by
      have h := min_corners_le_mul r's.2.1 r's.2.2 rs.2.1 rs.2.2 y z hy1 hy2 hz1 hz2
      rw [hm_def]; push_cast; exact h
    have hyz_le_M : y * z ≤ (M_yz : ℝ) := by
      have h := mul_le_max_corners r's.2.1 r's.2.2 rs.2.1 rs.2.2 y z hy1 hy2 hz1 hz2
      rw [hM_def]; push_cast; exact h
    constructor
    · -- S < y * z
      change ((S : ℚ) : ℝ) < y * z
      rw [hS_def]; push_cast
      have : ((m_yz - ε : ℚ) : ℝ) = (m_yz : ℝ) - ε := by push_cast; ring
      have hε_real_pos : (0 : ℝ) < ε := by exact_mod_cast hε_pos
      linarith
    · -- y * z < U
      change y * z < ((U : ℚ) : ℝ)
      rw [hU_def]; push_cast
      have hε_real_pos : (0 : ℝ) < ε := by exact_mod_cast hε_pos
      linarith
  -- Verify OUTER cond: MulCond (p, q) ((r's.1.1, r's.1.2), (S, U)).
  have h_outer_cond : MulCond (p, q) ((r's.1.1, r's.1.2), (S, U)) := by
    intro x w hx1 hx2 hw1 hw2
    -- Bound: |x| ≤ B (real), so |x * (m_yz - w)| ≤ B * |m_yz - w| ≤ B * ε if w near m_yz...
    -- Approach: bound x*w via min_corners_le_mul + check 4 corners.
    -- 4 corners: r's.1.{i} * S, r's.1.{i} * U.
    -- Each is within B*ε of an anchor (r's.1.{i} * m_yz or r's.1.{i} * M_yz).
    -- Anchors are in (p + δ_p, q - δ_q), and B*ε < δ/2.
    have hSr : ((S : ℚ) : ℝ) = (m_yz : ℝ) - ε := by rw [hS_def]; push_cast; ring
    have hUr : ((U : ℚ) : ℝ) = (M_yz : ℝ) + ε := by rw [hU_def]; push_cast; ring
    have hε_real_pos : (0 : ℝ) < ε := by exact_mod_cast hε_pos
    have h_x_abs : |x| ≤ (B : ℝ) := h_xi_abs_le x hx1 hx2
    -- For each corner of (r's.1, [S, U]), bound via anchor + ε term.
    -- Corner1: r's.1.1 * S. Bound: |r's.1.1 * S - r's.1.1 * m_yz| ≤ |r's.1.1| * ε ≤ B*ε.
    have h_corner_bound : ∀ (ξ : ℝ) (η anchor : ℝ),
        |ξ| ≤ (B : ℝ) → |η - anchor| ≤ ε →
        |ξ * η - ξ * anchor| ≤ (B : ℝ) * ε := by
      intro ξ η anchor hξ hη
      rw [show ξ * η - ξ * anchor = ξ * (η - anchor) from by ring, abs_mul]
      exact mul_le_mul hξ hη (abs_nonneg _) (by exact_mod_cast hB_nonneg)
    have h_S_anchor : |((S : ℚ) : ℝ) - (m_yz : ℝ)| ≤ (ε : ℝ) := by
      rw [hSr]; rw [show ((m_yz : ℝ) - ε - m_yz : ℝ) = -ε from by ring, abs_neg, abs_of_pos hε_real_pos]
    have h_U_anchor : |((U : ℚ) : ℝ) - (M_yz : ℝ)| ≤ (ε : ℝ) := by
      rw [hUr]; rw [show ((M_yz : ℝ) + ε - M_yz : ℝ) = ε from by ring, abs_of_pos hε_real_pos]
    -- min/max corners of (r's.1, [S, U]).
    have h_min_corners : min (min ((r's.1.1 : ℝ) * S) ((r's.1.1 : ℝ) * U))
                              (min ((r's.1.2 : ℝ) * S) ((r's.1.2 : ℝ) * U)) ≤ x * w := by
      have h_real := min_corners_le_mul (r's.1.1 : ℝ) (r's.1.2 : ℝ)
                          ((S : ℚ) : ℝ) ((U : ℚ) : ℝ) x w hx1 hx2 hw1 hw2
      exact h_real
    have h_max_corners : x * w ≤ max (max ((r's.1.1 : ℝ) * S) ((r's.1.1 : ℝ) * U))
                              (max ((r's.1.2 : ℝ) * S) ((r's.1.2 : ℝ) * U)) := by
      exact mul_le_max_corners (r's.1.1 : ℝ) (r's.1.2 : ℝ) ((S : ℚ) : ℝ) ((U : ℚ) : ℝ)
                              x w hx1 hx2 hw1 hw2
    -- Bound each of the 4 corners: each ∈ (p, q) strictly.
    -- Corner: r's.1.{i} * S ∈ (anchor_im - B*ε, anchor_im + B*ε), anchor_im ∈ [MIN_anchor, MAX_anchor].
    -- Slack: anchor - p ≥ MIN_anchor - p ≥ 2*B*ε. So corner > p. Similarly < q.
    have h_x11_abs : |((r's.1.1 : ℚ) : ℝ)| ≤ (B : ℝ) := by exact_mod_cast h_r's11_abs_le_B
    have h_x12_abs : |((r's.1.2 : ℚ) : ℝ)| ≤ (B : ℝ) := by exact_mod_cast h_r's12_abs_le_B
    have h_diff_11_S := h_corner_bound (r's.1.1 : ℝ) S m_yz h_x11_abs h_S_anchor
    have h_diff_11_U := h_corner_bound (r's.1.1 : ℝ) U M_yz h_x11_abs h_U_anchor
    have h_diff_12_S := h_corner_bound (r's.1.2 : ℝ) S m_yz h_x12_abs h_S_anchor
    have h_diff_12_U := h_corner_bound (r's.1.2 : ℝ) U M_yz h_x12_abs h_U_anchor
    have hBε_real : (0 : ℝ) ≤ (B : ℝ) * ε := by positivity
    have hMINa_le_anchor11m : MIN_anchor ≤ (r's.1.1 : ℝ) * m_yz := by
      rw [hMINa_def]; exact (min_le_left _ _).trans (min_le_left _ _)
    have hMINa_le_anchor12m : MIN_anchor ≤ (r's.1.2 : ℝ) * m_yz := by
      rw [hMINa_def]; exact (min_le_left _ _).trans (min_le_right _ _)
    have hMINa_le_anchor11M : MIN_anchor ≤ (r's.1.1 : ℝ) * M_yz := by
      rw [hMINa_def]; exact (min_le_right _ _).trans (min_le_left _ _)
    have hMINa_le_anchor12M : MIN_anchor ≤ (r's.1.2 : ℝ) * M_yz := by
      rw [hMINa_def]; exact (min_le_right _ _).trans (min_le_right _ _)
    have hanchor11m_le_MAXa : (r's.1.1 : ℝ) * m_yz ≤ MAX_anchor := by
      rw [hMAXa_def]; exact (le_max_left _ _).trans (le_max_left _ _)
    have hanchor12m_le_MAXa : (r's.1.2 : ℝ) * m_yz ≤ MAX_anchor := by
      rw [hMAXa_def]; exact (le_max_right _ _).trans (le_max_left _ _)
    have hanchor11M_le_MAXa : (r's.1.1 : ℝ) * M_yz ≤ MAX_anchor := by
      rw [hMAXa_def]; exact (le_max_left _ _).trans (le_max_right _ _)
    have hanchor12M_le_MAXa : (r's.1.2 : ℝ) * M_yz ≤ MAX_anchor := by
      rw [hMAXa_def]; exact (le_max_right _ _).trans (le_max_right _ _)
    -- Slack: MIN_anchor - p ≥ 2*B*ε  AND  q - MAX_anchor ≥ 2*B*ε.
    have hslack_p : (B : ℝ) * ε < (MIN_anchor - p) / 2 := by
      have := hBε_lt_real
      have hmin_le : min (MIN_anchor - p) (q - MAX_anchor) ≤ MIN_anchor - p := min_le_left _ _
      linarith
    have hslack_q : (B : ℝ) * ε < (q - MAX_anchor) / 2 := by
      have := hBε_lt_real
      have hmin_le : min (MIN_anchor - p) (q - MAX_anchor) ≤ q - MAX_anchor := min_le_right _ _
      linarith
    -- For each corner, prove p < corner < q.
    have h_each_corner : ∀ corner_val anchor_val : ℝ,
        |corner_val - anchor_val| ≤ (B : ℝ) * ε →
        MIN_anchor ≤ anchor_val → anchor_val ≤ MAX_anchor →
        (p : ℝ) < corner_val ∧ corner_val < (q : ℝ) := by
      intro cv av hdiff hav_lo hav_hi
      have habs : |cv - av| ≤ (B : ℝ) * ε := hdiff
      have h_pos : -((B : ℝ) * ε) ≤ cv - av := (neg_le_of_abs_le habs).trans (le_of_eq rfl)
      have h_neg : cv - av ≤ (B : ℝ) * ε := le_of_abs_le habs
      refine ⟨?_, ?_⟩
      · have h1 : (p : ℝ) < MIN_anchor - 2 * ((B : ℝ) * ε) + 2 * ((B : ℝ) * ε) := by linarith
        have h2 : MIN_anchor ≤ av := hav_lo
        have h3 : av - (B : ℝ) * ε ≤ cv := by linarith
        linarith
      · have h2 : av ≤ MAX_anchor := hav_hi
        have h3 : cv ≤ av + (B : ℝ) * ε := by linarith
        linarith
    have h_11_S := h_each_corner ((r's.1.1 : ℝ) * S) ((r's.1.1 : ℝ) * m_yz) h_diff_11_S
                                 hMINa_le_anchor11m hanchor11m_le_MAXa
    have h_11_U := h_each_corner ((r's.1.1 : ℝ) * U) ((r's.1.1 : ℝ) * M_yz) h_diff_11_U
                                 hMINa_le_anchor11M hanchor11M_le_MAXa
    have h_12_S := h_each_corner ((r's.1.2 : ℝ) * S) ((r's.1.2 : ℝ) * m_yz) h_diff_12_S
                                 hMINa_le_anchor12m hanchor12m_le_MAXa
    have h_12_U := h_each_corner ((r's.1.2 : ℝ) * U) ((r's.1.2 : ℝ) * M_yz) h_diff_12_U
                                 hMINa_le_anchor12M hanchor12M_le_MAXa
    -- Combine: the min of the 4 corners > p, max < q.
    have h_min_gt_p : (p : ℝ) <
        min (min ((r's.1.1 : ℝ) * S) ((r's.1.1 : ℝ) * U))
            (min ((r's.1.2 : ℝ) * S) ((r's.1.2 : ℝ) * U)) := by
      apply lt_min <;> apply lt_min
      · exact h_11_S.1
      · exact h_11_U.1
      · exact h_12_S.1
      · exact h_12_U.1
    have h_max_lt_q :
        max (max ((r's.1.1 : ℝ) * S) ((r's.1.1 : ℝ) * U))
            (max ((r's.1.2 : ℝ) * S) ((r's.1.2 : ℝ) * U)) < (q : ℝ) := by
      apply max_lt <;> apply max_lt
      · exact h_11_S.2
      · exact h_11_U.2
      · exact h_12_S.2
      · exact h_12_U.2
    refine ⟨?_, ?_⟩
    · exact lt_of_lt_of_le h_min_gt_p h_min_corners
    · exact lt_of_le_of_lt h_max_corners h_max_lt_q
  -- Bound the LHS term by the RHS σiSup.
  -- g(...) ⊓ h(...) ≤ (C.mul g h)(gen S U) by inner cond.
  have h_gh_le : g (gen r's.2.1 r's.2.2) ⊓ h (gen rs.2.1 rs.2.2) ≤
      C.mul g h (gen S U) := by
    rw [C.mul_apply_gen]
    have hle := SigmaCompleteLattice.le_σiSup
      (fun (rs' : RealGen × RealGen) =>
        if MulCond (S, U) rs'
        then g (gen rs'.1.1 rs'.1.2) ⊓ h (gen rs'.2.1 rs'.2.2)
        else (⊥ : X)) ((r's.2.1, r's.2.2), (rs.2.1, rs.2.2))
    calc g (gen r's.2.1 r's.2.2) ⊓ h (gen rs.2.1 rs.2.2)
        = (if MulCond (S, U) ((r's.2.1, r's.2.2), (rs.2.1, rs.2.2))
            then g (gen ((r's.2.1, r's.2.2),
                        (rs.2.1, rs.2.2)).1.1
                      ((r's.2.1, r's.2.2), (rs.2.1, rs.2.2)).1.2) ⊓
              h (gen ((r's.2.1, r's.2.2), (rs.2.1, rs.2.2)).2.1
                    ((r's.2.1, r's.2.2), (rs.2.1, rs.2.2)).2.2)
            else (⊥ : X)) := (if_pos h_inner_cond).symm
      _ ≤ _ := hle
  have hle_outer := SigmaCompleteLattice.le_σiSup
    (fun (rs' : RealGen × RealGen) =>
      if MulCond (p, q) rs'
      then f (gen rs'.1.1 rs'.1.2) ⊓ C.mul g h (gen rs'.2.1 rs'.2.2)
      else (⊥ : X)) ((r's.1.1, r's.1.2), (S, U))
  calc f (gen r's.1.1 r's.1.2) ⊓ g (gen r's.2.1 r's.2.2) ⊓ h (gen rs.2.1 rs.2.2)
      = f (gen r's.1.1 r's.1.2) ⊓
        (g (gen r's.2.1 r's.2.2) ⊓ h (gen rs.2.1 rs.2.2)) := inf_assoc _ _ _
    _ ≤ f (gen r's.1.1 r's.1.2) ⊓ C.mul g h (gen S U) :=
        inf_le_inf_left _ h_gh_le
    _ = (if MulCond (p, q) ((r's.1.1, r's.1.2), (S, U))
          then f (gen ((r's.1.1, r's.1.2), (S, U)).1.1
                    ((r's.1.1, r's.1.2), (S, U)).1.2) ⊓
            C.mul g h (gen ((r's.1.1, r's.1.2), (S, U)).2.1
                          ((r's.1.1, r's.1.2), (S, U)).2.2)
          else (⊥ : X)) := (if_pos h_outer_cond).symm
    _ ≤ _ := hle_outer

/-- **Q.6 — Associativity of `C.mul`**: `C.mul (C.mul f g) h = C.mul f (C.mul g h)`.

The reverse direction follows from `mul_assoc_le` + commutativity:
`f * (g * h) = (g * h) * f = (h * g) * f ≤ h * (g * f) = h * (f * g) = (f * g) * h`. -/
theorem mul_assoc' (f g h : C X) :
    C.mul (C.mul f g) h = C.mul f (C.mul g h) := by
  apply le_antisymm
  · exact mul_assoc_le f g h
  · -- f * (g * h) ≤ (f * g) * h via comm + mul_assoc_le (h, g, f).
    calc C.mul f (C.mul g h)
        = C.mul (C.mul g h) f := C.mul_comm f (C.mul g h)
      _ = C.mul (C.mul h g) f := by rw [C.mul_comm g h]
      _ ≤ C.mul h (C.mul g f) := mul_assoc_le h g f
      _ = C.mul h (C.mul f g) := by rw [C.mul_comm g f]
      _ = C.mul (C.mul f g) h := C.mul_comm h (C.mul f g)

/-! ### Q.5 — Combined: full distributivity equality + notation lemmas + `Distrib` -/

/-- **Q.5 distributivity (left)**: `C.mul f (C.add g h) = C.add (C.mul f g) (C.mul f h)`. -/
theorem mul_add_distrib (f g h : C X) :
    C.mul f (C.add g h) = C.add (C.mul f g) (C.mul f h) := by
  apply Reals.hom_ext
  intro p q
  exact le_antisymm (mul_add_le_add_mul f g h p q) (add_mul_le_mul_add f g h p q)

/-- Right distributivity follows from left + commutativity of `*`. -/
theorem add_mul_distrib (f g h : C X) :
    C.mul (C.add f g) h = C.add (C.mul f h) (C.mul g h) := by
  rw [C.mul_comm, mul_add_distrib, C.mul_comm h f, C.mul_comm h g]

/-- **Notation form (left)**: `f * (g + h) = f * g + f * h`. -/
theorem mul_add' (f g h : C X) : f * (g + h) = f * g + f * h := mul_add_distrib f g h

/-- **Notation form (right)**: `(f + g) * h = f * h + g * h`. -/
theorem add_mul' (f g h : C X) : (f + g) * h = f * h + g * h := add_mul_distrib f g h

/-- `Distrib` instance: both left and right distributivity. Combined with `Mul`,
`Add`, `MulZeroClass` etc., this gives the algebraic core for a (semi)ring. -/
noncomputable instance : Distrib (C X) where
  mul := C.mul
  add := C.add
  left_distrib := mul_add'
  right_distrib := add_mul'

/-! ### Q.6 — `CommRing (C X)` instance

With `add_assoc'`, `mul_assoc'`, `mul_comm'`, distributivity, and `MulZeroClass`
all in place, register `CommRing (C X)` directly. This auto-derives `Monoid`,
`CommMonoid`, `Semiring`, `CommSemiring`, `Ring`, `NonUnitalRing`,
`NonUnitalCommRing`, etc. as parent classes, unlocking Mathlib's full
ring-tactic toolchain (`ring`, `ring_nf`, `linear_combination`). -/
noncomputable instance : CommRing (C X) where
  add := (· + ·)
  add_assoc := add_assoc_notation
  zero := 0
  zero_add := zero_add
  add_zero := add_zero
  nsmul := nsmulRec
  neg := (- ·)
  sub := (· - ·)
  sub_eq_add_neg := sub_eq_add_neg
  zsmul := zsmulRec
  neg_add_cancel := neg_add_cancel_notation
  add_comm := add_comm_notation
  mul := (· * ·)
  mul_assoc := mul_assoc'
  one := 1
  one_mul := one_mul'
  mul_one := mul_one'
  left_distrib := mul_add'
  right_distrib := add_mul'
  zero_mul := zero_mul'
  mul_zero := mul_zero'
  mul_comm := mul_comm'

end C

end Reals
