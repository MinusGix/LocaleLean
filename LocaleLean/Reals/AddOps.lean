/-
Copyright (c) 2026 LocaleLean contributors. All rights reserved.
Released under Apache 2.0 license.
-/
import LocaleLean.Reals.Add
import LocaleLean.Reals.Continuous
import LocaleLean.Reals.Neg

/-!
# Operations on pointfree addition: classical bridge, commutativity, C(X).add

**Session 6**. Three validations of `Reals.addHom : Reals →σ Reals ⊗σ Reals`
plus the induced binary-addition operation on `C X = Reals →σ X`.

## Main definitions

* `Reals.continuousAdd` — `+ : ℝ × ℝ → ℝ` packaged as a `ContinuousMap`.
* `Reals.addOpens` — the preimage hom `Opens ℝ →σ Opens (ℝ × ℝ)` of classical `+`.
* `Reals.addClassical` — the classical preimage hom `Reals →σ Opens (ℝ × ℝ)`.

## Main results

* `Reals.toOpensProd_comp_addHom : toOpensProd.comp addHom = addClassical` —
  the pointfree `addHom` spatializes to the classical preimage hom.
-/

universe u v

open TopologicalSpace SigmaFrame
open scoped SigmaFrame

namespace Reals

/-! ### Density helper

Given `p < x + y < q` in ℝ, rational density lets us bracket `x` and `y` by
rationals whose sums satisfy the tube condition `AddCond (p, q)`. Used for
both the classical bridge (⊇ direction) and `C.add_ofReal_ofReal` (positive
case). -/

/-- Existence of a rectangle satisfying `AddCond (p, q)` containing `(x, y)`
whenever `p < x + y < q`. -/
lemma exists_AddCond_rect_of_lt (p q : ℚ) (x y : ℝ)
    (hp : (p : ℝ) < x + y) (hq : x + y < (q : ℝ)) :
    ∃ r t s u : ℚ, AddCond (p, q) ((r, t), (s, u)) ∧
      (r : ℝ) < x ∧ x < (t : ℝ) ∧ (s : ℝ) < y ∧ y < (u : ℝ) := by
  obtain ⟨pα, hp_pα, hpα_xy⟩ := exists_rat_btwn hp
  obtain ⟨qα, hxy_qα, hqα_q⟩ := exists_rat_btwn hq
  have hε1 : (0 : ℝ) < (x + y - (pα : ℝ)) / 2 := by linarith
  obtain ⟨r, hr1, hr2⟩ := exists_rat_btwn
    (show x - (x + y - (pα : ℝ)) / 2 < x by linarith)
  obtain ⟨s, hs1, hs2⟩ := exists_rat_btwn
    (show y - (x + y - (pα : ℝ)) / 2 < y by linarith)
  have hε2 : (0 : ℝ) < ((qα : ℝ) - (x + y)) / 2 := by linarith
  obtain ⟨t, ht1, ht2⟩ := exists_rat_btwn
    (show x < x + ((qα : ℝ) - (x + y)) / 2 by linarith)
  obtain ⟨u, hu1, hu2⟩ := exists_rat_btwn
    (show y < y + ((qα : ℝ) - (x + y)) / 2 by linarith)
  refine ⟨r, t, s, u, ⟨?_, ?_⟩, hr2, ht1, hs2, hu1⟩
  · have hℝ : (p : ℝ) < (r : ℝ) + (s : ℝ) := by
      calc (p : ℝ) < (pα : ℝ) := hp_pα
        _ = x + y - (x + y - (pα : ℝ)) / 2 - (x + y - (pα : ℝ)) / 2 := by ring
        _ < (r : ℝ) + (s : ℝ) := by linarith
    exact_mod_cast hℝ
  · have hℝ : (t : ℝ) + (u : ℝ) < (q : ℝ) := by
      calc (t : ℝ) + (u : ℝ)
          < (x + ((qα : ℝ) - (x + y)) / 2) + (y + ((qα : ℝ) - (x + y)) / 2) := by linarith
        _ = (qα : ℝ) := by ring
        _ < (q : ℝ) := hqα_q
    exact_mod_cast hℝ

/-! ### Classical-bridge compatibility

We compare `addHom : Reals →σ Reals ⊗σ Reals` against the classical preimage hom
`+⁻¹ : Opens ℝ → Opens (ℝ × ℝ)` composed with spatialization. -/

/-- Classical `+ : ℝ × ℝ → ℝ` packaged as a `ContinuousMap`. -/
noncomputable def continuousAdd : C(ℝ × ℝ, ℝ) :=
  ⟨fun p => p.1 + p.2, continuous_add⟩

@[simp] theorem continuousAdd_apply (xy : ℝ × ℝ) :
    continuousAdd xy = xy.1 + xy.2 := rfl

/-- Preimage hom `Opens ℝ →σ Opens (ℝ × ℝ)` induced by classical addition. -/
noncomputable def addOpens : Opens ℝ →σ Opens (ℝ × ℝ) :=
  SigmaFrameHom.ofFrameHom (Opens.comap continuousAdd)

@[simp] theorem addOpens_coe (U : Opens ℝ) :
    (addOpens U : Set (ℝ × ℝ)) = continuousAdd ⁻¹' (U : Set ℝ) := rfl

/-- Classical preimage hom `Reals →σ Opens (ℝ × ℝ)`: spatialize then pull back
along classical addition. Sends each generator `gen p q` to the open tube
`{(x, y) : p < x + y < q}`. -/
noncomputable def addClassical : Reals →σ Opens (ℝ × ℝ) :=
  addOpens.comp toOpens

/-- The classical preimage hom on a generator: `(x, y) ↦ p < x + y < q`. -/
theorem addClassical_gen_coe (p q : ℚ) :
    (addClassical (gen p q) : Set (ℝ × ℝ)) =
      {xy : ℝ × ℝ | (p : ℝ) < xy.1 + xy.2 ∧ xy.1 + xy.2 < (q : ℝ)} := by
  change (addOpens (toOpens (gen p q)) : Set (ℝ × ℝ)) = _
  rw [toOpens_gen, addOpens_coe]
  ext ⟨x, y⟩
  simp only [intervalOpens_coe, Set.mem_preimage, continuousAdd_apply,
    Set.mem_Ioo, Set.mem_setOf_eq]

/-- Pushing `toOpensProd` through `addFun`: a σ-frame hom preserves σiSup and
⊥, so the if-then-else structure is preserved. Used only to bridge `addHom`
to `addClassical`; `addHom` itself is defined via `addFun` on generators. -/
theorem toOpensProd_addFun (p q : ℚ) :
    toOpensProd (addFun (p, q)) =
      SigmaCompleteLattice.σiSup (fun (rs : RealGen × RealGen) =>
        if AddCond (p, q) rs
        then toOpensProd
          (SigmaFrame.Tensor.tmul (gen rs.1.1 rs.1.2) (gen rs.2.1 rs.2.2))
        else (⊥ : Opens (ℝ × ℝ))) := by
  unfold addFun
  rw [SigmaFrameHom.map_σiSup]
  congr 1
  funext rs
  by_cases h : AddCond (p, q) rs
  · rw [if_pos h, if_pos h]
  · rw [if_neg h, if_neg h, SigmaFrameHom.map_bot]

/-- **Headline**: the pointfree `addHom` spatializes to `addClassical`. Proof
by extensionality on generators: on `gen p q` both sides are (classically) the
open tube `{(x, y) : p < x + y < q}`, the LHS via a σiSup of rectangles with
tube-condition, the RHS by direct preimage. -/
theorem toOpensProd_comp_addHom : toOpensProd.comp addHom = addClassical := by
  apply hom_ext
  intro p q
  rw [SigmaFrameHom.comp_apply, addHom_gen, toOpensProd_addFun]
  apply Opens.ext
  rw [addClassical_gen_coe]
  apply Set.eq_of_subset_of_subset
  · -- ⊆: membership in σiSup gives a rectangle with cond, and r+s ≤ x+y ≤ t+u
    intro ⟨x, y⟩ hmem
    obtain ⟨n, hmem_n⟩ := (Opens.mem_iSup (α := ℝ × ℝ)).mp hmem
    rcases hEnc : Encodable.decode (α := RealGen × RealGen) n with _ | rs
    · simp [hEnc] at hmem_n
    simp only [hEnc] at hmem_n
    by_cases hcond : AddCond (p, q) rs
    · rw [if_pos hcond] at hmem_n
      have hmem_rect : (x, y) ∈ (Set.Ioo ((rs.1.1 : ℚ) : ℝ) ((rs.1.2 : ℚ) : ℝ))
          ×ˢ (Set.Ioo ((rs.2.1 : ℚ) : ℝ) ((rs.2.2 : ℚ) : ℝ)) := by
        rw [← toOpensProd_tmul_gen_coe]; exact hmem_n
      obtain ⟨⟨hr_lt_x, hx_lt_t⟩, ⟨hs_lt_y, hy_lt_u⟩⟩ := hmem_rect
      obtain ⟨h1, h2⟩ := hcond
      have h1ℝ : ((rs.1.1 : ℚ) : ℝ) + ((rs.2.1 : ℚ) : ℝ) < x + y :=
        add_lt_add hr_lt_x hs_lt_y
      have h2ℝ : x + y < ((rs.1.2 : ℚ) : ℝ) + ((rs.2.2 : ℚ) : ℝ) :=
        add_lt_add hx_lt_t hy_lt_u
      refine ⟨?_, ?_⟩
      · have h1_cast : ((p : ℝ)) < ((rs.1.1 : ℚ) : ℝ) + ((rs.2.1 : ℚ) : ℝ) := by
          have : ((p : ℚ) : ℝ) < ((rs.1.1 + rs.2.1 : ℚ) : ℝ) := by exact_mod_cast h1
          push_cast at this; exact this
        exact h1_cast.trans h1ℝ
      · have h2_cast : ((rs.1.2 : ℚ) : ℝ) + ((rs.2.2 : ℚ) : ℝ) < ((q : ℚ) : ℝ) := by
          have : ((rs.1.2 + rs.2.2 : ℚ) : ℝ) < ((q : ℚ) : ℝ) := by exact_mod_cast h2
          push_cast at this; exact this
        exact h2ℝ.trans h2_cast
    · rw [if_neg hcond] at hmem_n
      exact absurd hmem_n (Set.notMem_empty _)
  · -- ⊇: density via `exists_AddCond_rect_of_lt`.
    intro ⟨x, y⟩ hxy
    obtain ⟨hp_lt, h_lt_q⟩ := hxy
    obtain ⟨r, t, s, u, hpq_cond, hr2, ht1, hs2, hu1⟩ :=
      exists_AddCond_rect_of_lt p q x y hp_lt h_lt_q
    -- (x, y) lies in the rectangle Ioo r t ×ˢ Ioo s u.
    have hrect : (x, y) ∈
        (toOpensProd (SigmaFrame.Tensor.tmul (gen r t) (gen s u)) : Set (ℝ × ℝ)) := by
      rw [toOpensProd_tmul_gen_coe]
      exact ⟨⟨hr2, ht1⟩, ⟨hs2, hu1⟩⟩
    -- (x, y) is in the σiSup at index ((r, t), (s, u)).
    have hle := SigmaCompleteLattice.le_σiSup
      (fun (rs : RealGen × RealGen) =>
        if AddCond (p, q) rs
        then toOpensProd
          (SigmaFrame.Tensor.tmul (gen rs.1.1 rs.1.2) (gen rs.2.1 rs.2.2))
        else (⊥ : Opens (ℝ × ℝ))) ((r, t), (s, u))
    apply hle
    change (x, y) ∈ (if AddCond (p, q) ((r, t), (s, u))
      then toOpensProd (SigmaFrame.Tensor.tmul (gen r t) (gen s u))
      else (⊥ : Opens (ℝ × ℝ)) : Opens (ℝ × ℝ)).carrier
    rw [if_pos hpq_cond]
    exact hrect

/-! ### Commutativity: `swap ∘ addHom = addHom`

The σ-frame hom `swap : Reals ⊗σ Reals →σ Reals ⊗σ Reals` is pointfree
swap of factors. Applied to `addHom`, it just reindexes the rectangles in
`addFun (p, q)` via the involution swapping the two `RealGen` components,
and `AddCond` is symmetric in the two factors (since `+` is commutative). -/

theorem swap_comp_addHom :
    (SigmaFrame.Tensor.swap : Reals ⊗σ Reals →σ Reals ⊗σ Reals).comp addHom =
      addHom := by
  apply hom_ext
  intro p q
  simp only [SigmaFrameHom.comp_apply, addHom_gen]
  -- LHS: swap (addFun (p, q)); RHS: addFun (p, q).
  unfold addFun
  rw [SigmaFrameHom.map_σiSup]
  apply le_antisymm
  · -- LHS ≤ RHS: each `swap (if cond then tmul ...)` ≤ RHS at swapped index.
    apply SigmaCompleteLattice.σiSup_le
    intro rs
    by_cases hcond : AddCond (p, q) rs
    · rw [if_pos hcond, SigmaFrame.Tensor.swap_tmul]
      -- tmul (gen rs.2.1 rs.2.2) (gen rs.1.1 rs.1.2) ≤ σiSup at index (rs.2, rs.1)
      have hcond' : AddCond (p, q) (rs.2, rs.1) := by
        refine ⟨?_, ?_⟩
        · rw [add_comm]; exact hcond.1
        · rw [add_comm]; exact hcond.2
      have hle := SigmaCompleteLattice.le_σiSup
        (fun (r's : RealGen × RealGen) =>
          if AddCond (p, q) r's
          then SigmaFrame.Tensor.tmul (gen r's.1.1 r's.1.2) (gen r's.2.1 r's.2.2)
          else (⊥ : Reals ⊗σ Reals)) (rs.2, rs.1)
      calc SigmaFrame.Tensor.tmul (gen rs.2.1 rs.2.2) (gen rs.1.1 rs.1.2)
          = (if AddCond (p, q) (rs.2, rs.1)
              then SigmaFrame.Tensor.tmul (gen (rs.2, rs.1).1.1 (rs.2, rs.1).1.2)
                (gen (rs.2, rs.1).2.1 (rs.2, rs.1).2.2)
              else (⊥ : Reals ⊗σ Reals)) := (if_pos hcond').symm
        _ ≤ _ := hle
    · rw [if_neg hcond, SigmaFrameHom.map_bot]
      exact bot_le
  · -- RHS ≤ LHS: each `if cond then tmul` ≤ `swap (...)` at swapped index.
    apply SigmaCompleteLattice.σiSup_le
    intro r's
    by_cases hcond : AddCond (p, q) r's
    · rw [if_pos hcond]
      -- Show term ≤ σiSup (fun rs => swap (if cond rs then tmul else ⊥)) at rs = (r's.2, r's.1)
      have hcond' : AddCond (p, q) (r's.2, r's.1) := by
        refine ⟨?_, ?_⟩
        · rw [add_comm]; exact hcond.1
        · rw [add_comm]; exact hcond.2
      have hle := SigmaCompleteLattice.le_σiSup
        (fun (rs : RealGen × RealGen) =>
          (SigmaFrame.Tensor.swap : Reals ⊗σ Reals →σ Reals ⊗σ Reals)
            (if AddCond (p, q) rs
              then SigmaFrame.Tensor.tmul (gen rs.1.1 rs.1.2) (gen rs.2.1 rs.2.2)
              else (⊥ : Reals ⊗σ Reals)))
        (r's.2, r's.1)
      calc SigmaFrame.Tensor.tmul (gen r's.1.1 r's.1.2) (gen r's.2.1 r's.2.2)
          = SigmaFrame.Tensor.swap
              (SigmaFrame.Tensor.tmul (gen r's.2.1 r's.2.2) (gen r's.1.1 r's.1.2)) := by
            rw [SigmaFrame.Tensor.swap_tmul]
        _ = (SigmaFrame.Tensor.swap : Reals ⊗σ Reals →σ Reals ⊗σ Reals)
              (if AddCond (p, q) (r's.2, r's.1)
                then SigmaFrame.Tensor.tmul (gen (r's.2, r's.1).1.1 (r's.2, r's.1).1.2)
                  (gen (r's.2, r's.1).2.1 (r's.2, r's.1).2.2)
                else (⊥ : Reals ⊗σ Reals)) := by rw [if_pos hcond']
        _ ≤ _ := hle
    · rw [if_neg hcond]
      exact bot_le

/-! ### Binary addition on pointfree continuous real-valued functions `C X`

Given `f g : C X = Reals →σ X`, their sum `C.add f g` is the locale-theoretic
pullback of `Reals ⊗σ Reals →σ Reals` (classical `+`) along the pair `(f, g)`.
Pointfreely: factor through `Tensor.lift f g : Reals ⊗σ Reals →σ X` and
pre-compose with `addHom`. -/

namespace C

variable {X : Type u} [SigmaFrame X]

/-- Binary addition on continuous real-valued functions:
`C.add f g := (Tensor.lift f g).comp addHom`. Classically this is
`x ↦ f x + g x`. -/
noncomputable def add (f g : C X) : C X :=
  (SigmaFrame.Tensor.lift f g).comp Reals.addHom

/-- Computation on a generator: `C.add f g (gen p q)` expands to the σiSup over
rectangles satisfying the tube condition. -/
theorem add_apply_gen (f g : C X) (p q : ℚ) :
    C.add f g (gen p q) =
      SigmaCompleteLattice.σiSup (fun (rs : RealGen × RealGen) =>
        if AddCond (p, q) rs
        then f (gen rs.1.1 rs.1.2) ⊓ g (gen rs.2.1 rs.2.2)
        else (⊥ : X)) := by
  change (SigmaFrame.Tensor.lift f g).comp Reals.addHom (gen p q) = _
  rw [SigmaFrameHom.comp_apply, addHom_gen]
  unfold addFun
  rw [SigmaFrameHom.map_σiSup]
  congr 1
  funext rs
  by_cases hcond : AddCond (p, q) rs
  · rw [if_pos hcond, if_pos hcond, SigmaFrame.Tensor.lift_tmul]
  · rw [if_neg hcond, if_neg hcond, SigmaFrameHom.map_bot]

/-- **Pointfree Minkowski-sum lower bound**: `g(gen a b) ⊓ h(gen c d) ≤
(C.add g h)(gen (a + c) (b + d))`. Classically: if `x ∈ (a, b)` and `y ∈ (c, d)`,
then `x + y ∈ (a + c, b + d)`. The pointfree form, used in distributivity. -/
lemma add_apply_gen_ge_inf (g h : C X) (a b c d : ℚ) :
    g (gen a b) ⊓ h (gen c d) ≤ C.add g h (gen (a + c) (b + d)) := by
  classical
  rw [C.add_apply_gen]
  -- Expand g(gen a b) and h(gen c d) via R3 (interpolation).
  rw [gen_eq_σiSup_interp a b, SigmaFrameHom.map_σiSup,
      gen_eq_σiSup_interp c d, SigmaFrameHom.map_σiSup]
  -- Distribute meet over the two σiSups.
  rw [SigmaCompleteLattice.σiSup_inf_eq]
  apply SigmaCompleteLattice.σiSup_le
  intro i
  rw [SigmaCompleteLattice.inf_σiSup_eq]
  apply SigmaCompleteLattice.σiSup_le
  intro j
  -- Goal: g (if interp_a_b i then unit i else ⊥) ⊓ h (if interp_c_d j then unit j else ⊥)
  --       ≤ σiSup_rs (if AddCond (a + c, b + d) rs then g(...) ⊓ h(...) else ⊥).
  by_cases hi : a < i.1 ∧ i.1 < i.2 ∧ i.2 < b
  swap
  · rw [if_neg hi, SigmaFrameHom.map_bot, bot_inf_eq]; exact bot_le
  by_cases hj : c < j.1 ∧ j.1 < j.2 ∧ j.2 < d
  swap
  · rw [if_neg hj, SigmaFrameHom.map_bot, inf_bot_eq]; exact bot_le
  rw [if_pos hi, if_pos hj]
  -- Each interpolant pair (i, j) satisfies AddCond (a + c, b + d) (i, j).
  have hcond : AddCond (a + c, b + d) ((i, j) : RealGen × RealGen) := by
    refine ⟨?_, ?_⟩
    · change a + c < i.1 + j.1; linarith [hi.1, hj.1]
    · change i.2 + j.2 < b + d; linarith [hi.2.2, hj.2.2]
  have hle := SigmaCompleteLattice.le_σiSup
    (fun (rs : RealGen × RealGen) =>
      if AddCond (a + c, b + d) rs
      then g (gen rs.1.1 rs.1.2) ⊓ h (gen rs.2.1 rs.2.2)
      else (⊥ : X)) ((i, j) : RealGen × RealGen)
  change g (gen i.1 i.2) ⊓ h (gen j.1 j.2) ≤ _
  calc g (gen i.1 i.2) ⊓ h (gen j.1 j.2)
      = (if AddCond (a + c, b + d) ((i, j) : RealGen × RealGen)
          then g (gen ((i, j) : RealGen × RealGen).1.1 ((i, j) : RealGen × RealGen).1.2)
            ⊓ h (gen ((i, j) : RealGen × RealGen).2.1 ((i, j) : RealGen × RealGen).2.2)
          else (⊥ : X)) := (if_pos hcond).symm
    _ ≤ _ := hle

/-- **Commutativity** of `C.add`: `C.add f g = C.add g f`.

Proof: `C.add f g = (lift f g).comp addHom = ((lift g f).comp swap).comp addHom
= (lift g f).comp (swap.comp addHom) = (lift g f).comp addHom = C.add g f`,
using `lift_comp_swap` and `swap_comp_addHom`. -/
theorem add_comm (f g : C X) : C.add f g = C.add g f := by
  change (SigmaFrame.Tensor.lift f g).comp Reals.addHom =
    (SigmaFrame.Tensor.lift g f).comp Reals.addHom
  rw [← SigmaFrame.Tensor.lift_comp_swap f g, SigmaFrameHom.comp_assoc,
      swap_comp_addHom]

/-- `C.add` commutes with post-composition by any σ-frame hom. -/
theorem comp_add {X Y : Type*} [SigmaFrame X] [SigmaFrame Y]
    (h : X →σ Y) (f g : C X) :
    h.comp (C.add f g) = C.add (h.comp f) (h.comp g) := by
  change h.comp ((SigmaFrame.Tensor.lift f g).comp Reals.addHom) =
    (SigmaFrame.Tensor.lift (h.comp f) (h.comp g)).comp Reals.addHom
  rw [← SigmaFrameHom.comp_assoc, SigmaFrame.Tensor.comp_lift]

/-- **Naturality of `C.add` under locale maps**: pullback distributes over
`C.add`. If `g : X →σ Y` is a locale map, then `pullback g (C.add f₁ f₂) =
C.add (pullback g f₁) (pullback g f₂)`. -/
theorem add_pullback {Y : Type u} [SigmaFrame Y] (g : X →σ Y) (f₁ f₂ : C X) :
    pullback g (C.add f₁ f₂) = C.add (pullback g f₁) (pullback g f₂) :=
  comp_add g f₁ f₂

/-- **Constants add**: `C.add (ofReal x) (ofReal y) = ofReal (x + y)` in any
σ-frame `X`. No `Nontrivial` assumption is needed: both sides reduce to the
characteristic `⊤`/`⊥` of `p < x + y < q` on each generator. -/
theorem add_ofReal_ofReal (x y : ℝ) :
    C.add (ofReal x : C X) (ofReal y) = (ofReal (x + y) : C X) := by
  apply Reals.hom_ext
  intro p q
  rw [C.add_apply_gen]
  by_cases hpq : (p : ℝ) < x + y ∧ x + y < (q : ℝ)
  · -- Positive: RHS = ⊤. Build a ⊤ term in LHS via density.
    rw [ofReal_gen_of_mem _ _ _ hpq]
    obtain ⟨hp_lt, h_lt_q⟩ := hpq
    obtain ⟨r, t, s, u, hpq_cond, hr2, ht1, hs2, hu1⟩ :=
      exists_AddCond_rect_of_lt p q x y hp_lt h_lt_q
    -- The term at ((r, t), (s, u)) is ⊤ ⊓ ⊤ = ⊤.
    have hterm_top : (ofReal x : C X) (gen r t) ⊓ (ofReal y : C X) (gen s u) = ⊤ := by
      rw [ofReal_gen_of_mem x r t ⟨hr2, ht1⟩,
          ofReal_gen_of_mem y s u ⟨hs2, hu1⟩, inf_top_eq]
    refine le_antisymm le_top ?_
    have hle := SigmaCompleteLattice.le_σiSup
      (fun (rs : RealGen × RealGen) =>
        if AddCond (p, q) rs
        then (ofReal x : C X) (gen rs.1.1 rs.1.2) ⊓ (ofReal y) (gen rs.2.1 rs.2.2)
        else (⊥ : X)) ((r, t), (s, u))
    calc (⊤ : X) = (ofReal x : C X) (gen r t) ⊓ (ofReal y) (gen s u) := hterm_top.symm
      _ = (if AddCond (p, q) ((r, t), (s, u))
            then (ofReal x : C X) (gen ((r, t), (s, u)).1.1 ((r, t), (s, u)).1.2) ⊓
              (ofReal y) (gen ((r, t), (s, u)).2.1 ((r, t), (s, u)).2.2)
            else (⊥ : X)) := (if_pos hpq_cond).symm
      _ ≤ _ := hle
  · -- Negative: RHS = ⊥. Show each term in σiSup is ⊥.
    rw [ofReal_gen_of_not_mem _ _ _ hpq]
    refine le_antisymm ?_ bot_le
    apply SigmaCompleteLattice.σiSup_le
    intro rs
    by_cases hcond : AddCond (p, q) rs
    · rw [if_pos hcond]
      by_cases h1 : ((rs.1.1 : ℚ) : ℝ) < x ∧ x < ((rs.1.2 : ℚ) : ℝ)
      · by_cases h2 : ((rs.2.1 : ℚ) : ℝ) < y ∧ y < ((rs.2.2 : ℚ) : ℝ)
        · -- cond + rectangle ⇒ p < x + y < q, contradicting hpq.
          exfalso
          apply hpq
          have hcond1 : ((p : ℚ) : ℝ) < ((rs.1.1 : ℚ) : ℝ) + ((rs.2.1 : ℚ) : ℝ) := by
            have : ((p : ℚ) : ℝ) < ((rs.1.1 + rs.2.1 : ℚ) : ℝ) := by exact_mod_cast hcond.1
            push_cast at this; exact this
          have hcond2 : ((rs.1.2 : ℚ) : ℝ) + ((rs.2.2 : ℚ) : ℝ) < ((q : ℚ) : ℝ) := by
            have : ((rs.1.2 + rs.2.2 : ℚ) : ℝ) < ((q : ℚ) : ℝ) := by exact_mod_cast hcond.2
            push_cast at this; exact this
          refine ⟨?_, ?_⟩
          · linarith [h1.1, h2.1]
          · linarith [h1.2, h2.2]
        · rw [ofReal_gen_of_not_mem y rs.2.1 rs.2.2 h2, inf_bot_eq]
      · rw [ofReal_gen_of_not_mem x rs.1.1 rs.1.2 h1, bot_inf_eq]
    · rw [if_neg hcond]

/-! ### Bridge to spatial points

Evaluating `C.add f g` at a point `pt : Point X` that classically witnesses
`f ↦ a` and `g ↦ b` yields `pointOfReal (a + b)`. This is the sanity check that
`C.add` computes pointfree pointwise addition. -/

/-- `propEmbed Prop` is the identity σ-frame hom: `if p then ⊤ else ⊥ = p`
classically, by propositional extensionality. -/
theorem propEmbed_Prop_apply (p : Prop) : propEmbed Prop p = p := by
  rw [propEmbed_apply]
  by_cases h : p
  · rw [if_pos h]
    exact (eq_true h).symm
  · rw [if_neg h]
    exact (eq_false h).symm

/-- In `C Prop = Point Reals`, the constant `ofReal x` agrees with the spatial
point `pointOfReal x`. -/
theorem ofReal_Prop_eq_pointOfReal (x : ℝ) :
    (ofReal x : C Prop) = pointOfReal x := by
  apply DFunLike.ext
  intro a
  change (propEmbed Prop).comp (pointOfReal x) a = pointOfReal x a
  rw [SigmaFrameHom.comp_apply, propEmbed_Prop_apply]

/-- **Identity element**: `C.add f (ofReal 0) = f`. Adding the constant zero
to a continuous real-valued function leaves it unchanged.

Forward: each rectangle summand `f (gen r t) ⊓ (ofReal 0) (gen s u)` with
tube condition either collapses to `⊥` (if `0 ∉ (s, u)`) or reduces to
`f (gen r t)` with `p < r < t < q` (forced by cond + `s < 0 < u`), hence
`≤ f (gen p q)` by σ-frame-hom monotonicity.

Backward: by R3 in `Reals`, `f (gen p q)` decomposes as a σiSup over strict
interpolants `(r, t)` with `p < r < t < q`. For each such `(r, t)`, pick
rationals `s ∈ (p - r, 0)` and `u ∈ (0, q - t)` (non-empty by density); then
`cond(p, q) ((r, t), (s, u))` and `0 ∈ (s, u)`, so the summand at this index
equals `f (gen r t)`. -/
theorem add_ofReal_zero (f : C X) : C.add f (ofReal 0) = f := by
  apply Reals.hom_ext
  intro p q
  rw [C.add_apply_gen]
  apply le_antisymm
  · -- LHS ≤ RHS: each rectangle ≤ f (gen p q).
    apply SigmaCompleteLattice.σiSup_le
    intro rs
    by_cases hcond : AddCond (p, q) rs
    · rw [if_pos hcond]
      -- Cases on whether 0 ∈ (rs.2.1, rs.2.2).
      by_cases h2 : ((rs.2.1 : ℚ) : ℝ) < 0 ∧ (0 : ℝ) < ((rs.2.2 : ℚ) : ℝ)
      · rw [ofReal_gen_of_mem 0 rs.2.1 rs.2.2 h2, inf_top_eq]
        -- Need: f (gen rs.1.1 rs.1.2) ≤ f (gen p q).
        apply SigmaFrameHomClass.monotone f
        apply gen_le_gen
        · -- p ≤ rs.1.1 via p < rs.1.1 + rs.2.1 ∧ rs.2.1 < 0.
          have h2ℚ : (rs.2.1 : ℝ) < 0 := h2.1
          have h2Q : rs.2.1 < 0 := by exact_mod_cast h2ℚ
          have := hcond.1  -- p < rs.1.1 + rs.2.1
          linarith
        · -- rs.1.2 ≤ q via rs.1.2 + rs.2.2 < q ∧ 0 < rs.2.2.
          have h2ℚ : (0 : ℝ) < (rs.2.2 : ℝ) := h2.2
          have h2Q : (0 : ℚ) < rs.2.2 := by exact_mod_cast h2ℚ
          have := hcond.2  -- rs.1.2 + rs.2.2 < q
          linarith
      · rw [ofReal_gen_of_not_mem 0 rs.2.1 rs.2.2 h2, inf_bot_eq]
        exact bot_le
    · rw [if_neg hcond]; exact bot_le
  · -- RHS ≤ LHS: use R3 + density to embed each interpolant.
    rw [gen_eq_σiSup_interp p q, SigmaFrameHom.map_σiSup]
    apply SigmaCompleteLattice.σiSup_le
    intro b
    by_cases hb : p < b.1 ∧ b.1 < b.2 ∧ b.2 < q
    · rw [if_pos hb]
      obtain ⟨hpb1, hb1b2, hb2q⟩ := hb
      -- Pick rationals s ∈ (p - b.1, 0) and u ∈ (0, q - b.2).
      have hps : p - b.1 < 0 := by linarith
      have hqu : 0 < q - b.2 := by linarith
      obtain ⟨s, hs_low, hs_up⟩ := exists_rat_btwn (show ((p - b.1 : ℚ) : ℝ) < 0 by
        exact_mod_cast hps)
      obtain ⟨u, hu_low, hu_up⟩ := exists_rat_btwn (show (0 : ℝ) < ((q - b.2 : ℚ) : ℝ) by
        exact_mod_cast hqu)
      have hs_ltZ : s < 0 := by exact_mod_cast hs_up
      have hps_lt : p - b.1 < s := by exact_mod_cast hs_low
      have hZ_ltU : (0 : ℚ) < u := by exact_mod_cast hu_low
      have hu_ltq : u < q - b.2 := by exact_mod_cast hu_up
      have hcond' : AddCond (p, q) ((b.1, b.2), (s, u)) := by
        refine ⟨?_, ?_⟩
        · show p < b.1 + s; linarith
        · show b.2 + u < q; linarith
      have h0_mem : ((s : ℚ) : ℝ) < 0 ∧ (0 : ℝ) < ((u : ℚ) : ℝ) := by
        refine ⟨?_, ?_⟩
        · exact_mod_cast hs_ltZ
        · exact_mod_cast hZ_ltU
      -- PresentedRel.unit b = gen b.1 b.2; so `f (unit b) = f (gen b.1 b.2)`.
      change f (gen b.1 b.2) ≤ _
      have hle := SigmaCompleteLattice.le_σiSup
        (fun (rs : RealGen × RealGen) =>
          if AddCond (p, q) rs
          then f (gen rs.1.1 rs.1.2) ⊓ (ofReal (0 : ℝ) : C X) (gen rs.2.1 rs.2.2)
          else (⊥ : X)) ((b.1, b.2), (s, u))
      calc f (gen b.1 b.2)
          = f (gen b.1 b.2) ⊓ ⊤ := (inf_top_eq _).symm
        _ = f (gen b.1 b.2) ⊓ (ofReal (0 : ℝ) : C X) (gen s u) := by
            rw [ofReal_gen_of_mem 0 s u h0_mem]
        _ = (if AddCond (p, q) ((b.1, b.2), (s, u))
              then f (gen b.1 b.2) ⊓ (ofReal (0 : ℝ) : C X) (gen s u)
              else (⊥ : X)) := (if_pos hcond').symm
        _ ≤ _ := hle
    · rw [if_neg hb, SigmaFrameHom.map_bot]; exact bot_le

/-- **Classical-value sanity check**: if `pt : Point X` classically evaluates
`f` to `a` and `g` to `b`, then it evaluates `C.add f g` to `a + b`. -/
theorem add_of_pointOfReal {pt : Point X} {f g : C X} {a b : ℝ}
    (hf : pt.comp f = pointOfReal a) (hg : pt.comp g = pointOfReal b) :
    pt.comp (C.add f g) = pointOfReal (a + b) := by
  calc pt.comp (C.add f g)
      = C.add (pt.comp f) (pt.comp g) := C.comp_add pt f g
    _ = C.add (pointOfReal a) (pointOfReal b) := by rw [hf, hg]
    _ = C.add (ofReal a : C Prop) (ofReal b) := by
        rw [ofReal_Prop_eq_pointOfReal, ofReal_Prop_eq_pointOfReal]
    _ = (ofReal (a + b) : C Prop) := add_ofReal_ofReal a b
    _ = pointOfReal (a + b) := ofReal_Prop_eq_pointOfReal _

/-! ### Subtraction on `C X`

Subtraction `C.sub f g := C.add f (C.neg g)` classically realizes
`x ↦ f(x) - g(x)`. All properties follow mechanically from the corresponding
`C.add` and `C.neg` lemmas. -/

/-- Binary subtraction on continuous real-valued functions. -/
noncomputable def sub (f g : C X) : C X := C.add f (C.neg g)

@[simp] theorem sub_apply (f g : C X) (a : Reals) :
    C.sub f g a = C.add f (C.neg g) a := rfl

/-- On constants, subtraction matches real subtraction. -/
theorem sub_ofReal_ofReal (x y : ℝ) :
    C.sub (ofReal x : C X) (ofReal y) = (ofReal (x - y) : C X) := by
  change C.add (ofReal x) (C.neg (ofReal y)) = _
  rw [C.neg_ofReal, add_ofReal_ofReal, sub_eq_add_neg]

/-- Naturality of `C.sub` under post-composition. -/
theorem comp_sub {Y : Type*} [SigmaFrame Y] (h : X →σ Y) (f g : C X) :
    h.comp (C.sub f g) = C.sub (h.comp f) (h.comp g) := by
  change h.comp (C.add f (C.neg g)) = C.add (h.comp f) (C.neg (h.comp g))
  rw [C.comp_add, C.comp_neg]

/-- **PointOfReal bridge for subtraction**: if `pt : Point X` classically
evaluates `f` to `a` and `g` to `b`, then it evaluates `C.sub f g` to `a - b`. -/
theorem sub_of_pointOfReal {pt : Point X} {f g : C X} {a b : ℝ}
    (hf : pt.comp f = pointOfReal a) (hg : pt.comp g = pointOfReal b) :
    pt.comp (C.sub f g) = pointOfReal (a - b) := by
  change pt.comp (C.add f (C.neg g)) = _
  have hneg : pt.comp (C.neg g) = pointOfReal (-b) := C.neg_of_pointOfReal hg
  rw [add_of_pointOfReal hf hneg, sub_eq_add_neg]

/-! ### `f + (-f) = 0` pointfreely

Classically, `f(x) + (-f(x)) = 0` for every point x. Pointfreely, one might
suspect a "ghost residual" — σ-frame identities weaker than their classical
counterparts, reflecting the tensor's locale-theoretic structure beyond
point evaluation. **This doesn't happen here.** `C.add f (C.neg f) = ofReal 0`
holds on the nose in `C X` for any σ-frame `X`.

The key observation: the σiSup `C.add f (C.neg f) (gen p q)` runs over
rectangles `(r, t) × (s, u)` with `AddCond (p, q)` (tube condition `p < r + s
∧ t + u < q`). The rectangle-meet `gen r t ⊓ gen (-u) (-s)` captures the
overlap of f's preimage in `(r, t)` with f's preimage in `(-u, -s)`. For
`p < 0 < q`, this overlap covers *all of ℝ* (via `exists_AddCond_rect_of_lt`
applied to `(x, -x)` for any `x ∈ ℝ`), not just the tube `(p, q)`. Hence the
σiSup in `Reals` equals `⊤`, and `f(⊤) = ⊤` matches `ofReal 0 (gen p q)` when
`p < 0 < q`. When `¬(p < 0 < q)`, both sides are `⊥`.

No ghost — pointfree `+` and `-` cancel cleanly. This is in some sense
"because" the anti-diagonal `{(a, -a) : a ∈ ℝ}` of `ℝ × ℝ` is covered by
rectangle neighbourhoods of *every* `(a, -a)`, and those rectangle
neighbourhoods include tubes `AddCond (p, q)` for arbitrarily large `|a|`. -/

/-- The key density fact: for `p < 0 < q`, the σiSup of rectangle-meets
`gen (max r (-u)) (min t (-s))` over rectangles satisfying `AddCond (p, q)`
covers all of `Reals`. Proved by `toOpens`-injectivity and set-level density
via `exists_AddCond_rect_of_lt`. -/
lemma σiSup_add_neg_rect_eq_top {p q : ℚ}
    (hp : (p : ℝ) < 0) (hq : (0 : ℝ) < q) :
    SigmaCompleteLattice.σiSup (fun rs : RealGen × RealGen =>
      if AddCond (p, q) rs
      then gen (max rs.1.1 (-rs.2.2)) (min rs.1.2 (-rs.2.1))
      else (⊥ : Reals)) = (⊤ : Reals) := by
  apply toOpens_injective
  rw [SigmaFrameHom.map_σiSup, SigmaFrameHom.map_top]
  apply TopologicalSpace.Opens.ext
  apply Set.eq_univ_of_forall
  intro x
  -- Find rs with cond(p, q) ∧ rectangle containing (x, -x).
  obtain ⟨r, t, s, u, hcond, hr_lt_x, hx_lt_t, hs_lt_mx, hmx_lt_u⟩ :=
    exists_AddCond_rect_of_lt p q x (-x) (by linarith) (by linarith)
  -- Show x is in the carrier of the σiSup at index ((r, t), (s, u)).
  have hle := SigmaCompleteLattice.le_σiSup
    (fun rs : RealGen × RealGen =>
      toOpens (if AddCond (p, q) rs
               then gen (max rs.1.1 (-rs.2.2)) (min rs.1.2 (-rs.2.1))
               else (⊥ : Reals))) ((r, t), (s, u))
  apply hle
  change x ∈ (toOpens (if AddCond (p, q) ((r, t), (s, u))
                       then gen (max r (-u)) (min t (-s))
                       else (⊥ : Reals))).carrier
  rw [if_pos hcond, toOpens_gen]
  change x ∈ Set.Ioo ((max r (-u) : ℚ) : ℝ) ((min t (-s) : ℚ) : ℝ)
  refine ⟨?_, ?_⟩
  · rw [Rat.cast_max, Rat.cast_neg]
    exact max_lt hr_lt_x (by linarith)
  · rw [Rat.cast_min, Rat.cast_neg]
    exact lt_min hx_lt_t (by linarith)

/-- **No ghost**: `C.add f (C.neg f) = ofReal 0` holds pointfreely in
`C X = Reals →σ X`, for any σ-frame `X`. The pointfree `+` and unary `-`
on continuous real-valued functions cancel exactly, matching the classical
identity despite the non-spatial richness of σ-frame tensors. -/
theorem add_neg_eq_ofReal_zero (f : C X) :
    C.add f (C.neg f) = (ofReal 0 : C X) := by
  apply Reals.hom_ext
  intro p q
  rw [C.add_apply_gen]
  by_cases hpq : (p : ℝ) < 0 ∧ 0 < (q : ℝ)
  · -- p < 0 < q: both sides equal ⊤.
    rw [ofReal_gen_of_mem 0 p q hpq]
    obtain ⟨hp, hq⟩ := hpq
    -- Rewrite σiSup body: meet factors through f applied to a rectangle-meet gen.
    have hbody : (fun rs : RealGen × RealGen =>
        if AddCond (p, q) rs
        then f (gen rs.1.1 rs.1.2) ⊓ (C.neg f) (gen rs.2.1 rs.2.2)
        else (⊥ : X)) =
        (fun rs : RealGen × RealGen =>
          f (if AddCond (p, q) rs
             then gen (max rs.1.1 (-rs.2.2)) (min rs.1.2 (-rs.2.1))
             else (⊥ : Reals))) := by
      funext rs
      by_cases hcond : AddCond (p, q) rs
      · rw [if_pos hcond, if_pos hcond, C.neg_gen,
            ← SigmaFrameHom.map_inf, gen_inf_gen]
      · rw [if_neg hcond, if_neg hcond, SigmaFrameHom.map_bot]
    rw [hbody, ← SigmaFrameHom.map_σiSup, σiSup_add_neg_rect_eq_top hp hq,
        SigmaFrameHom.map_top]
  · -- ¬(p < 0 < q): both sides equal ⊥.
    rw [ofReal_gen_of_not_mem 0 p q hpq]
    refine le_antisymm ?_ bot_le
    apply SigmaCompleteLattice.σiSup_le
    intro rs
    by_cases hcond : AddCond (p, q) rs
    · rw [if_pos hcond, C.neg_gen]
      -- Same ⊥-forcing argument as in the old `add_neg_le_ofReal_zero`:
      -- the rectangle meet is ⊥ under ¬(p < 0 < q).
      have hbot : gen rs.1.1 rs.1.2 ⊓ gen (-rs.2.2) (-rs.2.1) = (⊥ : Reals) := by
        rw [gen_inf_gen]
        apply gen_eq_bot_of_ge
        rcases not_and_or.mp hpq with hp | hq
        · push_neg at hp
          have hpℚ : (0 : ℚ) ≤ p := by exact_mod_cast hp
          have h1 : p < rs.1.1 + rs.2.1 := hcond.1
          have hmaxge : -rs.2.1 ≤ max rs.1.1 (-rs.2.2) := by
            have : -rs.2.1 < rs.1.1 := by linarith
            exact this.le.trans (le_max_left _ _)
          exact (min_le_right _ _).trans hmaxge
        · push_neg at hq
          have hqℚ : q ≤ (0 : ℚ) := by exact_mod_cast hq
          have h2 : rs.1.2 + rs.2.2 < q := hcond.2
          have hminle : min rs.1.2 (-rs.2.1) ≤ rs.1.2 := min_le_left _ _
          have ht_lt : rs.1.2 < -rs.2.2 := by linarith
          exact hminle.trans (ht_lt.le.trans (le_max_right _ _))
      have hfzero : f (gen rs.1.1 rs.1.2) ⊓ f (gen (-rs.2.2) (-rs.2.1)) = ⊥ := by
        rw [← SigmaFrameHom.map_inf, hbot, SigmaFrameHom.map_bot]
      exact hfzero.le
    · rw [if_neg hcond]

/-- `C.add f (C.neg f) ≤ ofReal 0`, as a direct corollary of the equality. -/
theorem add_neg_le_ofReal_zero (f : C X) :
    C.add f (C.neg f) ≤ (ofReal 0 : C X) :=
  (add_neg_eq_ofReal_zero f).le

/-! ### Associativity of `C.add`

`C.add (C.add f g) h = C.add f (C.add g h)`. Each LHS index
`((r,t,s,u),(r',t',s',u'))` (with `AddCond (p,q) ((r,t),(s,u))` and
`AddCond (r,t) ((r',t'),(s',u'))`) carries the value
`f(gen r' t') ⊓ g(gen s' u') ⊓ h(gen s u)`. We embed it into the symmetric
RHS σiSup via `(R,T) := (r', t')`, `(R',T',S',U') := (s', u', s, u)`, and
outer right interval `(S, U) := (s' + s - δ, u' + u + δ)` for small rational
`δ > 0`. The conditions `p < r' + S = r' + s' + s - δ` and
`r' + U = r' + u' + u + δ < q` follow from the LHS conditions chained, while
`S < s' + s` and `u' + u < U` are immediate.

The reverse direction is symmetric, using the dual embedding
`(R, T) := (rs.1.1 + r's.1.1 - δ, rs.1.2 + r's.1.2 + δ)`. -/
theorem add_assoc' (f g h : C X) :
    C.add (C.add f g) h = C.add f (C.add g h) := by
  apply Reals.hom_ext
  intro p q
  rw [C.add_apply_gen, C.add_apply_gen]
  apply le_antisymm
  · -- LHS ≤ RHS direction.
    apply SigmaCompleteLattice.σiSup_le
    intro rs
    by_cases hcond : AddCond (p, q) rs
    swap
    · simp [hcond]
    rw [if_pos hcond, C.add_apply_gen, SigmaCompleteLattice.σiSup_inf_eq]
    apply SigmaCompleteLattice.σiSup_le
    intro r's
    by_cases hcond' : AddCond rs.1 r's
    swap
    · rw [if_neg hcond', bot_inf_eq]; exact bot_le
    rw [if_pos hcond']
    obtain ⟨h_p_lt, h_lt_q⟩ := hcond
    obtain ⟨h_rs1_lt, h_lt_rs1⟩ := hcond'
    -- Pick rational widening δ.
    set α : ℚ := r's.1.1 + r's.2.1 + rs.2.1 - p with hα_def
    set β : ℚ := q - r's.1.2 - r's.2.2 - rs.2.2 with hβ_def
    have hα_pos : 0 < α := by
      simp only [hα_def]
      have : rs.1.1 + rs.2.1 < r's.1.1 + r's.2.1 + rs.2.1 := by linarith
      linarith
    have hβ_pos : 0 < β := by
      simp only [hβ_def]
      have : r's.1.2 + r's.2.2 + rs.2.2 < rs.1.2 + rs.2.2 := by linarith
      linarith
    set δ : ℚ := min α β / 2 with hδ_def
    have hmin_pos : 0 < min α β := lt_min hα_pos hβ_pos
    have hδ_pos : 0 < δ := by simp only [hδ_def]; linarith
    have hδ_lt_α : δ < α := by
      simp only [hδ_def]
      have : min α β ≤ α := min_le_left _ _
      linarith
    have hδ_lt_β : δ < β := by
      simp only [hδ_def]
      have : min α β ≤ β := min_le_right _ _
      linarith
    set S : ℚ := r's.2.1 + rs.2.1 - δ with hS_def
    set U : ℚ := r's.2.2 + rs.2.2 + δ with hU_def
    have hRHS_outer : AddCond (p, q) ((r's.1.1, r's.1.2), (S, U)) := by
      refine ⟨?_, ?_⟩
      · change p < r's.1.1 + S
        simp only [hS_def, hα_def] at hδ_lt_α ⊢
        linarith
      · change r's.1.2 + U < q
        simp only [hU_def, hβ_def] at hδ_lt_β ⊢
        linarith
    have hRHS_inner : AddCond (S, U) ((r's.2.1, r's.2.2), (rs.2.1, rs.2.2)) := by
      refine ⟨?_, ?_⟩
      · change S < r's.2.1 + rs.2.1
        simp only [hS_def]; linarith
      · change r's.2.2 + rs.2.2 < U
        simp only [hU_def]; linarith
    -- Inner bound: g ⊓ h ≤ (C.add g h)(gen S U).
    have h_gh_le : g (gen r's.2.1 r's.2.2) ⊓ h (gen rs.2.1 rs.2.2) ≤
        C.add g h (gen S U) := by
      rw [C.add_apply_gen]
      have hle := SigmaCompleteLattice.le_σiSup
        (fun (rs' : RealGen × RealGen) =>
          if AddCond (S, U) rs'
          then g (gen rs'.1.1 rs'.1.2) ⊓ h (gen rs'.2.1 rs'.2.2)
          else (⊥ : X)) ((r's.2.1, r's.2.2), (rs.2.1, rs.2.2))
      calc g (gen r's.2.1 r's.2.2) ⊓ h (gen rs.2.1 rs.2.2)
          = (if AddCond (S, U) ((r's.2.1, r's.2.2), (rs.2.1, rs.2.2))
              then g (gen ((r's.2.1, r's.2.2),
                          (rs.2.1, rs.2.2)).1.1
                        ((r's.2.1, r's.2.2), (rs.2.1, rs.2.2)).1.2) ⊓
                h (gen ((r's.2.1, r's.2.2), (rs.2.1, rs.2.2)).2.1
                      ((r's.2.1, r's.2.2), (rs.2.1, rs.2.2)).2.2)
              else (⊥ : X)) := (if_pos hRHS_inner).symm
        _ ≤ _ := hle
    -- Outer assembly.
    have hle_outer := SigmaCompleteLattice.le_σiSup
      (fun (rs' : RealGen × RealGen) =>
        if AddCond (p, q) rs'
        then f (gen rs'.1.1 rs'.1.2) ⊓ C.add g h (gen rs'.2.1 rs'.2.2)
        else (⊥ : X)) ((r's.1.1, r's.1.2), (S, U))
    calc f (gen r's.1.1 r's.1.2) ⊓ g (gen r's.2.1 r's.2.2) ⊓
          h (gen rs.2.1 rs.2.2)
        = f (gen r's.1.1 r's.1.2) ⊓
          (g (gen r's.2.1 r's.2.2) ⊓ h (gen rs.2.1 rs.2.2)) := inf_assoc _ _ _
      _ ≤ f (gen r's.1.1 r's.1.2) ⊓ C.add g h (gen S U) :=
          inf_le_inf_left _ h_gh_le
      _ = (if AddCond (p, q) ((r's.1.1, r's.1.2), (S, U))
            then f (gen ((r's.1.1, r's.1.2), (S, U)).1.1
                      ((r's.1.1, r's.1.2), (S, U)).1.2) ⊓
              C.add g h (gen ((r's.1.1, r's.1.2), (S, U)).2.1
                            ((r's.1.1, r's.1.2), (S, U)).2.2)
            else (⊥ : X)) := (if_pos hRHS_outer).symm
      _ ≤ _ := hle_outer
  · -- RHS ≤ LHS direction (symmetric).
    apply SigmaCompleteLattice.σiSup_le
    intro rs
    by_cases hcond : AddCond (p, q) rs
    swap
    · simp [hcond]
    rw [if_pos hcond, C.add_apply_gen, SigmaCompleteLattice.inf_σiSup_eq]
    apply SigmaCompleteLattice.σiSup_le
    intro r's
    by_cases hcond' : AddCond rs.2 r's
    swap
    · rw [if_neg hcond', inf_bot_eq]; exact bot_le
    rw [if_pos hcond']
    obtain ⟨h_p_lt, h_lt_q⟩ := hcond
    obtain ⟨h_rs2_lt, h_lt_rs2⟩ := hcond'
    set α : ℚ := rs.1.1 + r's.1.1 + r's.2.1 - p with hα_def
    set β : ℚ := q - rs.1.2 - r's.1.2 - r's.2.2 with hβ_def
    have hα_pos : 0 < α := by
      simp only [hα_def]
      have : rs.1.1 + rs.2.1 < rs.1.1 + r's.1.1 + r's.2.1 := by linarith
      linarith
    have hβ_pos : 0 < β := by
      simp only [hβ_def]
      have : rs.1.2 + r's.1.2 + r's.2.2 < rs.1.2 + rs.2.2 := by linarith
      linarith
    set δ : ℚ := min α β / 2 with hδ_def
    have hmin_pos : 0 < min α β := lt_min hα_pos hβ_pos
    have hδ_pos : 0 < δ := by simp only [hδ_def]; linarith
    have hδ_lt_α : δ < α := by
      simp only [hδ_def]
      have : min α β ≤ α := min_le_left _ _
      linarith
    have hδ_lt_β : δ < β := by
      simp only [hδ_def]
      have : min α β ≤ β := min_le_right _ _
      linarith
    set R : ℚ := rs.1.1 + r's.1.1 - δ with hR_def
    set T : ℚ := rs.1.2 + r's.1.2 + δ with hT_def
    have hLHS_outer : AddCond (p, q) ((R, T), (r's.2.1, r's.2.2)) := by
      refine ⟨?_, ?_⟩
      · change p < R + r's.2.1
        simp only [hR_def, hα_def] at hδ_lt_α ⊢
        linarith
      · change T + r's.2.2 < q
        simp only [hT_def, hβ_def] at hδ_lt_β ⊢
        linarith
    have hLHS_inner : AddCond (R, T) ((rs.1.1, rs.1.2), (r's.1.1, r's.1.2)) := by
      refine ⟨?_, ?_⟩
      · change R < rs.1.1 + r's.1.1
        simp only [hR_def]; linarith
      · change rs.1.2 + r's.1.2 < T
        simp only [hT_def]; linarith
    have h_fg_le : f (gen rs.1.1 rs.1.2) ⊓ g (gen r's.1.1 r's.1.2) ≤
        C.add f g (gen R T) := by
      rw [C.add_apply_gen]
      have hle := SigmaCompleteLattice.le_σiSup
        (fun (rs' : RealGen × RealGen) =>
          if AddCond (R, T) rs'
          then f (gen rs'.1.1 rs'.1.2) ⊓ g (gen rs'.2.1 rs'.2.2)
          else (⊥ : X)) ((rs.1.1, rs.1.2), (r's.1.1, r's.1.2))
      calc f (gen rs.1.1 rs.1.2) ⊓ g (gen r's.1.1 r's.1.2)
          = (if AddCond (R, T) ((rs.1.1, rs.1.2), (r's.1.1, r's.1.2))
              then f (gen ((rs.1.1, rs.1.2),
                          (r's.1.1, r's.1.2)).1.1
                        ((rs.1.1, rs.1.2), (r's.1.1, r's.1.2)).1.2) ⊓
                g (gen ((rs.1.1, rs.1.2), (r's.1.1, r's.1.2)).2.1
                      ((rs.1.1, rs.1.2), (r's.1.1, r's.1.2)).2.2)
              else (⊥ : X)) := (if_pos hLHS_inner).symm
        _ ≤ _ := hle
    have hle_outer := SigmaCompleteLattice.le_σiSup
      (fun (rs' : RealGen × RealGen) =>
        if AddCond (p, q) rs'
        then C.add f g (gen rs'.1.1 rs'.1.2) ⊓ h (gen rs'.2.1 rs'.2.2)
        else (⊥ : X)) ((R, T), (r's.2.1, r's.2.2))
    calc f (gen rs.1.1 rs.1.2) ⊓
          (g (gen r's.1.1 r's.1.2) ⊓ h (gen r's.2.1 r's.2.2))
        = (f (gen rs.1.1 rs.1.2) ⊓ g (gen r's.1.1 r's.1.2)) ⊓
          h (gen r's.2.1 r's.2.2) := (inf_assoc _ _ _).symm
      _ ≤ C.add f g (gen R T) ⊓ h (gen r's.2.1 r's.2.2) :=
          inf_le_inf_right _ h_fg_le
      _ = (if AddCond (p, q) ((R, T), (r's.2.1, r's.2.2))
            then C.add f g (gen ((R, T), (r's.2.1, r's.2.2)).1.1
                                ((R, T), (r's.2.1, r's.2.2)).1.2) ⊓
              h (gen ((R, T), (r's.2.1, r's.2.2)).2.1
                    ((R, T), (r's.2.1, r's.2.2)).2.2)
            else (⊥ : X)) := (if_pos hLHS_outer).symm
      _ ≤ _ := hle_outer

/-! ### Mathlib-friendly algebraic instances on `C X`

Register `Zero`, `Add`, `Neg`, `Sub` so `f + g`, `-f`, `f - g`, `0` become
actual notation. After `add_assoc'` lands the full additive group structure is
available: `AddSemigroup`, `AddCommSemigroup`, `AddMonoid`, `AddCommMonoid`,
`SubNegMonoid`, `AddGroup`, `AddCommGroup`. -/

noncomputable instance : Zero (C X) := ⟨ofReal 0⟩
noncomputable instance : Add (C X) := ⟨C.add⟩
noncomputable instance : Neg (C X) := ⟨C.neg⟩
noncomputable instance : Sub (C X) := ⟨C.sub⟩

/-! #### Definitional unfolding lemmas -/

theorem zero_def : (0 : C X) = ofReal 0 := rfl
theorem add_def (f g : C X) : f + g = C.add f g := rfl
theorem neg_def (f : C X) : -f = C.neg f := rfl
theorem sub_def (f g : C X) : f - g = C.sub f g := rfl

@[simp] theorem ofReal_zero_eq_zero : (ofReal 0 : C X) = 0 := rfl

/-! #### Notation-recast lemmas -/

@[simp] theorem add_zero (f : C X) : f + 0 = f := C.add_ofReal_zero f

@[simp] theorem zero_add (f : C X) : (0 : C X) + f = f := by
  show C.add 0 f = f
  rw [C.add_comm]
  exact add_zero f

@[simp] theorem sub_self (f : C X) : f - f = 0 := C.add_neg_eq_ofReal_zero f

theorem sub_eq_add_neg (f g : C X) : f - g = f + (-g) := rfl

@[simp] theorem neg_zero : -(0 : C X) = 0 := by
  change C.neg (ofReal 0) = ofReal 0
  rw [C.neg_ofReal]; norm_num

/-- Double negation is identity (in notation). -/
noncomputable instance : InvolutiveNeg (C X) where
  neg := C.neg
  neg_neg := C.neg_neg

/-- `AddZeroClass` requires `Add`, `Zero`, `zero_add`, `add_zero`. -/
noncomputable instance : AddZeroClass (C X) where
  add := C.add
  zero := ofReal 0
  zero_add := zero_add
  add_zero := add_zero

/-! #### New lemma: `neg` distributes over `add`

`-(f + g) = (-f) + (-g)`. Proved by generator extensionality via reindexing
σiSup with `rs ↔ rs'` where `rs'.1 = (-rs.1.2, -rs.1.1), rs'.2 = (-rs.2.2,
-rs.2.1)`; the `AddCond (-q, -p) rs` translates to `AddCond (p, q) rs'` by
`p + q` ↔ `-p + -q`. -/
theorem neg_add (f g : C X) : -(f + g) = (-f) + (-g) := by
  change C.neg (C.add f g) = C.add (C.neg f) (C.neg g)
  apply Reals.hom_ext
  intro p q
  rw [C.neg_apply, Reals.neg_gen, C.add_apply_gen, C.add_apply_gen]
  -- LHS: σiSup rs (if AddCond (-q, -p) rs then f(gen rs.1) ⊓ g(gen rs.2) else ⊥)
  -- RHS: σiSup rs' (if AddCond (p, q) rs' then C.neg f (gen rs'.1) ⊓ C.neg g (gen rs'.2) else ⊥)
  --    = σiSup rs' (if cond(p, q) then f(gen (-rs'.1.2) (-rs'.1.1)) ⊓ g(gen (-rs'.2.2) (-rs'.2.1)) else ⊥)
  apply le_antisymm
  · apply SigmaCompleteLattice.σiSup_le
    intro rs
    by_cases hcond : AddCond (-q, -p) rs
    · rw [if_pos hcond]
      set rs' : RealGen × RealGen :=
        ((-rs.1.2, -rs.1.1), (-rs.2.2, -rs.2.1)) with hrs'
      have hcond' : AddCond (p, q) rs' := by
        refine ⟨?_, ?_⟩
        · show p < -rs.1.2 + -rs.2.2
          have h : rs.1.2 + rs.2.2 < -p := hcond.2
          linarith
        · show -rs.1.1 + -rs.2.1 < q
          have h : -q < rs.1.1 + rs.2.1 := hcond.1
          linarith
      have hle := SigmaCompleteLattice.le_σiSup
        (fun rs' : RealGen × RealGen =>
          if AddCond (p, q) rs'
          then (C.neg f) (gen rs'.1.1 rs'.1.2) ⊓ (C.neg g) (gen rs'.2.1 rs'.2.2)
          else (⊥ : X)) rs'
      calc f (gen rs.1.1 rs.1.2) ⊓ g (gen rs.2.1 rs.2.2)
          = (C.neg f) (gen rs'.1.1 rs'.1.2) ⊓ (C.neg g) (gen rs'.2.1 rs'.2.2) := by
            rw [C.neg_gen, C.neg_gen]
            simp [hrs']
        _ = (if AddCond (p, q) rs'
              then (C.neg f) (gen rs'.1.1 rs'.1.2) ⊓ (C.neg g) (gen rs'.2.1 rs'.2.2)
              else (⊥ : X)) := (if_pos hcond').symm
        _ ≤ _ := hle
    · rw [if_neg hcond]; exact bot_le
  · apply SigmaCompleteLattice.σiSup_le
    intro rs'
    by_cases hcond' : AddCond (p, q) rs'
    · rw [if_pos hcond', C.neg_gen, C.neg_gen]
      set rs : RealGen × RealGen :=
        ((-rs'.1.2, -rs'.1.1), (-rs'.2.2, -rs'.2.1)) with hrs
      have hcond : AddCond (-q, -p) rs := by
        refine ⟨?_, ?_⟩
        · show -q < -rs'.1.2 + -rs'.2.2
          have h : rs'.1.2 + rs'.2.2 < q := hcond'.2
          linarith
        · show -rs'.1.1 + -rs'.2.1 < -p
          have h : p < rs'.1.1 + rs'.2.1 := hcond'.1
          linarith
      have hle := SigmaCompleteLattice.le_σiSup
        (fun rs : RealGen × RealGen =>
          if AddCond (-q, -p) rs
          then f (gen rs.1.1 rs.1.2) ⊓ g (gen rs.2.1 rs.2.2)
          else (⊥ : X)) rs
      calc f (gen (-rs'.1.2) (-rs'.1.1)) ⊓ g (gen (-rs'.2.2) (-rs'.2.1))
          = f (gen rs.1.1 rs.1.2) ⊓ g (gen rs.2.1 rs.2.2) := by simp [hrs]
        _ = (if AddCond (-q, -p) rs
              then f (gen rs.1.1 rs.1.2) ⊓ g (gen rs.2.1 rs.2.2)
              else (⊥ : X)) := (if_pos hcond).symm
        _ ≤ _ := hle
    · rw [if_neg hcond']; exact bot_le

/-! #### `ofReal` respects arithmetic (notation forms) -/

@[simp] theorem ofReal_add (x y : ℝ) :
    (ofReal (x + y) : C X) = ofReal x + ofReal y :=
  (add_ofReal_ofReal x y).symm

@[simp] theorem ofReal_neg (x : ℝ) :
    (ofReal (-x) : C X) = -ofReal x :=
  (C.neg_ofReal x).symm

@[simp] theorem ofReal_sub (x y : ℝ) :
    (ofReal (x - y) : C X) = ofReal x - ofReal y :=
  (sub_ofReal_ofReal x y).symm

/-! ### Full additive group structure on `C X`

With `add_assoc'` available, we register `AddCommGroup (C X)` directly. This
auto-derives `AddSemigroup`, `AddMonoid`, `AddCommMonoid`, `SubNegMonoid`,
`SubtractionMonoid`, `AddGroup`, etc. as parent classes, so Mathlib's full
additive-group simp set (`add_left_cancel`, `neg_add_rev`, `sub_add_cancel`, …)
becomes available. -/

theorem add_assoc_notation (f g h : C X) : f + g + h = f + (g + h) := add_assoc' f g h

theorem add_comm_notation (f g : C X) : f + g = g + f := C.add_comm f g

theorem neg_add_cancel_notation (f : C X) : -f + f = 0 := by
  rw [add_comm_notation]
  exact sub_self f

noncomputable instance : AddCommGroup (C X) where
  add := C.add
  add_assoc := add_assoc_notation
  zero := ofReal 0
  zero_add := zero_add
  add_zero := add_zero
  nsmul := nsmulRec
  neg := C.neg
  sub := C.sub
  sub_eq_add_neg := sub_eq_add_neg
  zsmul := zsmulRec
  neg_add_cancel := neg_add_cancel_notation
  add_comm := add_comm_notation

end C

end Reals
