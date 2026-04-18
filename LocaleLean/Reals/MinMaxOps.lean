/-
Copyright (c) 2026 LocaleLean contributors. All rights reserved.
Released under Apache 2.0 license.
-/
import LocaleLean.Reals.Max
import LocaleLean.Reals.AddOps

/-!
# Pointwise minimum and maximum on `C X` via the tensor product

For `f, g : C X = Reals →σ X` we define their pointwise minimum and maximum:

* `C.min f g := (Tensor.lift f g).comp Reals.minHom`
* `C.max f g := (Tensor.lift f g).comp Reals.maxHom`

Classically `(C.min f g)(t) = min(f(t), g(t))` and similarly for `max`.

## Order caveat — the `Lattice (C X)` obstruction

`C.min` and `C.max` do **not** witness a `Lattice` structure with respect to
the σ-frame hom pointwise order on `C X` (`f ≤ g ↔ ∀ a, f a ≤ g a`). Concrete
counterexample: for `f = id : Reals →σ Reals` and `g = ofReal 0.5`, the open
`(C.min f g)(gen 0 1)` is strictly larger than `f(gen 0 1) = gen 0 1` because
the σiSup over `MinCond`-rectangles includes generators like `gen 0.1 100`
(satisfied when the `g`-coordinate carries the upper-bound disjunct). The
classical `min(f, g) ≤ f` only implies preimage inclusion of *upper rays*,
not arbitrary opens.

The "right" order for which `C.min`/`C.max` are meet/join is the **analytic
preorder** `AnLE` (already defined in `Reals.Continuous`): `f ≤AnLE g ↔ ∀ p,
f(upperRay p) ≤ g(upperRay p)`. `AnLE` is only a preorder: antisymmetry would
require agreement on upper rays to force agreement on all of `Reals`. Three
routes to a `Lattice`:

* **(A) Bi-directional analytic order**: `f ≤' g := (∀ p, f(upperRay p) ≤
  g(upperRay p)) ∧ (∀ q, g(lowerRay q) ≤ f(lowerRay q))`. Classically the
  second conjunct witnesses the other half of pointwise comparison.
  Antisymmetry reduces to `hom_ext_of_agree_on_rays`. Probably cleanest path.
* **(B) Quotient of `AnLE`**: `C X / (AnLE ∩ AnLE.op)`. Algebraically clean
  but loses definitional-equality punch.
* **(C) Restrict codomain to `Point Reals = C Prop`** where antisymmetry is
  automatic. Stepping stone for (A)/(B).

## Main definitions

* `Reals.C.min` / `Reals.C.max` — pointfree pointwise min/max.

## Main results

* `Reals.C.min_comm` / `Reals.C.max_comm` — commutativity.
* `Reals.C.comp_min` / `Reals.C.comp_max` — naturality of post-composition.
* `Reals.C.min_pullback` / `Reals.C.max_pullback` — pullback along a locale
  map distributes over `min`/`max`.
* `Reals.C.min_AnLE_left` / `Reals.C.min_AnLE_right` — analytic-order meets.
* `Reals.C.max_AnLE_left` / `Reals.C.max_AnLE_right` — analytic-order joins.
-/

universe u v

open SigmaFrame
open scoped SigmaFrame

namespace Reals

namespace C

variable {X : Type u} [SigmaFrame X]

/-! ### Definitions -/

/-- Pointwise minimum on `C X = Reals →σ X`. Classically `t ↦ min(f t, g t)`. -/
noncomputable def min (f g : C X) : C X :=
  (SigmaFrame.Tensor.lift f g).comp Reals.minHom

/-- Pointwise maximum on `C X`. Classically `t ↦ max(f t, g t)`. -/
noncomputable def max (f g : C X) : C X :=
  (SigmaFrame.Tensor.lift f g).comp Reals.maxHom

/-! ### Generator computations -/

/-- `C.min f g` evaluated on `gen p q` is the σiSup of meet-of-images over
rectangles satisfying `MinCond (p, q)`. -/
theorem min_apply_gen (f g : C X) (p q : ℚ) :
    C.min f g (gen p q) =
      SigmaCompleteLattice.σiSup (fun (rs : RealGen × RealGen) =>
        open Classical in
        if MinCond (p, q) rs
        then f (gen rs.1.1 rs.1.2) ⊓ g (gen rs.2.1 rs.2.2)
        else (⊥ : X)) := by
  change (SigmaFrame.Tensor.lift f g).comp Reals.minHom (gen p q) = _
  rw [SigmaFrameHom.comp_apply, minHom_gen]
  unfold minFun
  rw [SigmaFrameHom.map_σiSup]
  congr 1; funext rs
  by_cases h : MinCond (p, q) rs
  · rw [if_pos h, if_pos h, SigmaFrame.Tensor.lift_tmul]
  · rw [if_neg h, if_neg h, SigmaFrameHom.map_bot]

/-! ### Commutativity

Both `min` and `max` are commutative: this follows from `swap_comp_minHom`-style
arguments via `lift_comp_swap`. We need `swap.comp minHom = minHom`, which holds
because `MinCond` is symmetric in its rectangle argument. -/

/-- `MinCond` is symmetric under swapping factors. -/
private lemma minCond_swap {pq : RealGen} {rs : RealGen × RealGen}
    (h : MinCond pq rs) : MinCond pq (rs.2, rs.1) := by
  obtain ⟨h1, h2, h3⟩ := h
  refine ⟨h2, h1, ?_⟩
  rcases h3 with h | h
  · exact Or.inr h
  · exact Or.inl h

/-- `swap` commutes with `minHom`: `swap.comp minHom = minHom`. -/
theorem swap_comp_minHom :
    (SigmaFrame.Tensor.swap : Reals ⊗σ Reals →σ Reals ⊗σ Reals).comp Reals.minHom =
      Reals.minHom := by
  apply Reals.hom_ext
  intro p q
  change SigmaFrame.Tensor.swap (Reals.minHom (gen p q)) = Reals.minHom (gen p q)
  rw [minHom_gen]
  unfold minFun
  rw [SigmaFrameHom.map_σiSup]
  apply le_antisymm
  · apply SigmaCompleteLattice.σiSup_le
    intro rs
    by_cases hrs : MinCond (p, q) rs
    · rw [if_pos hrs, SigmaFrame.Tensor.swap_tmul]
      exact SigmaCompleteLattice.le_σiSup_of_cond
        (fun r's : RealGen × RealGen =>
          SigmaFrame.Tensor.tmul (gen r's.1.1 r's.1.2) (gen r's.2.1 r's.2.2))
        (rs.2, rs.1) (minCond_swap hrs)
    · rw [if_neg hrs, SigmaFrameHom.map_bot]; exact bot_le
  · apply SigmaCompleteLattice.σiSup_cond_le
    intro rs hrs
    have hcond' : MinCond (p, q) (rs.2, rs.1) := minCond_swap hrs
    calc SigmaFrame.Tensor.tmul (gen rs.1.1 rs.1.2) (gen rs.2.1 rs.2.2)
        = SigmaFrame.Tensor.swap
            (SigmaFrame.Tensor.tmul (gen rs.2.1 rs.2.2) (gen rs.1.1 rs.1.2)) := by
          rw [SigmaFrame.Tensor.swap_tmul]
      _ ≤ SigmaCompleteLattice.σiSup (fun rs' : RealGen × RealGen =>
            SigmaFrame.Tensor.swap (open Classical in
              if MinCond (p, q) rs'
              then SigmaFrame.Tensor.tmul (gen rs'.1.1 rs'.1.2) (gen rs'.2.1 rs'.2.2)
              else ⊥)) := by
          have := SigmaCompleteLattice.le_σiSup
            (fun rs' : RealGen × RealGen =>
              SigmaFrame.Tensor.swap (open Classical in
                if MinCond (p, q) rs'
                then SigmaFrame.Tensor.tmul (gen rs'.1.1 rs'.1.2) (gen rs'.2.1 rs'.2.2)
                else ⊥))
            (rs.2, rs.1)
          calc SigmaFrame.Tensor.swap
                (SigmaFrame.Tensor.tmul (gen rs.2.1 rs.2.2) (gen rs.1.1 rs.1.2))
              = SigmaFrame.Tensor.swap (open Classical in
                  if MinCond (p, q) (rs.2, rs.1)
                  then SigmaFrame.Tensor.tmul
                    (gen (rs.2, rs.1).1.1 (rs.2, rs.1).1.2)
                    (gen (rs.2, rs.1).2.1 (rs.2, rs.1).2.2)
                  else ⊥) := by rw [if_pos hcond']
            _ ≤ _ := this

/-- **Commutativity** of `C.min`. -/
theorem min_comm (f g : C X) : C.min f g = C.min g f := by
  change (SigmaFrame.Tensor.lift f g).comp Reals.minHom =
    (SigmaFrame.Tensor.lift g f).comp Reals.minHom
  rw [← SigmaFrame.Tensor.lift_comp_swap f g, SigmaFrameHom.comp_assoc,
      swap_comp_minHom]

/-- `swap` commutes with `negPair`: `swap ∘ negPair = negPair ∘ swap`. -/
private theorem swap_comp_negPair :
    (SigmaFrame.Tensor.swap : Reals ⊗σ Reals →σ Reals ⊗σ Reals).comp Reals.negPair =
      Reals.negPair.comp SigmaFrame.Tensor.swap := by
  apply SigmaFrame.Tensor.hom_ext
  · intro a
    -- LHS (inl a) = swap (negPair (inl a)) = swap (inl (neg a)) = inr (neg a)
    -- RHS (inl a) = negPair (swap (inl a)) = negPair (inr a) = inr (neg a)
    rw [SigmaFrameHom.comp_apply, SigmaFrameHom.comp_apply,
        negPair_inl, SigmaFrame.Tensor.swap_inl, SigmaFrame.Tensor.swap_inl,
        negPair_inr]
  · intro b
    -- LHS (inr b) = swap (negPair (inr b)) = swap (inr (neg b)) = inl (neg b)
    -- RHS (inr b) = negPair (swap (inr b)) = negPair (inl b) = inl (neg b)
    rw [SigmaFrameHom.comp_apply, SigmaFrameHom.comp_apply,
        negPair_inr, SigmaFrame.Tensor.swap_inr, SigmaFrame.Tensor.swap_inr,
        negPair_inl]

/-- `swap` commutes with `maxHom` — derived from the duality `maxHom = negPair ∘
minHom ∘ neg` and the corresponding fact for `minHom`. -/
theorem swap_comp_maxHom :
    (SigmaFrame.Tensor.swap : Reals ⊗σ Reals →σ Reals ⊗σ Reals).comp Reals.maxHom =
      Reals.maxHom := by
  change (SigmaFrame.Tensor.swap).comp (Reals.negPair.comp (Reals.minHom.comp Reals.neg)) =
    Reals.negPair.comp (Reals.minHom.comp Reals.neg)
  rw [← SigmaFrameHom.comp_assoc SigmaFrame.Tensor.swap Reals.negPair,
      swap_comp_negPair, SigmaFrameHom.comp_assoc Reals.negPair,
      ← SigmaFrameHom.comp_assoc SigmaFrame.Tensor.swap Reals.minHom Reals.neg,
      swap_comp_minHom]

/-- **Commutativity** of `C.max`. -/
theorem max_comm (f g : C X) : C.max f g = C.max g f := by
  change (SigmaFrame.Tensor.lift f g).comp Reals.maxHom =
    (SigmaFrame.Tensor.lift g f).comp Reals.maxHom
  rw [← SigmaFrame.Tensor.lift_comp_swap f g, SigmaFrameHom.comp_assoc,
      swap_comp_maxHom]

/-! ### Naturality under post-composition / pullback -/

/-- `C.min` commutes with post-composition by any σ-frame hom. -/
theorem comp_min {Y : Type v} [SigmaFrame Y] (h : X →σ Y) (f g : C X) :
    h.comp (C.min f g) = C.min (h.comp f) (h.comp g) := by
  change h.comp ((SigmaFrame.Tensor.lift f g).comp Reals.minHom) =
    (SigmaFrame.Tensor.lift (h.comp f) (h.comp g)).comp Reals.minHom
  rw [← SigmaFrameHom.comp_assoc, SigmaFrame.Tensor.comp_lift]

/-- `C.max` commutes with post-composition by any σ-frame hom. -/
theorem comp_max {Y : Type v} [SigmaFrame Y] (h : X →σ Y) (f g : C X) :
    h.comp (C.max f g) = C.max (h.comp f) (h.comp g) := by
  change h.comp ((SigmaFrame.Tensor.lift f g).comp Reals.maxHom) =
    (SigmaFrame.Tensor.lift (h.comp f) (h.comp g)).comp Reals.maxHom
  rw [← SigmaFrameHom.comp_assoc, SigmaFrame.Tensor.comp_lift]

/-- Pullback distributes over `C.min`. -/
theorem min_pullback {Y : Type u} [SigmaFrame Y] (g : X →σ Y) (f₁ f₂ : C X) :
    pullback g (C.min f₁ f₂) = C.min (pullback g f₁) (pullback g f₂) :=
  comp_min g f₁ f₂

/-- Pullback distributes over `C.max`. -/
theorem max_pullback {Y : Type u} [SigmaFrame Y] (g : X →σ Y) (f₁ f₂ : C X) :
    pullback g (C.max f₁ f₂) = C.max (pullback g f₁) (pullback g f₂) :=
  comp_max g f₁ f₂

/-! ### Analytic-order monotonicity

`C.min f g` is below both `f` and `g` in the analytic order `AnLE` (comparison
of preimages of upper rays). Symmetrically, `C.max f g` is above both. -/

/-- The σ-frame hom pointwise order on `C X` is monotone in pullback along
`Tensor.lift` componentwise. (Stated as a private lemma; proved via
`SigmaFrame.Tensor.lift_inl/inr`.) -/
private theorem lift_inl_le {f g : C X} :
    (SigmaFrame.Tensor.lift f g).comp
      (SigmaFrame.Tensor.inl : Reals →σ Reals ⊗σ Reals) = f := by
  apply DFunLike.ext; intro a
  rw [SigmaFrameHom.comp_apply, SigmaFrame.Tensor.lift_inl]

private theorem lift_inr_le {f g : C X} :
    (SigmaFrame.Tensor.lift f g).comp
      (SigmaFrame.Tensor.inr : Reals →σ Reals ⊗σ Reals) = g := by
  apply DFunLike.ext; intro a
  rw [SigmaFrameHom.comp_apply, SigmaFrame.Tensor.lift_inr]

/-- **Analytic-order meet — left**: `C.min f g ≤AnLE f`. Classically `min(f, g)(t)
≤ f(t)`, so the preimage of any upper ray under `C.min f g` is contained in the
preimage under `f`. -/
theorem min_AnLE_left (f g : C X) : AnLE (C.min f g) f := by
  intro p
  rw [upperRay, SigmaFrameHom.map_σSup, SigmaFrameHom.map_σSup]
  apply SigmaCompleteLattice.σSup_le
  intro n
  rw [min_apply_gen]
  apply SigmaCompleteLattice.σiSup_cond_le
  intro rs hrs
  obtain ⟨h1, _, _⟩ := hrs
  -- f(gen rs.1.1 rs.1.2) ⊓ g(...) ≤ f(gen rs.1.1 rs.1.2) ≤ f(gen p (p + N)) for some N.
  refine inf_le_left.trans ?_
  obtain ⟨N, hN⟩ : ∃ N : ℕ, rs.1.2 - p < (N : ℚ) := exists_nat_gt _
  have hle : gen rs.1.1 rs.1.2 ≤ gen p (p + (N : ℚ)) := by
    apply gen_le_gen
    · exact h1.le
    · linarith
  exact (SigmaFrameHomClass.monotone f hle).trans
    (SigmaCompleteLattice.le_σSup (fun i : ℕ => f (gen p (p + (i : ℚ)))) N)

/-- **Analytic-order meet — right**: `C.min f g ≤AnLE g`. By commutativity. -/
theorem min_AnLE_right (f g : C X) : AnLE (C.min f g) g := by
  rw [min_comm]; exact min_AnLE_left g f

/-! ### Lower-ray dual: `g(lowerRay q) ≤ (C.min f g)(lowerRay q)`

Classically `min(f, g)(t) < q ⟸ g(t) < q`, so the preimage inclusion goes
the *other* direction on lower rays. Pointfreely, this follows from the key
inclusion `inl (lowerRay q) ≤ minHom (lowerRay q)` (and its `inr` variant) in
`Reals ⊗σ Reals`. Together with `min_AnLE_left/right`, this gives the full
preorder bound (lower bound under analytic, upper bound under reverse-analytic
on lower rays).

Used in `max_AnLE_left/right` via the negation duality `maxHom = negPair ∘
minHom ∘ neg`. -/

/-- **Key lemma**: in `Reals ⊗σ Reals`, the `inl`-image of any `lowerRay q` is
contained in the `minHom`-image. Witnessed by R3 + R4 expansion: each
interpolated rectangle inside `gen (q-n) q × ℝ` has its first coordinate
strictly below `q`, so it satisfies `MinCond (q-m, q)` for sufficiently large `m`. -/
theorem inl_lowerRay_le_minHom_lowerRay (q : ℚ) :
    (SigmaFrame.Tensor.inl : Reals →σ Reals ⊗σ Reals) (lowerRay q) ≤
      Reals.minHom (lowerRay q) := by
  rw [lowerRay, SigmaFrameHom.map_σSup, SigmaFrameHom.map_σSup]
  apply SigmaCompleteLattice.σSup_le
  intro n
  -- Goal: inl (gen (q-n) q) ≤ σSup_m minHom (gen (q-m) q)
  rw [gen_eq_σiSup_interp (q - (n : ℚ)) q, SigmaFrameHom.map_σiSup_if]
  apply SigmaCompleteLattice.σiSup_cond_le
  intro b hb
  obtain ⟨_, _, hb_lt_q⟩ := hb
  -- inl (unit b) = inl (gen b.1 b.2). Show ≤ σSup_m minFun (q-m, q).
  -- Expand inl (gen b.1 b.2) = tmul (gen b.1 b.2) ⊤ = σiSup_cd tmul ... gen cd.
  change SigmaFrame.Tensor.inl (gen b.1 b.2) ≤ _
  have htmul_top :
      (SigmaFrame.Tensor.inl : Reals →σ Reals ⊗σ Reals) (gen b.1 b.2) =
        SigmaFrame.Tensor.tmul (gen b.1 b.2) ⊤ := by
    rw [SigmaFrame.Tensor.tmul_def, map_top, inf_top_eq]
  rw [htmul_top]
  -- Expand ⊤ = σiSup over RealGen of gen.
  have h_top : (⊤ : Reals) =
      SigmaCompleteLattice.σiSup (fun cd : RealGen => gen cd.1 cd.2) := by
    rw [top_eq_σiSup_gen]; rfl
  rw [h_top, SigmaFrame.Tensor.tmul_σiSup_right]
  apply SigmaCompleteLattice.σiSup_le
  intro cd
  -- For each cd : RealGen, pick m : ℕ with q - m < cd.1 (so MinCond holds with b.2 < q).
  obtain ⟨m, hm⟩ : ∃ m : ℕ, q - cd.1 < (m : ℚ) := exists_nat_gt _
  have hqm_cd1 : q - (m : ℚ) < cd.1 := by linarith
  -- Also need q - m < b.1 for the first coord. b.1 > q - n already; if m ≥ n, q-m ≤ q-n < b.1.
  -- Take m' = max m n.
  obtain ⟨m', hm'1, hm'2⟩ : ∃ m' : ℕ, q - cd.1 < (m' : ℚ) ∧ q - b.1 < (m' : ℚ) := by
    obtain ⟨m'', hm''⟩ : ∃ m'' : ℕ, Max.max (q - cd.1) (q - b.1) < (m'' : ℚ) :=
      exists_nat_gt _
    exact ⟨m'', (le_max_left _ _).trans_lt hm'', (le_max_right _ _).trans_lt hm''⟩
  have hqm'_cd1 : q - (m' : ℚ) < cd.1 := by linarith
  have hqm'_b1 : q - (m' : ℚ) < b.1 := by linarith
  -- MinCond (q-m', q) ((b.1, b.2), (cd.1, cd.2)).
  have hcond : MinCond (q - (m' : ℚ), q) ((b.1, b.2), (cd.1, cd.2)) :=
    ⟨hqm'_b1, hqm'_cd1, Or.inl hb_lt_q⟩
  calc SigmaFrame.Tensor.tmul (gen b.1 b.2) (gen cd.1 cd.2)
      ≤ minFun (q - (m' : ℚ), q) :=
        SigmaCompleteLattice.le_σiSup_of_cond
          (fun rs : RealGen × RealGen =>
            SigmaFrame.Tensor.tmul (gen rs.1.1 rs.1.2) (gen rs.2.1 rs.2.2))
          ((b.1, b.2), (cd.1, cd.2)) hcond
    _ = Reals.minHom (gen (q - (m' : ℚ)) q) := (minHom_gen _ _).symm
    _ ≤ SigmaCompleteLattice.σSup
          (fun n : ℕ => Reals.minHom (gen (q - (n : ℚ)) q)) :=
        SigmaCompleteLattice.le_σSup
          (fun n : ℕ => Reals.minHom (gen (q - (n : ℚ)) q)) m'

/-- The `inr` variant: `inr (lowerRay q) ≤ minHom (lowerRay q)`. By swap-symmetry
through `swap_comp_minHom`. -/
theorem inr_lowerRay_le_minHom_lowerRay (q : ℚ) :
    (SigmaFrame.Tensor.inr : Reals →σ Reals ⊗σ Reals) (lowerRay q) ≤
      Reals.minHom (lowerRay q) := by
  -- inr = swap ∘ inl, and swap.comp minHom = minHom.
  have hinr_eq : (SigmaFrame.Tensor.inr : Reals →σ Reals ⊗σ Reals) =
      (SigmaFrame.Tensor.swap : Reals ⊗σ Reals →σ Reals ⊗σ Reals).comp
        (SigmaFrame.Tensor.inl : Reals →σ Reals ⊗σ Reals) := by
    apply DFunLike.ext; intro a
    rw [SigmaFrameHom.comp_apply, SigmaFrame.Tensor.swap_inl]
  rw [hinr_eq, SigmaFrameHom.comp_apply]
  calc SigmaFrame.Tensor.swap
        ((SigmaFrame.Tensor.inl : Reals →σ Reals ⊗σ Reals) (lowerRay q))
      ≤ SigmaFrame.Tensor.swap (Reals.minHom (lowerRay q)) :=
        SigmaFrameHomClass.monotone _ (inl_lowerRay_le_minHom_lowerRay q)
    _ = Reals.minHom (lowerRay q) := by
        change ((SigmaFrame.Tensor.swap : Reals ⊗σ Reals →σ Reals ⊗σ Reals).comp
          Reals.minHom) (lowerRay q) = _
        rw [swap_comp_minHom]

/-- **Lower-ray meet bound**: `f (lowerRay q) ≤ (C.min f g) (lowerRay q)`.
Pointfree analog of `f(t) < q ⟹ min(f(t), g(t)) < q`. -/
theorem min_lowerRay_left (f g : C X) (q : ℚ) :
    f (lowerRay q) ≤ (C.min f g) (lowerRay q) := by
  -- f = (lift f g).comp inl, so f(lowerRay q) = (lift f g)(inl (lowerRay q)).
  have hlift_inl : (SigmaFrame.Tensor.lift f g).comp
      (SigmaFrame.Tensor.inl : Reals →σ Reals ⊗σ Reals) = f := by
    apply DFunLike.ext; intro a
    rw [SigmaFrameHom.comp_apply, SigmaFrame.Tensor.lift_inl]
  have hf : f (lowerRay q) = (SigmaFrame.Tensor.lift f g)
      ((SigmaFrame.Tensor.inl : Reals →σ Reals ⊗σ Reals) (lowerRay q)) := by
    rw [show (SigmaFrame.Tensor.lift f g)
      ((SigmaFrame.Tensor.inl : Reals →σ Reals ⊗σ Reals) (lowerRay q)) =
      ((SigmaFrame.Tensor.lift f g).comp
        (SigmaFrame.Tensor.inl : Reals →σ Reals ⊗σ Reals)) (lowerRay q) from rfl,
      hlift_inl]
  rw [hf]
  exact SigmaFrameHomClass.monotone _ (inl_lowerRay_le_minHom_lowerRay q)

/-- The `g`-version of the lower-ray meet bound. -/
theorem min_lowerRay_right (f g : C X) (q : ℚ) :
    g (lowerRay q) ≤ (C.min f g) (lowerRay q) := by
  rw [min_comm]; exact min_lowerRay_left g f q

/-! ### Analytic-order joins for `C.max`

Derived via the negation duality + `inl_lowerRay_le_minHom_lowerRay`. -/

/-- `inl (upperRay p) ≤ maxHom (upperRay p)`: the pointfree analog of
`max⁻¹(Ioi p) ⊇ π₁⁻¹(Ioi p)` (since `max(x, y) > p ⟸ x > p`). Proved by
pulling `maxHom` through the duality `maxHom = negPair ∘ minHom ∘ neg`. -/
private theorem inl_upperRay_le_maxHom_upperRay (p : ℚ) :
    (SigmaFrame.Tensor.inl : Reals →σ Reals ⊗σ Reals) (upperRay p) ≤
      Reals.maxHom (upperRay p) := by
  -- maxHom (upperRay p) = negPair (minHom (neg (upperRay p)))
  --                    = negPair (minHom (lowerRay (-p)))
  --                    ≥ negPair (inl (lowerRay (-p)))   [by inl_lowerRay_le + neg-monotonicity]
  --                    = inl (neg (lowerRay (-p)))       [by negPair_inl]
  --                    = inl (upperRay p)                [by neg_lowerRay]
  change (SigmaFrame.Tensor.inl : Reals →σ Reals ⊗σ Reals) (upperRay p) ≤
    Reals.negPair (Reals.minHom (Reals.neg (upperRay p)))
  rw [Reals.neg_upperRay]
  calc (SigmaFrame.Tensor.inl : Reals →σ Reals ⊗σ Reals) (upperRay p)
      = SigmaFrame.Tensor.inl (Reals.neg (lowerRay (-p))) := by
        rw [Reals.neg_lowerRay]; congr 1; ring
    _ = Reals.negPair
          ((SigmaFrame.Tensor.inl : Reals →σ Reals ⊗σ Reals) (lowerRay (-p))) :=
        (negPair_inl _).symm
    _ ≤ Reals.negPair (Reals.minHom (lowerRay (-p))) :=
        SigmaFrameHomClass.monotone _ (inl_lowerRay_le_minHom_lowerRay (-p))

/-- The `inr` variant for `maxHom`. -/
private theorem inr_upperRay_le_maxHom_upperRay (p : ℚ) :
    (SigmaFrame.Tensor.inr : Reals →σ Reals ⊗σ Reals) (upperRay p) ≤
      Reals.maxHom (upperRay p) := by
  change (SigmaFrame.Tensor.inr : Reals →σ Reals ⊗σ Reals) (upperRay p) ≤
    Reals.negPair (Reals.minHom (Reals.neg (upperRay p)))
  rw [Reals.neg_upperRay]
  calc (SigmaFrame.Tensor.inr : Reals →σ Reals ⊗σ Reals) (upperRay p)
      = SigmaFrame.Tensor.inr (Reals.neg (lowerRay (-p))) := by
        rw [Reals.neg_lowerRay]; congr 1; ring
    _ = Reals.negPair
          ((SigmaFrame.Tensor.inr : Reals →σ Reals ⊗σ Reals) (lowerRay (-p))) :=
        (negPair_inr _).symm
    _ ≤ Reals.negPair (Reals.minHom (lowerRay (-p))) :=
        SigmaFrameHomClass.monotone _ (inr_lowerRay_le_minHom_lowerRay (-p))

/-- **Analytic-order join — left**: `f ≤AnLE C.max f g`. Pointfree analog of
`f(t) ≤ max(f(t), g(t))`. -/
theorem max_AnLE_left (f g : C X) : AnLE f (C.max f g) := by
  intro p
  -- f(upperRay p) = (lift f g)(inl (upperRay p)) ≤ (lift f g)(maxHom (upperRay p))
  --               = (C.max f g)(upperRay p).
  have hlift_inl : (SigmaFrame.Tensor.lift f g).comp
      (SigmaFrame.Tensor.inl : Reals →σ Reals ⊗σ Reals) = f := by
    apply DFunLike.ext; intro a
    rw [SigmaFrameHom.comp_apply, SigmaFrame.Tensor.lift_inl]
  have hf : f (upperRay p) = (SigmaFrame.Tensor.lift f g)
      ((SigmaFrame.Tensor.inl : Reals →σ Reals ⊗σ Reals) (upperRay p)) := by
    rw [show (SigmaFrame.Tensor.lift f g)
      ((SigmaFrame.Tensor.inl : Reals →σ Reals ⊗σ Reals) (upperRay p)) =
      ((SigmaFrame.Tensor.lift f g).comp
        (SigmaFrame.Tensor.inl : Reals →σ Reals ⊗σ Reals)) (upperRay p) from rfl,
      hlift_inl]
  rw [hf]
  exact SigmaFrameHomClass.monotone _ (inl_upperRay_le_maxHom_upperRay p)

/-- **Analytic-order join — right**: `g ≤AnLE C.max f g`. By commutativity. -/
theorem max_AnLE_right (f g : C X) : AnLE g (C.max f g) := by
  rw [max_comm]; exact max_AnLE_left g f

/-! ### Headline meet identity on upper rays

The `Lattice (C X)`-style headline: on every upper ray, `C.min` evaluates to
the meet of the components. Proved via the structural identity
`minHom (upperRay p) = tmul (upperRay p) (upperRay p)` in `Reals ⊗σ Reals`
(both directions). The forward `≤` is a consequence of `min_AnLE_left/right`;
the backward `≥` requires R3-expansion of each `gen p (p+n)` factor and
choosing a tube `(p, p+k)` wide enough for each interpolated rectangle. -/

/-- The structural identity `minHom (upperRay p) = tmul (upperRay p) (upperRay p)`.
Together with `Tensor.lift`, this collapses `(C.min f g)(upperRay p)` to
`f(upperRay p) ⊓ g(upperRay p)` — the universal-property statement for `C.min`
as a meet on the analytic upper-ray side. -/
theorem minHom_upperRay (p : ℚ) :
    Reals.minHom (upperRay p) =
      SigmaFrame.Tensor.tmul (upperRay p) (upperRay p) := by
  apply le_antisymm
  · -- Forward: each MinCond rectangle has gen rs.1.1 rs.1.2 ≤ upperRay p (via p < rs.1.1)
    -- and gen rs.2.1 rs.2.2 ≤ upperRay p, so tmul ≤ tmul (upperRay p) (upperRay p).
    rw [upperRay, SigmaFrameHom.map_σSup]
    apply SigmaCompleteLattice.σSup_le
    intro n
    rw [minHom_gen]
    unfold minFun
    apply SigmaCompleteLattice.σiSup_cond_le
    intro rs hrs
    obtain ⟨h1, h2, _⟩ := hrs
    -- gen rs.1.1 rs.1.2 ≤ upperRay p (p < rs.1.1), similarly for the second factor.
    have hle1 : gen rs.1.1 rs.1.2 ≤ upperRay p := by
      obtain ⟨N, hN⟩ : ∃ N : ℕ, rs.1.2 - p < (N : ℚ) := exists_nat_gt _
      calc gen rs.1.1 rs.1.2 ≤ gen p (p + (N : ℚ)) :=
              gen_le_gen h1.le (by linarith)
        _ ≤ upperRay p := by
            rw [upperRay]
            exact SigmaCompleteLattice.le_σSup
              (fun n : ℕ => gen p (p + (n : ℚ))) N
    have hle2 : gen rs.2.1 rs.2.2 ≤ upperRay p := by
      obtain ⟨N, hN⟩ : ∃ N : ℕ, rs.2.2 - p < (N : ℚ) := exists_nat_gt _
      calc gen rs.2.1 rs.2.2 ≤ gen p (p + (N : ℚ)) :=
              gen_le_gen h2.le (by linarith)
        _ ≤ upperRay p := by
            rw [upperRay]
            exact SigmaCompleteLattice.le_σSup
              (fun n : ℕ => gen p (p + (n : ℚ))) N
    rw [SigmaFrame.Tensor.tmul_def, SigmaFrame.Tensor.tmul_def]
    exact inf_le_inf (SigmaFrameHomClass.monotone _ hle1)
                    (SigmaFrameHomClass.monotone _ hle2)
  · -- Backward: distribute tmul over σSup, then for each (n, m), use R3 on both factors,
    -- and for each interpolant pair pick k > max(b, d) - p so MinCond (p, p+k) holds.
    rw [upperRay, SigmaFrame.Tensor.tmul_σSup_left]
    apply SigmaCompleteLattice.σSup_le
    intro n
    rw [SigmaFrame.Tensor.tmul_σSup_right]
    apply SigmaCompleteLattice.σSup_le
    intro m
    -- Goal: tmul (gen p (p+n)) (gen p (p+m)) ≤ minHom (upperRay p)
    rw [gen_eq_σiSup_interp p (p + (n : ℚ)),
        SigmaFrame.Tensor.tmul_σiSup_left]
    apply SigmaCompleteLattice.σiSup_le
    intro b
    by_cases hb : p < b.1 ∧ b.1 < b.2 ∧ b.2 < p + (n : ℚ)
    swap
    · simp [hb, SigmaFrame.Tensor.tmul_def]
    rw [if_pos hb]
    rw [gen_eq_σiSup_interp p (p + (m : ℚ)),
        SigmaFrame.Tensor.tmul_σiSup_right]
    apply SigmaCompleteLattice.σiSup_le
    intro d
    by_cases hd : p < d.1 ∧ d.1 < d.2 ∧ d.2 < p + (m : ℚ)
    swap
    · simp [hd, SigmaFrame.Tensor.tmul_def]
    rw [if_pos hd]
    -- Pick k : ℕ with k > max(b.2 - p, d.2 - p), so b.2 < p+k and d.2 < p+k.
    obtain ⟨k, hk⟩ : ∃ k : ℕ, Max.max (b.2 - p) (d.2 - p) < (k : ℚ) :=
      exists_nat_gt _
    have hb2_lt : b.2 < p + (k : ℚ) := by
      have := (le_max_left (b.2 - p) (d.2 - p)).trans_lt hk
      linarith
    have hd2_lt : d.2 < p + (k : ℚ) := by
      have := (le_max_right (b.2 - p) (d.2 - p)).trans_lt hk
      linarith
    have hcond : MinCond (p, p + (k : ℚ)) ((b.1, b.2), (d.1, d.2)) :=
      ⟨hb.1, hd.1, Or.inl hb2_lt⟩
    calc SigmaFrame.Tensor.tmul (gen b.1 b.2) (gen d.1 d.2)
        ≤ minFun (p, p + (k : ℚ)) :=
          SigmaCompleteLattice.le_σiSup_of_cond
            (fun rs : RealGen × RealGen =>
              SigmaFrame.Tensor.tmul (gen rs.1.1 rs.1.2) (gen rs.2.1 rs.2.2))
            ((b.1, b.2), (d.1, d.2)) hcond
      _ = Reals.minHom (gen p (p + (k : ℚ))) := (minHom_gen _ _).symm
      _ ≤ Reals.minHom (upperRay p) := by
          apply SigmaFrameHomClass.monotone
          rw [upperRay]
          exact SigmaCompleteLattice.le_σSup
            (fun n : ℕ => gen p (p + (n : ℚ))) k

/-- **Headline meet identity on upper rays**: `(C.min f g)(upperRay p) =
f(upperRay p) ⊓ g(upperRay p)`. The pointfree characterization of `C.min` as
the analytic meet on the upper-ray-comparison side. -/
theorem min_upperRay (f g : C X) (p : ℚ) :
    (C.min f g) (upperRay p) = f (upperRay p) ⊓ g (upperRay p) := by
  change (SigmaFrame.Tensor.lift f g) (Reals.minHom (upperRay p)) = _
  rw [minHom_upperRay, SigmaFrame.Tensor.lift_tmul]

/-! ### Headline join identity on lower rays

Dually: `(C.min f g)(lowerRay q) = f(lowerRay q) ⊔ g(lowerRay q)`. Pointfree
analog of `min(f, g)(t) < q ⟺ f(t) < q ∨ g(t) < q`. The structural identity
`minHom (lowerRay q) = inl (lowerRay q) ⊔ inr (lowerRay q)` carries the work. -/

/-- The structural lower-ray identity for `minHom`. -/
theorem minHom_lowerRay (q : ℚ) :
    Reals.minHom (lowerRay q) =
      (SigmaFrame.Tensor.inl : Reals →σ Reals ⊗σ Reals) (lowerRay q) ⊔
      (SigmaFrame.Tensor.inr : Reals →σ Reals ⊗σ Reals) (lowerRay q) := by
  apply le_antisymm
  · -- LHS ≤ RHS: each MinCond rectangle has either t₁ < q (inl side) or t₂ < q (inr side).
    rw [lowerRay, SigmaFrameHom.map_σSup]
    apply SigmaCompleteLattice.σSup_le
    intro n
    rw [minHom_gen]
    unfold minFun
    apply SigmaCompleteLattice.σiSup_cond_le
    intro rs hrs
    obtain ⟨_, _, h3⟩ := hrs
    rcases h3 with ht | hu
    · -- t₁ < q: tmul ≤ inl (gen rs.1.1 rs.1.2) ≤ inl (lowerRay q).
      have hle : gen rs.1.1 rs.1.2 ≤ lowerRay q := by
        obtain ⟨N, hN⟩ : ∃ N : ℕ, q - rs.1.1 < (N : ℚ) := exists_nat_gt _
        calc gen rs.1.1 rs.1.2 ≤ gen (q - (N : ℚ)) q :=
                gen_le_gen (by linarith) ht.le
          _ ≤ lowerRay q := by
              rw [lowerRay]
              exact SigmaCompleteLattice.le_σSup
                (fun n : ℕ => gen (q - (n : ℚ)) q) N
      calc SigmaFrame.Tensor.tmul (gen rs.1.1 rs.1.2) (gen rs.2.1 rs.2.2)
          ≤ (SigmaFrame.Tensor.inl : Reals →σ Reals ⊗σ Reals) (gen rs.1.1 rs.1.2) := by
            rw [SigmaFrame.Tensor.tmul_def]; exact inf_le_left
        _ ≤ (SigmaFrame.Tensor.inl : Reals →σ Reals ⊗σ Reals) (lowerRay q) :=
            SigmaFrameHomClass.monotone _ hle
        _ ≤ _ := le_sup_left
    · -- t₂ < q: similar via inr.
      have hle : gen rs.2.1 rs.2.2 ≤ lowerRay q := by
        obtain ⟨N, hN⟩ : ∃ N : ℕ, q - rs.2.1 < (N : ℚ) := exists_nat_gt _
        calc gen rs.2.1 rs.2.2 ≤ gen (q - (N : ℚ)) q :=
                gen_le_gen (by linarith) hu.le
          _ ≤ lowerRay q := by
              rw [lowerRay]
              exact SigmaCompleteLattice.le_σSup
                (fun n : ℕ => gen (q - (n : ℚ)) q) N
      calc SigmaFrame.Tensor.tmul (gen rs.1.1 rs.1.2) (gen rs.2.1 rs.2.2)
          ≤ (SigmaFrame.Tensor.inr : Reals →σ Reals ⊗σ Reals) (gen rs.2.1 rs.2.2) := by
            rw [SigmaFrame.Tensor.tmul_def]; exact inf_le_right
        _ ≤ (SigmaFrame.Tensor.inr : Reals →σ Reals ⊗σ Reals) (lowerRay q) :=
            SigmaFrameHomClass.monotone _ hle
        _ ≤ _ := le_sup_right
  · -- RHS ≤ LHS: from inl_lowerRay_le_minHom_lowerRay and inr_*.
    exact sup_le (inl_lowerRay_le_minHom_lowerRay q) (inr_lowerRay_le_minHom_lowerRay q)

/-- **Headline join identity on lower rays**: `(C.min f g)(lowerRay q) =
f(lowerRay q) ⊔ g(lowerRay q)`. -/
theorem min_lowerRay (f g : C X) (q : ℚ) :
    (C.min f g) (lowerRay q) = f (lowerRay q) ⊔ g (lowerRay q) := by
  change (SigmaFrame.Tensor.lift f g) (Reals.minHom (lowerRay q)) = _
  rw [minHom_lowerRay, SigmaFrameHom.map_sup]
  congr 1
  · change ((SigmaFrame.Tensor.lift f g).comp
      (SigmaFrame.Tensor.inl : Reals →σ Reals ⊗σ Reals)) (lowerRay q) = _
    rw [show (SigmaFrame.Tensor.lift f g).comp
      (SigmaFrame.Tensor.inl : Reals →σ Reals ⊗σ Reals) = f from by
      apply DFunLike.ext; intro a
      rw [SigmaFrameHom.comp_apply, SigmaFrame.Tensor.lift_inl]]
  · change ((SigmaFrame.Tensor.lift f g).comp
      (SigmaFrame.Tensor.inr : Reals →σ Reals ⊗σ Reals)) (lowerRay q) = _
    rw [show (SigmaFrame.Tensor.lift f g).comp
      (SigmaFrame.Tensor.inr : Reals →σ Reals ⊗σ Reals) = g from by
      apply DFunLike.ext; intro a
      rw [SigmaFrameHom.comp_apply, SigmaFrame.Tensor.lift_inr]]

/-! ### `max` headline identities by duality -/

/-- **Headline join identity on upper rays**: `(C.max f g)(upperRay p) =
f(upperRay p) ⊔ g(upperRay p)`. Derived via `maxHom = negPair ∘ minHom ∘ neg`
+ `min_lowerRay` + `neg_upperRay`. -/
theorem max_upperRay (f g : C X) (p : ℚ) :
    (C.max f g) (upperRay p) = f (upperRay p) ⊔ g (upperRay p) := by
  -- C.max f g = (lift f g).comp maxHom = (lift (f.comp neg) (g.comp neg)).comp (minHom.comp neg)
  -- (C.max f g)(upperRay p) = (C.min (f.comp neg) (g.comp neg))(neg (upperRay p))
  --                        = (C.min (f.comp neg) (g.comp neg))(lowerRay (-p))
  --                        = (f.comp neg)(lowerRay (-p)) ⊔ (g.comp neg)(lowerRay (-p))
  --                        = f(upperRay p) ⊔ g(upperRay p)  [via neg_lowerRay]
  change (SigmaFrame.Tensor.lift f g) (Reals.maxHom (upperRay p)) = _
  unfold maxHom
  rw [SigmaFrameHom.comp_apply, SigmaFrameHom.comp_apply, Reals.neg_upperRay]
  -- goal: (lift f g)(negPair (minHom (lowerRay (-p)))) = f(upperRay p) ⊔ g(upperRay p)
  have hcomp : (SigmaFrame.Tensor.lift f g) (Reals.negPair
        (Reals.minHom (lowerRay (-p)))) =
      (SigmaFrame.Tensor.lift (f.comp Reals.neg) (g.comp Reals.neg))
        (Reals.minHom (lowerRay (-p))) := by
    rw [show (SigmaFrame.Tensor.lift f g) (Reals.negPair
          (Reals.minHom (lowerRay (-p)))) =
        ((SigmaFrame.Tensor.lift f g).comp Reals.negPair)
          (Reals.minHom (lowerRay (-p))) from rfl, lift_comp_negPair]
  rw [hcomp]
  -- Now goal: (lift (f.comp neg) (g.comp neg))(minHom (lowerRay (-p))) = f(upperRay p) ⊔ g(upperRay p)
  -- LHS = (C.min (f.comp neg) (g.comp neg))(lowerRay (-p))  by definition.
  show (C.min (f.comp Reals.neg) (g.comp Reals.neg)) (lowerRay (-p)) =
    f (upperRay p) ⊔ g (upperRay p)
  rw [min_lowerRay]
  congr 1 <;>
  · rw [SigmaFrameHom.comp_apply, Reals.neg_lowerRay]
    congr 1; ring

/-- **Headline meet identity on lower rays**: `(C.max f g)(lowerRay q) =
f(lowerRay q) ⊓ g(lowerRay q)`. Derived via duality from `min_upperRay`. -/
theorem max_lowerRay (f g : C X) (q : ℚ) :
    (C.max f g) (lowerRay q) = f (lowerRay q) ⊓ g (lowerRay q) := by
  change (SigmaFrame.Tensor.lift f g) (Reals.maxHom (lowerRay q)) = _
  unfold maxHom
  rw [SigmaFrameHom.comp_apply, SigmaFrameHom.comp_apply, Reals.neg_lowerRay]
  have hcomp : (SigmaFrame.Tensor.lift f g) (Reals.negPair
        (Reals.minHom (upperRay (-q)))) =
      (SigmaFrame.Tensor.lift (f.comp Reals.neg) (g.comp Reals.neg))
        (Reals.minHom (upperRay (-q))) := by
    rw [show (SigmaFrame.Tensor.lift f g) (Reals.negPair
          (Reals.minHom (upperRay (-q)))) =
        ((SigmaFrame.Tensor.lift f g).comp Reals.negPair)
          (Reals.minHom (upperRay (-q))) from rfl, lift_comp_negPair]
  rw [hcomp]
  show (C.min (f.comp Reals.neg) (g.comp Reals.neg)) (upperRay (-q)) =
    f (lowerRay q) ⊓ g (lowerRay q)
  rw [min_upperRay]
  congr 1 <;>
  · rw [SigmaFrameHom.comp_apply, Reals.neg_upperRay]
    congr 1; ring

/-! ### Constants preservation -/

/-- **Constants min**: `C.min (ofReal x) (ofReal y) = ofReal (min x y)`. The
pointfree analog of `min(x, y)` as a pointwise operation on constants.

Proof mirrors `add_ofReal_ofReal`: on `gen p q`, split on whether
`p < min x y < q`. Positive case builds a witness rectangle via density
(WLOG `x ≤ y`, so `x < q` from the disjunction, and we pick `r₁ ∈ (p, x)`,
`t₁ ∈ (x, q)`, etc.). Negative case shows every `MinCond`-rectangle with
`x`, `y` inside contradicts `¬(p < min x y < q)`. -/
theorem min_ofReal_ofReal (x y : ℝ) :
    C.min (ofReal x : C X) (ofReal y) = (ofReal (Min.min x y) : C X) := by
  apply Reals.hom_ext
  intro p q
  rw [C.min_apply_gen]
  by_cases hpq : (p : ℝ) < Min.min x y ∧ Min.min x y < (q : ℝ)
  · -- Positive: LHS = ⊤ via a witness rectangle with both constants inside.
    rw [ofReal_gen_of_mem _ _ _ hpq]
    obtain ⟨hpmin, hminq⟩ := hpq
    have hpx : (p : ℝ) < x := hpmin.trans_le (min_le_left _ _)
    have hpy : (p : ℝ) < y := hpmin.trans_le (min_le_right _ _)
    -- WLOG x ≤ y; then min x y = x, so x < q (from hminq).
    rcases le_total x y with hxy | hyx
    · have hxq : x < (q : ℝ) := by
        rw [min_eq_left hxy] at hminq; exact hminq
      obtain ⟨r₁, hpr₁, hr₁x⟩ := exists_rat_btwn hpx
      obtain ⟨t₁, hxt₁, ht₁q⟩ := exists_rat_btwn hxq
      obtain ⟨r₂, hpr₂, hr₂y⟩ := exists_rat_btwn hpy
      obtain ⟨t₂, hyt₂⟩ := exists_rat_gt y
      have hcond : MinCond (p, q) ((r₁, t₁), (r₂, t₂)) := by
        refine ⟨?_, ?_, Or.inl ?_⟩
        · exact_mod_cast hpr₁
        · exact_mod_cast hpr₂
        · exact_mod_cast ht₁q
      have hterm : (ofReal x : C X) (gen r₁ t₁) ⊓ (ofReal y : C X) (gen r₂ t₂) = ⊤ := by
        rw [ofReal_gen_of_mem x r₁ t₁ ⟨hr₁x, hxt₁⟩,
            ofReal_gen_of_mem y r₂ t₂ ⟨hr₂y, hyt₂⟩, inf_top_eq]
      refine le_antisymm le_top ?_
      calc (⊤ : X)
          = (ofReal x : C X) (gen r₁ t₁) ⊓ (ofReal y) (gen r₂ t₂) := hterm.symm
        _ ≤ _ := SigmaCompleteLattice.le_σiSup_of_cond
            (fun rs : RealGen × RealGen =>
              (ofReal x : C X) (gen rs.1.1 rs.1.2) ⊓ (ofReal y) (gen rs.2.1 rs.2.2))
            ((r₁, t₁), (r₂, t₂)) hcond
    · have hyq : y < (q : ℝ) := by
        rw [min_eq_right hyx] at hminq; exact hminq
      obtain ⟨r₁, hpr₁, hr₁x⟩ := exists_rat_btwn hpx
      obtain ⟨t₁, hxt₁⟩ := exists_rat_gt x
      obtain ⟨r₂, hpr₂, hr₂y⟩ := exists_rat_btwn hpy
      obtain ⟨t₂, hyt₂, ht₂q⟩ := exists_rat_btwn hyq
      have hcond : MinCond (p, q) ((r₁, t₁), (r₂, t₂)) := by
        refine ⟨?_, ?_, Or.inr ?_⟩
        · exact_mod_cast hpr₁
        · exact_mod_cast hpr₂
        · exact_mod_cast ht₂q
      have hterm : (ofReal x : C X) (gen r₁ t₁) ⊓ (ofReal y : C X) (gen r₂ t₂) = ⊤ := by
        rw [ofReal_gen_of_mem x r₁ t₁ ⟨hr₁x, hxt₁⟩,
            ofReal_gen_of_mem y r₂ t₂ ⟨hr₂y, hyt₂⟩, inf_top_eq]
      refine le_antisymm le_top ?_
      calc (⊤ : X)
          = (ofReal x : C X) (gen r₁ t₁) ⊓ (ofReal y) (gen r₂ t₂) := hterm.symm
        _ ≤ _ := SigmaCompleteLattice.le_σiSup_of_cond
            (fun rs : RealGen × RealGen =>
              (ofReal x : C X) (gen rs.1.1 rs.1.2) ⊓ (ofReal y) (gen rs.2.1 rs.2.2))
            ((r₁, t₁), (r₂, t₂)) hcond
  · -- Negative: every MinCond-rectangle containing (x, y) contradicts ¬(p < min x y < q).
    rw [ofReal_gen_of_not_mem _ _ _ hpq]
    refine le_antisymm ?_ bot_le
    apply SigmaCompleteLattice.σiSup_cond_le
    intro rs hcond
    by_cases h1 : ((rs.1.1 : ℚ) : ℝ) < x ∧ x < ((rs.1.2 : ℚ) : ℝ)
    · by_cases h2 : ((rs.2.1 : ℚ) : ℝ) < y ∧ y < ((rs.2.2 : ℚ) : ℝ)
      · exfalso; apply hpq
        have hp_r1 : ((p : ℚ) : ℝ) < ((rs.1.1 : ℚ) : ℝ) := by exact_mod_cast hcond.1
        have hp_r2 : ((p : ℚ) : ℝ) < ((rs.2.1 : ℚ) : ℝ) := by exact_mod_cast hcond.2.1
        have hpx : (p : ℝ) < x := lt_trans hp_r1 h1.1
        have hpy : (p : ℝ) < y := lt_trans hp_r2 h2.1
        refine ⟨lt_min hpx hpy, ?_⟩
        rcases hcond.2.2 with ht | hu
        · have ht' : ((rs.1.2 : ℚ) : ℝ) < ((q : ℚ) : ℝ) := by exact_mod_cast ht
          have hxq : x < (q : ℝ) := lt_trans h1.2 ht'
          exact lt_of_le_of_lt (min_le_left _ _) hxq
        · have hu' : ((rs.2.2 : ℚ) : ℝ) < ((q : ℚ) : ℝ) := by exact_mod_cast hu
          have hyq : y < (q : ℝ) := lt_trans h2.2 hu'
          exact lt_of_le_of_lt (min_le_right _ _) hyq
      · rw [ofReal_gen_of_not_mem y rs.2.1 rs.2.2 h2, inf_bot_eq]
    · rw [ofReal_gen_of_not_mem x rs.1.1 rs.1.2 h1, bot_inf_eq]

/-- **Constants max**: `C.max (ofReal x) (ofReal y) = ofReal (max x y)`,
derived via negation duality `max(x, y) = -min(-x, -y)`. -/
theorem max_ofReal_ofReal (x y : ℝ) :
    C.max (ofReal x : C X) (ofReal y) = (ofReal (Max.max x y) : C X) := by
  -- C.max f g = (lift f g).comp maxHom = (lift f g).comp (negPair ∘ minHom ∘ neg).
  -- Push negPair into lift via lift_comp_negPair, leaving
  --   (lift (f.comp neg) (g.comp neg)) ∘ minHom ∘ neg.
  -- For f = ofReal x, g = ofReal y: f.comp neg = ofReal (-x) (by C.neg_ofReal, unfolded).
  change ((SigmaFrame.Tensor.lift (ofReal x : C X) (ofReal y)).comp Reals.maxHom) =
    (ofReal (Max.max x y) : C X)
  unfold maxHom
  rw [← SigmaFrameHom.comp_assoc, lift_comp_negPair]
  -- Goal: ((lift (ofReal x .comp neg) (ofReal y .comp neg)).comp minHom).comp neg
  --        = ofReal (max x y)
  have h1 : (ofReal x : C X).comp Reals.neg = ofReal (-x) := C.neg_ofReal x
  have h2 : (ofReal y : C X).comp Reals.neg = ofReal (-y) := C.neg_ofReal y
  rw [h1, h2]
  -- Now: ((lift (ofReal (-x)) (ofReal (-y))).comp minHom).comp neg = ofReal (max x y)
  -- The first two compose to C.min (ofReal (-x)) (ofReal (-y)) = ofReal (min (-x) (-y)).
  change (C.min (ofReal (-x) : C X) (ofReal (-y))).comp Reals.neg =
    ofReal (Max.max x y)
  rw [min_ofReal_ofReal]
  -- Now: (ofReal (min (-x) (-y))).comp neg = ofReal (max x y)
  rw [show Min.min (-x) (-y) = -(Max.max x y) from min_neg_neg x y]
  -- Goal (definitionally): (ofReal (-(max x y))).comp Reals.neg = ofReal (max x y).
  -- That is C.neg (ofReal (-(max x y))) = ofReal (-(-(max x y))) = ofReal (max x y).
  show C.neg (ofReal (-(Max.max x y)) : C X) = ofReal (Max.max x y)
  rw [C.neg_ofReal (-(Max.max x y))]
  congr 1
  ring

/-! ### Bi-directional analytic order and meet/join universal properties

The "right" partial order making `C.min`/`C.max` meet/join is the bi-directional
analytic order: comparison on upper rays in one direction, and on lower rays in
the other. This combines into a partial order via `hom_ext_of_agree_on_rays`. -/

/-- The bi-directional analytic order on `C X`: `f ≤_an g` iff `f ≤AnLE g`
(comparison on upper rays) AND `g(lowerRay q) ≤ f(lowerRay q)` for all `q`
(reverse comparison on lower rays). Classically equivalent to the pointwise
order on continuous functions; pointfreely it's strictly weaker than the
σ-frame hom pointwise order on `C X`. -/
def AnLE' (f g : C X) : Prop :=
  AnLE f g ∧ ∀ q : ℚ, g (lowerRay q) ≤ f (lowerRay q)

/-- `AnLE'` is reflexive. -/
@[refl] theorem AnLE'.rfl (f : C X) : AnLE' f f :=
  ⟨AnLE.rfl f, fun _ => le_refl _⟩

/-- `AnLE'` is transitive. -/
theorem AnLE'.trans {f g h : C X} (hfg : AnLE' f g) (hgh : AnLE' g h) :
    AnLE' f h :=
  ⟨hfg.1.trans hgh.1, fun q => (hgh.2 q).trans (hfg.2 q)⟩

/-- **Antisymmetry of `AnLE'`**: `AnLE'` is genuinely a partial order. Two homs
agreeing on all upper rays AND all lower rays (in opposite directions) are
equal — by `hom_ext_of_agree_on_rays`. -/
theorem AnLE'.antisymm {f g : C X} (hfg : AnLE' f g) (hgf : AnLE' g f) : f = g := by
  apply hom_ext_of_agree_on_rays
  · intro p; exact le_antisymm (hfg.1 p) (hgf.1 p)
  · intro q; exact le_antisymm (hgf.2 q) (hfg.2 q)

/-- **Meet — left**: `C.min f g ≤_an f`. -/
theorem min_AnLE'_left (f g : C X) : AnLE' (C.min f g) f :=
  ⟨min_AnLE_left f g, fun q => min_lowerRay_left f g q⟩

/-- **Meet — right**: `C.min f g ≤_an g`. -/
theorem min_AnLE'_right (f g : C X) : AnLE' (C.min f g) g :=
  ⟨min_AnLE_right f g, fun q => min_lowerRay_right f g q⟩

/-- **Meet — universal**: `h ≤_an f ∧ h ≤_an g ⟹ h ≤_an C.min f g`. The pointfree
universal property of `C.min`, established via `min_upperRay` (meet on upper
rays) and `min_lowerRay` (join on lower rays). -/
theorem AnLE'.le_min {f g h : C X} (hfh : AnLE' h f) (hgh : AnLE' h g) :
    AnLE' h (C.min f g) := by
  refine ⟨?_, ?_⟩
  · intro p
    rw [min_upperRay]
    exact le_inf (hfh.1 p) (hgh.1 p)
  · intro q
    rw [min_lowerRay]
    exact sup_le (hfh.2 q) (hgh.2 q)

/-- **Join — left**: `f ≤_an C.max f g`. -/
theorem max_AnLE'_left (f g : C X) : AnLE' f (C.max f g) := by
  refine ⟨max_AnLE_left f g, ?_⟩
  intro q
  rw [max_lowerRay]
  exact inf_le_left

/-- **Join — right**: `g ≤_an C.max f g`. -/
theorem max_AnLE'_right (f g : C X) : AnLE' g (C.max f g) := by
  refine ⟨max_AnLE_right f g, ?_⟩
  intro q
  rw [max_lowerRay]
  exact inf_le_right

/-- **Join — universal**: `f ≤_an h ∧ g ≤_an h ⟹ C.max f g ≤_an h`. -/
theorem AnLE'.max_le {f g h : C X} (hfh : AnLE' f h) (hgh : AnLE' g h) :
    AnLE' (C.max f g) h := by
  refine ⟨?_, ?_⟩
  · intro p
    rw [max_upperRay]
    exact sup_le (hfh.1 p) (hgh.1 p)
  · intro q
    rw [max_lowerRay]
    exact le_inf (hfh.2 q) (hgh.2 q)

/-! With `AnLE'` antisymmetric and the meet/join universals proved, `(C X,
AnLE', C.min, C.max)` forms a lattice in the categorical sense. Registering
a Lean `Lattice (C X)` typeclass instance would conflict with the existing
σ-frame-hom `LE (C X)` (which is the wrong order — see header). The standard
fix is a wrapper type `AnC X := C X` with the new `LE` and `inf`/`sup`
provided by `C.min`/`C.max`. Deferred to a follow-up — this session
establishes all the structural lemmas the wrapper instance needs. -/

/-! ### TODOs — blueprinted

**`min_ofReal_ofReal : C.min (ofReal x) (ofReal y) = ofReal (min x y)`**.
Template: `add_ofReal_ofReal` (see `AddOps.lean:330`). Proof sketch: by
`Reals.hom_ext` on `gen p q`.
* Positive case `p < min x y < q`: `min x y > p ⟺ x > p ∧ y > p`;
  `min x y < q ⟺ x < q ∨ y < q`. Find rectangle `((r₁, t₁), (r₂, t₂))`
  with `p < r₁ < x < t₁`, `p < r₂ < y < t₂`, and (WLOG `x ≤ y`) `t₁ < q`.
  Then MinCond holds and `ofReal x(gen r₁ t₁) = ofReal y(gen r₂ t₂) = ⊤`,
  so the LHS σiSup attains `⊤`.
* Negative case: show every `MinCond (p, q)`-rectangle with `x ∈ (r₁, t₁)`
  and `y ∈ (r₂, t₂)` contradicts `¬(p < min x y < q)`.

**`max_ofReal_ofReal`**: derive via neg-duality once `ofReal_comp_neg` is in
place: `(ofReal z : C X).comp Reals.neg = ofReal (-z)`.

**`max_AnLE_left` / `max_AnLE_right`**: blocked on the lower-ray dual
`g(lowerRay q) ≤ (C.min f g)(lowerRay q)`. Route:
1. Prove `inr (lowerRay q) ≤ minHom (lowerRay q)` in `Reals ⊗σ Reals` —
   expand `lowerRay` as `σSup_n gen (q-n) q`, then `inr` as `tmul ⊤ (·)`;
   for each resulting `tmul (gen c d) (gen a' b')` (with interpolated
   `(a', b') ⊆ (q-n, q)`), pick `m : ℕ` with `m > q - min(c, a')` so that
   `MinCond (q-m, q) ((c, d), (a', b'))` holds (via `b' < q` from the
   interpolant + chosen `m`).
2. Apply `Tensor.lift f g` to get `g(lowerRay q) ≤ (C.min f g)(lowerRay q)`.
3. For `max_AnLE_left`: use `maxHom = negPair ∘ minHom ∘ neg` + `neg_upperRay
   : neg (upperRay p) = lowerRay (-p)` + `lift_comp_negPair`.

**`Lattice (C X)` — route (A) — landed structurally**: `AnLE'` (the
bi-directional analytic order) is defined above with reflexivity, transitivity,
antisymmetry, and the meet/join universal properties (`min_AnLE'_left/right`,
`AnLE'.le_min`, `max_AnLE'_left/right`, `AnLE'.max_le`). Together these
witness `(C X, AnLE', C.min, C.max)` as a lattice in the categorical sense.

The remaining step is to register a Lean `Lattice` typeclass instance. The
σ-frame-hom `LE (C X)` is incompatible (different order — see header), so the
standard fix is a wrapper:
* `def AnC (X : Type u) [SigmaFrame X] : Type u := C X`
* coercions `AnC.toC : AnC X → C X` and back (definitional)
* `instance : LE (AnC X) := ⟨fun f g => AnLE' f.toC g.toC⟩`
* `instance : PartialOrder (AnC X)` from `AnLE'.rfl/trans/antisymm`
* `instance : Lattice (AnC X)` using `C.min`/`C.max` lifted to `AnC X` and
  the universal-property lemmas.
Deferred to a follow-up session. -/

/-! ### Absolute value

Pointfree absolute value `C.abs f := C.max f (C.neg f)`. Classically
`(C.abs f)(t) = |f(t)| = max(f(t), -f(t))`. All structural lemmas follow
mechanically from `C.max` and `C.neg`. -/

/-- Pointfree absolute value on `C X`. Classically `t ↦ |f(t)|`. -/
noncomputable def abs (f : C X) : C X := C.max f (C.neg f)

@[simp] theorem abs_apply (f : C X) (a : Reals) :
    C.abs f a = C.max f (C.neg f) a := rfl

/-- On constants: `C.abs (ofReal x) = ofReal |x|`. -/
theorem abs_ofReal (x : ℝ) : C.abs (ofReal x : C X) = (ofReal |x| : C X) := by
  change C.max (ofReal x) (C.neg (ofReal x)) = _
  rw [C.neg_ofReal, max_ofReal_ofReal, ← abs_eq_max_neg]

/-- Naturality of `C.abs` under post-composition. -/
theorem comp_abs {Y : Type v} [SigmaFrame Y] (h : X →σ Y) (f : C X) :
    h.comp (C.abs f) = C.abs (h.comp f) := by
  change h.comp (C.max f (C.neg f)) = C.max (h.comp f) (C.neg (h.comp f))
  rw [C.comp_max, C.comp_neg]

/-- Pullback distributes over `C.abs`. -/
theorem abs_pullback {Y : Type u} [SigmaFrame Y] (g : X →σ Y) (f : C X) :
    pullback g (C.abs f) = C.abs (pullback g f) :=
  comp_abs g f

/-- `C.abs` is invariant under negation: `C.abs (C.neg f) = C.abs f`. Pointfree
analog of `|-x| = |x|`. -/
@[simp] theorem abs_neg (f : C X) : C.abs (C.neg f) = C.abs f := by
  change C.max (C.neg f) (C.neg (C.neg f)) = C.max f (C.neg f)
  rw [C.neg_neg, max_comm]

/-- **Analytic-order lower bound by `f`**: `f ≤_an C.abs f`. By `max_AnLE'_left`. -/
theorem AnLE'_self_abs (f : C X) : C.AnLE' f (C.abs f) := max_AnLE'_left f (C.neg f)

/-- **Analytic-order lower bound by `-f`**: `C.neg f ≤_an C.abs f`. -/
theorem AnLE'_neg_abs (f : C X) : C.AnLE' (C.neg f) (C.abs f) :=
  max_AnLE'_right f (C.neg f)

/-- **Pointfree positivity of `C.abs`**: `ofReal 0 ≤_an C.abs f`. The pointfree
analog of `0 ≤ |f(t)|`. On upper rays, when the threshold `p < 0` we have
`(C.abs f)(upperRay p) = f(upperRay p) ⊔ f(lowerRay (-p)) = f(⊤) = ⊤` by the
covering identity `upperRay p ⊔ lowerRay (-p) = ⊤`. On lower rays, when the
threshold `q ≤ 0` we have `(C.abs f)(lowerRay q) = f(lowerRay q) ⊓ f(upperRay
(-q)) = f(⊥) = ⊥` by the disjointness identity `lowerRay q ⊓ upperRay (-q)
= ⊥`. -/
theorem ofReal_zero_AnLE'_abs (f : C X) : C.AnLE' (ofReal 0 : C X) (C.abs f) := by
  refine ⟨?_, ?_⟩
  · -- Upper-ray side: ofReal 0 (upperRay p) ≤ C.abs f (upperRay p).
    intro p
    rw [ofReal_upperRay]
    by_cases hp : (p : ℝ) < 0
    · -- p < 0: (C.abs f)(upperRay p) = ⊤.
      have hp' : p < -p := by exact_mod_cast (by linarith : (p : ℝ) < -p)
      change (propEmbed X) ((p : ℝ) < (0 : ℝ)) ≤
        (C.max f (C.neg f)) (upperRay p)
      rw [max_upperRay]
      change _ ≤ f (upperRay p) ⊔ (f.comp Reals.neg) (upperRay p)
      rw [SigmaFrameHom.comp_apply, Reals.neg_upperRay,
          ← SigmaFrameHom.map_sup, Reals.upperRay_sup_lowerRay_of_lt hp',
          map_top]
      exact le_top
    · -- p ≥ 0: (ofReal 0)(upperRay p) = ⊥, trivial.
      push_neg at hp
      have : ¬ ((p : ℝ) < (0 : ℝ)) := not_lt_of_ge hp
      simp [propEmbed_apply, this]
  · -- Lower-ray side: C.abs f (lowerRay q) ≤ ofReal 0 (lowerRay q).
    intro q
    rw [ofReal_lowerRay]
    by_cases hq : (0 : ℝ) < (q : ℝ)
    · -- 0 < q: (ofReal 0)(lowerRay q) = ⊤, trivial.
      have : (0 : ℝ) < (q : ℝ) := hq
      simp [propEmbed_apply, this]
    · -- q ≤ 0: (C.abs f)(lowerRay q) = ⊥.
      push_neg at hq
      have hq' : q ≤ -q := by exact_mod_cast (by linarith : (q : ℝ) ≤ -q)
      change (C.max f (C.neg f)) (lowerRay q) ≤ _
      rw [max_lowerRay]
      change f (lowerRay q) ⊓ (f.comp Reals.neg) (lowerRay q) ≤ _
      rw [SigmaFrameHom.comp_apply, Reals.neg_lowerRay,
          ← SigmaFrameHom.map_inf, inf_comm,
          Reals.upperRay_inf_lowerRay_of_le hq', SigmaFrameHom.map_bot]
      exact bot_le

/-! ### Positive and negative parts

Riesz-style decomposition: `C.posPart f := C.max f (ofReal 0)` and
`C.negPart f := C.max (C.neg f) (ofReal 0)`. Classically `posPart f = max(f, 0)`
captures the positive part of `f`, and `negPart f = max(-f, 0)` captures the
negation of its negative part (so both parts are nonnegative).

The headline Riesz decomposition identities `f = C.sub (posPart f) (negPart f)`
and `C.abs f = C.add (posPart f) (negPart f)` are *no-ghost*-style claims that
both reduce to the pointfree identity `C.add (C.max f g) (C.min f g) = C.add f g`
(specialised to `g = ofReal 0`). Proving that requires new tensor-level work
analogous to `C.add_neg_eq_ofReal_zero`; deferred to a follow-up. -/

/-- Pointfree positive part: `C.posPart f = max(f, 0)`. -/
noncomputable def posPart (f : C X) : C X := C.max f (ofReal 0)

/-- Pointfree negative part: `C.negPart f = max(-f, 0)`. Returned as a
nonnegative function (the negation of the classical "negative part of `f`"). -/
noncomputable def negPart (f : C X) : C X := C.max (C.neg f) (ofReal 0)

@[simp] theorem posPart_apply (f : C X) (a : Reals) :
    C.posPart f a = C.max f (ofReal 0) a := rfl

@[simp] theorem negPart_apply (f : C X) (a : Reals) :
    C.negPart f a = C.max (C.neg f) (ofReal 0) a := rfl

/-- On constants: `C.posPart (ofReal x) = ofReal (max x 0)`. -/
theorem posPart_ofReal (x : ℝ) :
    C.posPart (ofReal x : C X) = (ofReal (Max.max x 0) : C X) := by
  change C.max (ofReal x) (ofReal 0) = _
  rw [max_ofReal_ofReal]

/-- On constants: `C.negPart (ofReal x) = ofReal (max (-x) 0)`. -/
theorem negPart_ofReal (x : ℝ) :
    C.negPart (ofReal x : C X) = (ofReal (Max.max (-x) 0) : C X) := by
  change C.max (C.neg (ofReal x)) (ofReal 0) = _
  rw [C.neg_ofReal, max_ofReal_ofReal]

/-- `h.comp (ofReal x) = ofReal x` for any post-composition `h : X →σ Y`. The
universe-polymorphic version of `pullback_ofReal`. -/
private theorem comp_ofReal' {Y : Type v} [SigmaFrame Y] (h : X →σ Y) (x : ℝ) :
    h.comp (ofReal x : C X) = (ofReal x : C Y) := by
  apply DFunLike.ext
  intro a
  classical
  rw [SigmaFrameHom.comp_apply, ofReal_apply, ofReal_apply]
  by_cases hpx : pointOfReal x a
  · rw [if_pos hpx, if_pos hpx, map_top]
  · rw [if_neg hpx, if_neg hpx, SigmaFrameHom.map_bot]

/-- Naturality of `C.posPart` under post-composition. -/
theorem comp_posPart {Y : Type v} [SigmaFrame Y] (h : X →σ Y) (f : C X) :
    h.comp (C.posPart f) = C.posPart (h.comp f) := by
  change h.comp (C.max f (ofReal 0)) = C.max (h.comp f) (ofReal 0)
  rw [C.comp_max, comp_ofReal']

/-- Naturality of `C.negPart` under post-composition. -/
theorem comp_negPart {Y : Type v} [SigmaFrame Y] (h : X →σ Y) (f : C X) :
    h.comp (C.negPart f) = C.negPart (h.comp f) := by
  change h.comp (C.max (C.neg f) (ofReal 0)) = C.max (C.neg (h.comp f)) (ofReal 0)
  rw [C.comp_max, C.comp_neg, comp_ofReal']

/-- Pullback distributes over `C.posPart`. -/
theorem posPart_pullback {Y : Type u} [SigmaFrame Y] (g : X →σ Y) (f : C X) :
    pullback g (C.posPart f) = C.posPart (pullback g f) :=
  comp_posPart g f

/-- Pullback distributes over `C.negPart`. -/
theorem negPart_pullback {Y : Type u} [SigmaFrame Y] (g : X →σ Y) (f : C X) :
    pullback g (C.negPart f) = C.negPart (pullback g f) :=
  comp_negPart g f

/-- **Symmetry**: `C.negPart f = C.posPart (C.neg f)`. By unfolding both sides. -/
theorem negPart_eq_posPart_neg (f : C X) :
    C.negPart f = C.posPart (C.neg f) := rfl

/-- **Symmetry**: `C.posPart f = C.negPart (C.neg f)`. Uses `C.neg_neg`. -/
theorem posPart_eq_negPart_neg (f : C X) :
    C.posPart f = C.negPart (C.neg f) := by
  change C.max f (ofReal 0) = C.max (C.neg (C.neg f)) (ofReal 0)
  rw [C.neg_neg]

/-! ### Analytic-order bounds for `posPart` / `negPart` -/

/-- **`f ≤_an C.posPart f`**. By `max_AnLE'_left`. -/
theorem AnLE'_self_posPart (f : C X) : C.AnLE' f (C.posPart f) :=
  max_AnLE'_left f (ofReal 0)

/-- **`ofReal 0 ≤_an C.posPart f`**. By `max_AnLE'_right`. -/
theorem AnLE'_zero_posPart (f : C X) : C.AnLE' (ofReal 0) (C.posPart f) :=
  max_AnLE'_right f (ofReal 0)

/-- **`C.neg f ≤_an C.negPart f`**. By `max_AnLE'_left`. -/
theorem AnLE'_neg_negPart (f : C X) : C.AnLE' (C.neg f) (C.negPart f) :=
  max_AnLE'_left (C.neg f) (ofReal 0)

/-- **`ofReal 0 ≤_an C.negPart f`**. By `max_AnLE'_right`. -/
theorem AnLE'_zero_negPart (f : C X) : C.AnLE' (ofReal 0) (C.negPart f) :=
  max_AnLE'_right (C.neg f) (ofReal 0)

/-- **`C.posPart f ≤_an C.abs f`**. Both `f ≤_an C.abs f` and `0 ≤_an C.abs f`,
so the analytic-meet universal property gives `posPart f = max f 0 ≤_an abs f`. -/
theorem AnLE'_posPart_abs (f : C X) : C.AnLE' (C.posPart f) (C.abs f) :=
  AnLE'.max_le (AnLE'_self_abs f) (ofReal_zero_AnLE'_abs f)

/-- **`C.negPart f ≤_an C.abs f`**. Symmetric to `AnLE'_posPart_abs` via
`AnLE'_neg_abs` and `ofReal_zero_AnLE'_abs`. -/
theorem AnLE'_negPart_abs (f : C X) : C.AnLE' (C.negPart f) (C.abs f) :=
  AnLE'.max_le (AnLE'_neg_abs f) (ofReal_zero_AnLE'_abs f)

end C

end Reals
