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

**`Lattice (C X)` — route (A)**: define `AnLE' f g := AnLE f g ∧ AnLE g.op f.op`
where the `.op` side uses lower rays; equivalently a pair of preimage
inclusions. Antisymmetry: `f ≤' g ∧ g ≤' f` gives agreement on all upper and
lower rays, hence on all generators via `gen_eq_upperRay_inf_lowerRay`, hence
`f = g` via `hom_ext`. Then `C.min`/`C.max` are meet/join via the AnLE lemmas
plus duals. -/

end C

end Reals
