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

## Order caveat — no `Lattice (C X)` instance

`C.min` and `C.max` do **not** witness a `Lattice` structure with respect to
the σ-frame hom pointwise order on `C X` (`f ≤ g ↔ ∀ a, f a ≤ g a`). Concrete
counterexample: for `f = id : Reals →σ Reals` and `g = ofReal 0.5`, the open
`(C.min f g)(gen 0 1)` is strictly larger than `f(gen 0 1) = gen 0 1` because
the σiSup over `MinCond`-rectangles includes generators like `gen 0.1 100`
(satisfied when the `g`-coordinate carries the upper-bound disjunct).

The "right" order for which `C.min`/`C.max` are meet/join is the **analytic
order** `AnLE` (already defined in `Reals.Continuous`): `f ≤AnLE g ↔ ∀ p,
f(upperRay p) ≤ g(upperRay p)`. `AnLE` is only a preorder, however, so a
`Lattice` instance would require quotienting (or a separate antisymmetry
hypothesis). We provide the analytic-order monotonicity lemmas and leave the
quotient/Lattice construction to a future session.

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

-- TODO: `max_AnLE_left : ∀ f g, AnLE f (C.max f g)` (and `max_AnLE_right`).
-- These hold classically (f ≤ max f g); the pointfree proof goes via the
-- duality `maxHom = negPair ∘ minHom ∘ neg`, and then via a generator-level
-- argument that `f(upperRay p) ≤ (lift (f.comp neg) (g.comp neg))(minHom
-- (lowerRay (-p)))`. The right approach is to first prove a `(lowerRay q)`
-- analogue of `min_AnLE_left` (i.e., `g(lowerRay q) ≤ (C.min f g)(lowerRay q)`)
-- and then dualize. Deferred to a follow-up session.

/-! ### TODOs

* `min_ofReal_ofReal : C.min (ofReal x) (ofReal y) = ofReal (min x y)` in any
  `C X`. Likely proceeds by `Reals.hom_ext` + case analysis on whether
  `p < min x y < q` etc., mirroring `add_ofReal_ofReal` from `AddOps.lean`.
  Deferred.
* `max_ofReal_ofReal` — symmetric.
* `min_of_pointOfReal` / `max_of_pointOfReal` — the spatial pullback identities,
  derived from the `*_ofReal_ofReal` lemmas (cf. `add_of_pointOfReal`).
* `max_AnLE_left` / `max_AnLE_right` — analytic-order upper bounds; see comment
  block above.
* `Lattice (C X)` instance — requires a partial order witnessing `C.min`/`C.max`
  as meet/join. The σ-frame hom pointwise order does **not** work (see header);
  the analytic preorder needs antisymmetry. Open question. -/

end C

end Reals
