/-
Copyright (c) 2026 LocaleLean contributors. All rights reserved.
Released under Apache 2.0 license.
-/
import LocaleLean.Reals.Spatiality
import LocaleLean.SigmaFrame.Tensor

/-!
# Classical spatialization of `Reals ⊗σ Reals`

The σ-frame tensor product `Reals ⊗σ Reals` has a canonical σ-frame hom into
the classical topology of `ℝ × ℝ`: the two injections correspond to preimages
along the product projections, and the tensor universal property packages them
into a single map
`toOpensProd : Reals ⊗σ Reals →σ Opens (ℝ × ℝ)`.

Classically this map is an isomorphism (the product-topology = coproduct-of-
frames correspondence, for spatial frames). That's a substantial standalone
result and is deferred to a later session; here we construct the map and
establish its action on the bilinear generators.

Together with `toOpens : Reals →σ Opens ℝ` (classical spatiality of 𝔏(ℝ)),
this is the machinery that will let us define `add : Reals →σ Reals ⊗σ Reals`
by transporting the classical addition preimage `ℝ × ℝ → ℝ`.

## Main definitions

* `Reals.pullbackFst` / `pullbackSnd` — the two σ-frame homs
  `Reals →σ Opens (ℝ × ℝ)` coming from pre-composing `toOpens` with
  `Opens.comap Prod.fst` / `Prod.snd`.
* `Reals.toOpensProd : Reals ⊗σ Reals →σ Opens (ℝ × ℝ)` — the universal map.

## Main results

* `Reals.toOpensProd_inl` / `toOpensProd_inr` — projection computations.
* `Reals.toOpensProd_tmul` — the bilinear generator maps to the set-theoretic
  rectangle `Set.Ioo p q ×ˢ Set.Ioo r s`.
-/

universe u

open TopologicalSpace
open scoped SigmaFrame

namespace Reals

/-! ### Classical `DecidableEq` on `Reals`

`Reals` is a set-theoretic quotient whose equality isn't constructively
decidable, but `PresentedRel` (the tensor-product construction) requires
`DecidableEq` on its generator type. We register classical decidability as
a `noncomputable instance`, matching the pattern Mathlib uses for similar
quotient-like types (e.g. `AddChar`, `ℂ`, `BasicConstructibleSetData`).

Alternatives considered and rejected:
* `open scoped Classical` — triggers the `linter.style.openClassical`
  warning (hides theorem statements that should carry explicit decidability).
* `open Classical in` on every affected definition — works but verbose, and
  would need to be repeated at every downstream use site of `Reals ⊗σ Reals`. -/

noncomputable instance : DecidableEq Reals := Classical.decEq _

/-! ### Projection pullbacks into `Opens (ℝ × ℝ)` -/

/-- Preimage hom along `Prod.fst : ℝ × ℝ → ℝ` as a σ-frame hom on opens. -/
noncomputable def fstOpens : Opens ℝ →σ Opens (ℝ × ℝ) :=
  SigmaFrameHom.ofFrameHom (Opens.comap (ContinuousMap.fst : C(ℝ × ℝ, ℝ)))

/-- Preimage hom along `Prod.snd : ℝ × ℝ → ℝ` as a σ-frame hom on opens. -/
noncomputable def sndOpens : Opens ℝ →σ Opens (ℝ × ℝ) :=
  SigmaFrameHom.ofFrameHom (Opens.comap (ContinuousMap.snd : C(ℝ × ℝ, ℝ)))

@[simp] theorem fstOpens_coe (U : Opens ℝ) :
    (fstOpens U : Set (ℝ × ℝ)) = Prod.fst ⁻¹' (U : Set ℝ) := rfl

@[simp] theorem sndOpens_coe (U : Opens ℝ) :
    (sndOpens U : Set (ℝ × ℝ)) = Prod.snd ⁻¹' (U : Set ℝ) := rfl

/-- Preimage in `Reals` under the first projection: composes `toOpens` with
`fstOpens` to give a σ-frame hom `Reals →σ Opens (ℝ × ℝ)`. -/
noncomputable def pullbackFst : Reals →σ Opens (ℝ × ℝ) :=
  fstOpens.comp toOpens

/-- Preimage in `Reals` under the second projection. -/
noncomputable def pullbackSnd : Reals →σ Opens (ℝ × ℝ) :=
  sndOpens.comp toOpens

@[simp] theorem pullbackFst_gen (p q : ℚ) :
    (pullbackFst (gen p q) : Opens (ℝ × ℝ)) = fstOpens (intervalOpens p q) := by
  change fstOpens (toOpens (gen p q)) = _
  rw [toOpens_gen]

@[simp] theorem pullbackSnd_gen (p q : ℚ) :
    (pullbackSnd (gen p q) : Opens (ℝ × ℝ)) = sndOpens (intervalOpens p q) := by
  change sndOpens (toOpens (gen p q)) = _
  rw [toOpens_gen]

theorem pullbackFst_gen_coe (p q : ℚ) :
    (pullbackFst (gen p q) : Set (ℝ × ℝ)) =
      Prod.fst ⁻¹' (Set.Ioo (p : ℝ) (q : ℝ)) := by
  rw [pullbackFst_gen, fstOpens_coe]; rfl

theorem pullbackSnd_gen_coe (p q : ℚ) :
    (pullbackSnd (gen p q) : Set (ℝ × ℝ)) =
      Prod.snd ⁻¹' (Set.Ioo (p : ℝ) (q : ℝ)) := by
  rw [pullbackSnd_gen, sndOpens_coe]; rfl

/-! ### Classical spatialization of `Reals ⊗σ Reals` -/

/-- The σ-frame hom `Reals ⊗σ Reals →σ Opens (ℝ × ℝ)` obtained by applying the
tensor universal property to the two projection-pullback homs. This sends
`inl a ↦ Prod.fst⁻¹(toOpens a)` and `inr b ↦ Prod.snd⁻¹(toOpens b)`. -/
noncomputable def toOpensProd : Reals ⊗σ Reals →σ Opens (ℝ × ℝ) :=
  SigmaFrame.Tensor.lift pullbackFst pullbackSnd

@[simp] theorem toOpensProd_inl (a : Reals) :
    toOpensProd (SigmaFrame.Tensor.inl a) = pullbackFst a :=
  SigmaFrame.Tensor.lift_inl _ _ a

@[simp] theorem toOpensProd_inr (b : Reals) :
    toOpensProd (SigmaFrame.Tensor.inr b) = pullbackSnd b :=
  SigmaFrame.Tensor.lift_inr _ _ b

@[simp] theorem toOpensProd_tmul (a b : Reals) :
    toOpensProd (SigmaFrame.Tensor.tmul a b) = pullbackFst a ⊓ pullbackSnd b :=
  SigmaFrame.Tensor.lift_tmul _ _ a b

/-- **Headline computation**: the bilinear generator `gen p q ⊗' gen r s`
spatializes to the rectangle `Ioo p q × Ioo r s` in `ℝ × ℝ`. -/
theorem toOpensProd_tmul_gen_coe (p q r s : ℚ) :
    (toOpensProd (SigmaFrame.Tensor.tmul (gen p q) (gen r s)) : Set (ℝ × ℝ)) =
      (Set.Ioo (p : ℝ) (q : ℝ)) ×ˢ (Set.Ioo (r : ℝ) (s : ℝ)) := by
  rw [toOpensProd_tmul, Opens.coe_inf, pullbackFst_gen_coe, pullbackSnd_gen_coe]
  ext ⟨x, y⟩
  simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_Ioo, Set.mem_prod]

/-! ### Corollary: `toOpensProd` is determined by `tmul` action -/

/-- `toOpensProd` is uniquely determined by its action on the bilinear
generators — a special case of tensor extensionality. -/
theorem toOpensProd_unique (φ : (Reals ⊗σ Reals) →σ Opens (ℝ × ℝ))
    (hl : ∀ a, φ (SigmaFrame.Tensor.inl a) = pullbackFst a)
    (hr : ∀ b, φ (SigmaFrame.Tensor.inr b) = pullbackSnd b) :
    φ = toOpensProd :=
  SigmaFrame.Tensor.lift_unique _ _ φ hl hr

end Reals
