/-
Copyright (c) 2026 LocaleLean contributors. All rights reserved.
Released under Apache 2.0 license.
-/
import LocaleLean.Reals.Point

/-!
# Pointfree continuous real-valued functions `C(X) := Reals →σ X`

For a σ-locale presented by σ-frame `X` (its frame of opens), the **pointfree
continuous real-valued functions** on `X` are σ-frame homs `Reals →σ X`. The
contravariance is the usual locale convention: a continuous map `X → ℝ`
classically corresponds to its preimage map on opens `Opens ℝ → Opens X`,
which we present pointfreely as `Reals →σ X`.

For a topological space with `X = Opens X_top`, a classical continuous
function `f : X_top → ℝ` produces the σ-frame hom `a ↦ f⁻¹(toOpens a)`.

## Main definitions

* `Reals.propEmbed X` — the canonical σ-frame hom `Prop →σ X` sending `True`
  to `⊤` and `False` to `⊥`. Uses classical logic.
* `Reals.C X` — the type `Reals →σ X` of pointfree continuous functions.
* `Reals.C.ofReal x` — the constant function `x : ℝ`, defined as the
  composition of the spatial point `pointOfReal x : Point Reals` with
  `propEmbed X`.

## References

* Banaschewski–Mulvey, *The frame of reals*.
* Picado–Pultr, *Frames and Locales* §XIV.5.
-/

universe u

namespace Reals

open SigmaCompleteLattice

/-! ### `Prop →σ X`: the canonical 2-element embedding -/

/-- The canonical σ-frame hom from `Prop` into any σ-frame `X`, sending `True`
to `⊤` and `False` to `⊥`. Uses classical logic. -/
noncomputable def propEmbed (X : Type u) [SigmaFrame X] : Prop →σ X where
  toFun p := open Classical in if p then ⊤ else ⊥
  map_inf' p q := by
    classical
    by_cases hp : p <;> by_cases hq : q <;> simp [hp, hq]
  map_top' := if_pos trivial
  map_bot' := if_neg id
  map_σSup' s := by
    classical
    show (if (SigmaCompleteLattice.σSup s : Prop) then (⊤ : X) else ⊥) =
         SigmaCompleteLattice.σSup (fun n => if s n then (⊤ : X) else ⊥)
    by_cases h : ∃ n, s n
    · have hsup : (SigmaCompleteLattice.σSup s : Prop) := (Point.σSup_prop_iff s).mpr h
      rw [if_pos hsup]
      obtain ⟨n, hn⟩ := h
      refine le_antisymm ?_ le_top
      calc (⊤ : X) = (if s n then (⊤ : X) else ⊥) := (if_pos hn).symm
        _ ≤ SigmaCompleteLattice.σSup (fun m => if s m then (⊤ : X) else ⊥) :=
            SigmaCompleteLattice.le_σSup (fun m => if s m then (⊤ : X) else ⊥) n
    · have hnsup : ¬ (SigmaCompleteLattice.σSup s : Prop) :=
        fun hs => h ((Point.σSup_prop_iff s).mp hs)
      rw [if_neg hnsup]
      refine bot_le.antisymm (SigmaCompleteLattice.σSup_le _ ⊥ ?_)
      intro n
      have hn : ¬ s n := fun hs => h ⟨n, hs⟩
      rw [if_neg hn]

@[simp] theorem propEmbed_apply {X : Type u} [SigmaFrame X] (p : Prop) :
    propEmbed X p = open Classical in if p then ⊤ else ⊥ := rfl

@[simp] theorem propEmbed_true {X : Type u} [SigmaFrame X] :
    propEmbed X True = ⊤ := if_pos trivial

@[simp] theorem propEmbed_false {X : Type u} [SigmaFrame X] :
    propEmbed X False = ⊥ := if_neg id

/-! ### `C X = Reals →σ X` and constant functions -/

/-- The type of pointfree continuous real-valued functions on the σ-locale
presented by `X`. Contravariance: `f : Reals →σ X` corresponds classically
to a continuous function `Loc X → ℝ`, whose preimage map sends opens of `ℝ`
to opens of `Loc X`. -/
abbrev C (X : Type u) [SigmaFrame X] : Type u := Reals →σ X

namespace C

variable {X : Type u} [SigmaFrame X]

/-- The constant continuous function `x : ℝ`. Defined as the composition of
the spatial point `pointOfReal x` with the canonical embedding `Prop →σ X`:
each open `a : Reals` is sent to `⊤` if `x` is in `a` (as a point of `Reals`),
else `⊥`. -/
noncomputable def ofReal (x : ℝ) : C X := (propEmbed X).comp (pointOfReal x)

@[simp] theorem ofReal_apply (x : ℝ) (a : Reals) :
    (ofReal x : C X) a = open Classical in if pointOfReal x a then ⊤ else ⊥ :=
  rfl

/-- The constant function `x` evaluates to `⊤` on `gen p q` exactly when
`p < x < q` (i.e., `x` is in the rational interval `(p, q)`). -/
theorem ofReal_gen_of_mem (x : ℝ) (p q : ℚ)
    (h : (p : ℝ) < x ∧ x < (q : ℝ)) :
    (ofReal x : C X) (gen p q) = ⊤ := by
  rw [ofReal_apply]
  classical
  have : pointOfReal x (gen p q) := (pointOfReal_gen x p q).mpr h
  exact if_pos this

/-- The constant function `x` evaluates to `⊥` on `gen p q` exactly when
`x` is **not** in the rational interval `(p, q)`. -/
theorem ofReal_gen_of_not_mem (x : ℝ) (p q : ℚ)
    (h : ¬ ((p : ℝ) < x ∧ x < (q : ℝ))) :
    (ofReal x : C X) (gen p q) = ⊥ := by
  rw [ofReal_apply]
  classical
  have : ¬ pointOfReal x (gen p q) := fun hpq => h ((pointOfReal_gen x p q).mp hpq)
  exact if_neg this

/-! ### Pointwise order on `C X`

The σ-frame hom pointwise order `f ≤ g ↔ ∀ a, f a ≤ g a` (inherited from
`SigmaFrameHom.PartialOrder`) makes `C X` a partial order.

**Important caveat — this is not the analytic order**. The classical
analytic order on continuous functions `f, g : Loc X → ℝ` is "for every
point `x`, `f x ≤ g x`", which pointfreely is "for every upper ray
`(p, ∞)`, the preimage inclusion `f⁻¹((p, ∞)) ⊆ g⁻¹((p, ∞))` holds" —
i.e., it only constrains preimages of upward rays.

The σ-frame hom pointwise order is strictly stronger: it constrains
preimages of *every* open of `ℝ`. In particular, on constant functions
it reduces to equality (for non-trivial codomain), since two real numbers
that lie in exactly the same open neighbourhoods must be equal in `ℝ`
(a `T1` space). The genuine analytic order on `C X` is left for future
work; it requires definable upper-ray opens in `Reals` and a separate
order construction. -/

/-- Pulling order along the spatial point: if `pointOfReal x ≤ pointOfReal y`
in `Point Reals`, then `ofReal x ≤ ofReal y` in `C X` for any σ-frame `X`. -/
theorem ofReal_mono_pointOfReal {x y : ℝ}
    (h : (pointOfReal x : Point Reals) ≤ pointOfReal y) :
    (ofReal x : C X) ≤ ofReal y :=
  SigmaFrameHom.comp_le_comp_left (propEmbed X) h

end C

end Reals
