/-
Copyright (c) 2026 LocaleLean contributors. All rights reserved.
Released under Apache 2.0 license.
-/
import LocaleLean.Reals.Point
import LocaleLean.Reals.Spatiality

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
* `Reals.upperRay p` / `Reals.lowerRay q` — the rays `(p, ∞)` / `(-∞, q)`
  of ℝ as elements of `Reals`. Together they generate `Reals` as a σ-frame
  via `gen p q = upperRay p ⊓ lowerRay q`.
* `Reals.hom_ext` (in `Reals.lean`) and `Reals.hom_ext_of_agree_on_rays` —
  σ-frame homs `Reals →σ M` are determined by their values on `gen` (or
  equivalently on all rays).
* `Reals.C X` — the type `Reals →σ X` of pointfree continuous functions.
* `Reals.C.ofReal x` — the constant function `x : ℝ`.
* `Reals.C.AnLE` — the analytic order on `C X`: comparison via preimages
  of upper rays. Strictly weaker than the σ-frame hom pointwise order.
* `Reals.C.pullback g f` — pullback of `f : C X` along `g : X →σ Y`.

## Main results

* `Reals.C.ofReal_AnLE_ofReal_iff` — for non-trivial codomain,
  `AnLE (ofReal x) (ofReal y) ↔ x ≤ y` (matches the classical order).
* `Reals.C.pullback_ofReal` — pullback preserves constants.
* `Reals.comp_propEmbed` — `propEmbed` is the unique σ-frame hom from `Prop`.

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

/-- Any σ-frame hom `g : X →σ Y` collapses with `propEmbed X` to give `propEmbed Y`.
This says `propEmbed` is "natural in `X`": it's the unique σ-frame hom `Prop →σ X`
sending `True` to `⊤` and `False` to `⊥`, so all `propEmbed` instances agree
under post-composition. -/
theorem comp_propEmbed {X Y : Type u} [SigmaFrame X] [SigmaFrame Y]
    (g : X →σ Y) : g.comp (propEmbed X) = propEmbed Y := by
  ext p
  classical
  rw [SigmaFrameHom.comp_apply]
  by_cases hp : p
  · simp [propEmbed_apply, hp]
  · simp [propEmbed_apply, hp]

/-! ### Upper rays in `Reals`

The upper ray `(p, ∞) ⊆ ℝ` as an element of `Reals` is the σ-sup of all
bounded intervals `gen p (p + n)` for `n : ℕ`. This is the natural pointfree
representative used to define the analytic order on `C X` below. -/

/-- The upper ray `(p, ∞) ⊆ ℝ` as an element of `Reals`. -/
noncomputable def upperRay (p : ℚ) : Reals :=
  SigmaCompleteLattice.σSup (fun n : ℕ => gen p (p + (n : ℚ)))

/-- `toOpens (upperRay p)` carries the open ray `(p, ∞) ⊆ ℝ`. -/
theorem toOpens_upperRay (p : ℚ) :
    ((toOpens (upperRay p) : TopologicalSpace.Opens ℝ) : Set ℝ) = Set.Ioi (p : ℝ) := by
  rw [upperRay, SigmaFrameHom.map_σSup]
  change (((⨆ n : ℕ, toOpens (gen p (p + (n : ℚ)))) : TopologicalSpace.Opens ℝ)
            : Set ℝ) = _
  rw [TopologicalSpace.Opens.coe_iSup]
  ext x
  simp only [Set.mem_iUnion, toOpens_gen, intervalOpens_coe, Set.mem_Ioo, Set.mem_Ioi]
  refine ⟨fun ⟨_, hpx, _⟩ => hpx, fun hpx => ?_⟩
  obtain ⟨n, hn⟩ := exists_nat_gt (x - (p : ℝ))
  refine ⟨n, hpx, ?_⟩
  push_cast
  linarith

/-- `pointOfReal x` evaluated at the upper ray `(p, ∞)`: returns `(p : ℝ) < x`. -/
@[simp] theorem pointOfReal_upperRay (x : ℝ) (p : ℚ) :
    pointOfReal x (upperRay p) = ((p : ℝ) < x) := by
  apply propext
  rw [pointOfReal_mem_iff, toOpens_upperRay]
  exact Set.mem_Ioi

/-! ### Lower rays in `Reals`

Symmetric to `upperRay`: the lower ray `(-∞, q)` as the σ-sup of bounded
intervals `gen (q - n) q`. Together with upper rays, these generate all of
`Reals` as a σ-frame (via `gen p q = upperRay p ⊓ lowerRay q`). -/

/-- The lower ray `(-∞, q) ⊆ ℝ` as an element of `Reals`. -/
noncomputable def lowerRay (q : ℚ) : Reals :=
  SigmaCompleteLattice.σSup (fun n : ℕ => gen (q - (n : ℚ)) q)

/-- `toOpens (lowerRay q)` carries the open ray `(-∞, q) ⊆ ℝ`. -/
theorem toOpens_lowerRay (q : ℚ) :
    ((toOpens (lowerRay q) : TopologicalSpace.Opens ℝ) : Set ℝ) = Set.Iio (q : ℝ) := by
  rw [lowerRay, SigmaFrameHom.map_σSup]
  change (((⨆ n : ℕ, toOpens (gen (q - (n : ℚ)) q)) : TopologicalSpace.Opens ℝ)
            : Set ℝ) = _
  rw [TopologicalSpace.Opens.coe_iSup]
  ext x
  simp only [Set.mem_iUnion, toOpens_gen, intervalOpens_coe, Set.mem_Ioo, Set.mem_Iio]
  refine ⟨fun ⟨_, _, hxq⟩ => hxq, fun hxq => ?_⟩
  obtain ⟨n, hn⟩ := exists_nat_gt ((q : ℝ) - x)
  refine ⟨n, ?_, hxq⟩
  push_cast
  linarith

/-- `pointOfReal x` evaluated at the lower ray `(-∞, q)`: returns `x < (q : ℝ)`. -/
@[simp] theorem pointOfReal_lowerRay (x : ℝ) (q : ℚ) :
    pointOfReal x (lowerRay q) = (x < (q : ℝ)) := by
  apply propext
  rw [pointOfReal_mem_iff, toOpens_lowerRay]
  exact Set.mem_Iio

/-! ### Rays generate `gen`: the structural completion of the rays story -/

/-- **Rays generate `gen`**: each bounded interval generator decomposes as the
meet of the corresponding upper and lower rays. Proved by spatiality:
classically `Ioo p q = Ioi p ∩ Iio q`, and `toOpens` is injective. -/
theorem gen_eq_upperRay_inf_lowerRay (p q : ℚ) :
    gen p q = upperRay p ⊓ lowerRay q := by
  apply toOpens_injective
  rw [SigmaFrameHom.map_inf]
  apply TopologicalSpace.Opens.ext
  rw [TopologicalSpace.Opens.coe_inf, toOpens_gen, intervalOpens_coe,
      toOpens_upperRay, toOpens_lowerRay]
  exact Set.Ioi_inter_Iio.symm

/-- **Disjoint rays**: when `q ≤ p`, the upper ray `(p, ∞)` and the lower ray
`(-∞, q)` are disjoint, so their meet is `⊥`. Pointfree analog of
`Ioi p ∩ Iio q = ∅` when `q ≤ p`. -/
theorem upperRay_inf_lowerRay_of_le {p q : ℚ} (h : q ≤ p) :
    upperRay p ⊓ lowerRay q = (⊥ : Reals) := by
  rw [← gen_eq_upperRay_inf_lowerRay]
  exact gen_eq_bot_of_ge h

/-- **Covering rays**: when `p < q`, the upper ray `(p, ∞)` and the lower ray
`(-∞, q)` cover all of `ℝ`, so their join is `⊤`. Pointfree analog of
`Ioi p ∪ Iio q = univ` when `p < q`. Proved by reducing to
`top_eq_σiSup_gen` and case-splitting each generator `(a, b)`: either it sits
in the upper ray (when `p ≤ a`), in the lower ray (when `b ≤ q`), or splits via
R2 as `gen a q ⊔ gen p b` (when `a < p < q < b`). -/
theorem upperRay_sup_lowerRay_of_lt {p q : ℚ} (h : p < q) :
    upperRay p ⊔ lowerRay q = (⊤ : Reals) := by
  refine top_le_iff.mp ?_
  rw [top_eq_σiSup_gen]
  apply SigmaCompleteLattice.σiSup_le
  intro ab
  set a := ab.1
  set b := ab.2
  change gen a b ≤ upperRay p ⊔ lowerRay q
  by_cases hap : p ≤ a
  · -- gen a b ≤ upperRay p.
    refine le_sup_of_le_left ?_
    obtain ⟨n, hn⟩ : ∃ n : ℕ, b - p < (n : ℚ) := exists_nat_gt _
    calc gen a b ≤ gen p (p + (n : ℚ)) := gen_le_gen hap (by linarith)
      _ ≤ upperRay p := by
          rw [upperRay]
          exact SigmaCompleteLattice.le_σSup
            (fun n : ℕ => gen p (p + (n : ℚ))) n
  · push_neg at hap
    by_cases hbq : b ≤ q
    · -- gen a b ≤ lowerRay q.
      refine le_sup_of_le_right ?_
      obtain ⟨n, hn⟩ : ∃ n : ℕ, q - a < (n : ℚ) := exists_nat_gt _
      calc gen a b ≤ gen (q - (n : ℚ)) q := gen_le_gen (by linarith) hbq
        _ ≤ lowerRay q := by
            rw [lowerRay]
            exact SigmaCompleteLattice.le_σSup
              (fun n : ℕ => gen (q - (n : ℚ)) q) n
    · -- a < p < q < b: split via R2 as gen a q ⊔ gen p b, fit each piece.
      push_neg at hbq
      have hsplit : gen a b = gen a q ⊔ gen p b :=
        (gen_sup_gen hap.le h hbq.le).symm
      rw [hsplit]
      apply sup_le
      · -- gen a q ≤ lowerRay q.
        refine le_sup_of_le_right ?_
        obtain ⟨n, hn⟩ : ∃ n : ℕ, q - a < (n : ℚ) := exists_nat_gt _
        calc gen a q ≤ gen (q - (n : ℚ)) q := gen_le_gen (by linarith) le_rfl
          _ ≤ lowerRay q := by
              rw [lowerRay]
              exact SigmaCompleteLattice.le_σSup
                (fun n : ℕ => gen (q - (n : ℚ)) q) n
      · -- gen p b ≤ upperRay p.
        refine le_sup_of_le_left ?_
        obtain ⟨n, hn⟩ : ∃ n : ℕ, b - p < (n : ℚ) := exists_nat_gt _
        calc gen p b ≤ gen p (p + (n : ℚ)) := gen_le_gen le_rfl (by linarith)
          _ ≤ upperRay p := by
              rw [upperRay]
              exact SigmaCompleteLattice.le_σSup
                (fun n : ℕ => gen p (p + (n : ℚ))) n

/-- **Extensionality on rays**: two σ-frame homs `Reals →σ M` agreeing on
every upper ray *and* every lower ray are equal. Reduces to `Reals.hom_ext`
via `gen_eq_upperRay_inf_lowerRay`. -/
theorem hom_ext_of_agree_on_rays {M : Type u} [SigmaFrame M] {ψ φ : Reals →σ M}
    (hupper : ∀ p, ψ (upperRay p) = φ (upperRay p))
    (hlower : ∀ q, ψ (lowerRay q) = φ (lowerRay q)) : ψ = φ := by
  apply Reals.hom_ext
  intro p q
  rw [gen_eq_upperRay_inf_lowerRay, SigmaFrameHom.map_inf,
      SigmaFrameHom.map_inf, hupper p, hlower q]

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

/-! ### Value of `ofReal` on upper rays -/

/-- The constant function `x` evaluated on the upper ray `(p, ∞)` is `⊤`
exactly when `x > p`. -/
@[simp] theorem ofReal_upperRay (x : ℝ) (p : ℚ) :
    (ofReal x : C X) (upperRay p) = propEmbed X ((p : ℝ) < x) := by
  change ((propEmbed X).comp (pointOfReal x)) (upperRay p) = _
  rw [SigmaFrameHom.comp_apply, pointOfReal_upperRay]

/-- The constant function `x` evaluated on the lower ray `(-∞, q)` is `⊤`
exactly when `x < q`. -/
@[simp] theorem ofReal_lowerRay (x : ℝ) (q : ℚ) :
    (ofReal x : C X) (lowerRay q) = propEmbed X (x < (q : ℝ)) := by
  change ((propEmbed X).comp (pointOfReal x)) (lowerRay q) = _
  rw [SigmaFrameHom.comp_apply, pointOfReal_lowerRay]

/-! ### Analytic order on `C X`

The classical pointwise order on continuous functions `Loc X → ℝ`
corresponds pointfreely to comparing preimages of upward rays. We define
this as a separate relation `AnLE` (the σ-frame hom pointwise order is
strictly stronger; see the discussion above).

`AnLE` is a preorder. On constants, `AnLE (ofReal x) (ofReal y) ↔ x ≤ y`
(for `Nontrivial` codomain), recovering the analytic comparison. -/

/-- The analytic order on `C X`: comparison of preimages of upward rays.
For `f, g : C X`, `AnLE f g` says `f (upperRay p) ≤ g (upperRay p)` for
every rational threshold `p`. -/
def AnLE (f g : C X) : Prop := ∀ p : ℚ, f (upperRay p) ≤ g (upperRay p)

@[refl] theorem AnLE.rfl (f : C X) : AnLE f f := fun _ => le_refl _

theorem AnLE.trans {f g h : C X} (hfg : AnLE f g) (hgh : AnLE g h) : AnLE f h :=
  fun p => le_trans (hfg p) (hgh p)

/-- The pointwise σ-frame hom order refines the analytic order. -/
theorem AnLE_of_le {f g : C X} (h : f ≤ g) : AnLE f g :=
  fun p => h (upperRay p)

/-- For a non-trivial codomain, `propEmbed` reflects order: comparing the
embeddings of two propositions is equivalent to (the truth of) implication. -/
theorem propEmbed_le_propEmbed_iff (X : Type u) [SigmaFrame X] [Nontrivial X]
    {p q : Prop} : propEmbed X p ≤ propEmbed X q ↔ (p → q) := by
  classical
  refine ⟨fun h hp => ?_, fun himpl => ?_⟩
  · by_contra hq
    have hl : propEmbed X p = ⊤ := by simp [propEmbed_apply, hp]
    have hr : propEmbed X q = ⊥ := by simp [propEmbed_apply, hq]
    rw [hl, hr] at h
    exact (bot_lt_top : (⊥ : X) < ⊤).not_ge h
  · by_cases hp : p
    · simp [propEmbed_apply, hp, himpl hp]
    · simp [propEmbed_apply, hp]

/-- **Constants under the analytic order match the real order**: for
non-trivial codomain, `AnLE (ofReal x) (ofReal y) ↔ x ≤ y`. This is the
key bridge between the pointfree analytic order on `C X` and the classical
order on `ℝ`. -/
theorem ofReal_AnLE_ofReal_iff [Nontrivial X] (x y : ℝ) :
    AnLE (ofReal x : C X) (ofReal y) ↔ x ≤ y := by
  refine ⟨fun h => ?_, fun hxy p => ?_⟩
  · by_contra hxy
    push_neg at hxy
    obtain ⟨p, hyp, hpx⟩ := exists_rat_btwn hxy
    have hp := h p
    rw [ofReal_upperRay, ofReal_upperRay,
        propEmbed_le_propEmbed_iff] at hp
    exact lt_irrefl (p : ℝ) ((hp hpx).trans hyp)
  · rw [ofReal_upperRay, ofReal_upperRay, propEmbed_le_propEmbed_iff]
    exact fun hpx => hpx.trans_le hxy

/-! ### Pullback along a locale map -/

variable {Y : Type u} [SigmaFrame Y]

/-- Pull back a continuous real-valued function along a locale map. If
`g : X →σ Y` represents a continuous map `Loc Y → Loc X` (locale-direction
contravariance), then `pullback g f := g.comp f` sends `f : C X` (a
continuous `Loc X → ℝ`) to a continuous `Loc Y → ℝ`. -/
noncomputable def pullback (g : X →σ Y) (f : C X) : C Y := g.comp f

@[simp] theorem pullback_apply (g : X →σ Y) (f : C X) (a : Reals) :
    pullback g f a = g (f a) := rfl

@[simp] theorem pullback_id (f : C X) :
    pullback SigmaFrameHom.id f = f := SigmaFrameHom.id_comp f

theorem pullback_comp {Z : Type u} [SigmaFrame Z]
    (h : Y →σ Z) (g : X →σ Y) (f : C X) :
    pullback h (pullback g f) = pullback (h.comp g) f :=
  (SigmaFrameHom.comp_assoc h g f).symm

/-- Pullback is monotone in the pointwise σ-frame hom order. -/
theorem pullback_mono (g : X →σ Y) {f₁ f₂ : C X} (h : f₁ ≤ f₂) :
    pullback g f₁ ≤ pullback g f₂ :=
  SigmaFrameHom.comp_le_comp_left g h

/-- Pullback is monotone in the analytic order: σ-frame homs preserve
the upper-ray comparisons. -/
theorem pullback_anMono (g : X →σ Y) {f₁ f₂ : C X} (h : AnLE f₁ f₂) :
    AnLE (pullback g f₁) (pullback g f₂) :=
  fun p => SigmaFrameHomClass.monotone g (h p)

/-- **Pullback preserves constants**: for any locale map `g : X →σ Y` and
real `x`, the pullback of `ofReal x : C X` is `ofReal x : C Y`. -/
theorem pullback_ofReal (g : X →σ Y) (x : ℝ) :
    pullback g (ofReal x) = (ofReal x : C Y) := by
  change g.comp ((propEmbed X).comp (pointOfReal x)) =
         (propEmbed Y).comp (pointOfReal x)
  rw [← SigmaFrameHom.comp_assoc, comp_propEmbed]

end C

end Reals
