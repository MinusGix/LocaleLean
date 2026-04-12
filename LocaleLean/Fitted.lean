/-
Copyright (c) 2026 LocaleLean contributors. All rights reserved.
Released under Apache 2.0 license.
-/
import LocaleLean.OpenFilter

/-!
# Fitted σ-locales

A σ-locale `X` is *fitted* (Simpson, Definition 4.3) if every σ-sublocale equals the
meet of its open neighbourhoods.

The open neighbourhood filter of `Y` is `N(Y) = {U ∈ O(X) | Y ≤ openSub U}`. In
our ordering on `SigmaSublocale`, `Y ≤ openSub U` means `Y` is a smaller sublocale
(the open congruence refines `Y`'s), i.e., `Y ⊆ openSub U` in Simpson's notation.

The condition `Y = ⋂ N(Y)` means `Y` is the greatest lower bound (infimum) of
`{openSub U | U ∈ N(Y)}`. The ≤ direction (`Y ≤ ⋂ N(Y)`) is always true: `Y` is
a lower bound for each open neighbourhood, hence below the GLB. The non-trivial
direction (`⋂ N(Y) ≤ Y`) says any congruence finer than all open neighbourhoods of
`Y` is finer than `Y` itself.

Note: the pointwise condition "∀ U ∈ N(Y), a ⊓ U = b ⊓ U → Y.rel a b" characterizes
the *join* (intersection of congruences), which is always ≤ Y. Fittedness involves the
*meet* (generated congruence), which is a strictly stronger condition requiring closure
under transitivity chains through different open neighbourhoods.

Fittedness is the key separation property needed for Theorem 1: that the outer measure
`μ*` is a genuine measure on `S(X)`.

## Main definitions

* `SigmaSublocale.IsFitted` — a σ-frame is fitted (Def 4.3 / Prop 4.2)

## References

* [A. Simpson, *Measure, Randomness, and Sublocales*][simpson2011], Definition 4.3
-/

universe u

namespace SigmaSublocale

open SigmaCompleteLattice

variable {α : Type u} [SigmaFrame α]

/-- A σ-locale (presented by a σ-frame `α`) is *fitted* if every σ-sublocale `Y`
is the infimum (greatest lower bound) of its open neighbourhoods
`{openSub U | Y ≤ openSub U}`.

Since `Y` is always a lower bound of its open neighbourhoods, this reduces to:
any `Z` that is also a lower bound (i.e., `Z ≤ openSub U` for every `U ∈ N(Y)`)
satisfies `Z ≤ Y`. This is exactly the GLB universal property.

This is condition 1 of Proposition 4.2 in Simpson's paper. -/
def IsFitted (α : Type u) [SigmaFrame α] : Prop :=
  ∀ (Y Z : SigmaSublocale α),
    (∀ U, Y ≤ openSub U → Z ≤ openSub U) → Z ≤ Y

/-- Every open sublocale satisfies the fitted condition at itself:
if `Z ≤ openSub U` for all `U` with `openSub W ≤ openSub U`, then `Z ≤ openSub W`
(take `U = W`). -/
theorem openSub_isFitted_at (W : α) (Z : SigmaSublocale α)
    (h : ∀ U, openSub W ≤ openSub U → Z ≤ openSub U) :
    Z ≤ openSub W :=
  h W (le_refl _)

/-- In a fitted σ-locale, a σ-sublocale is determined by its open neighbourhoods:
`Y ≤ Z ↔ ∀ U, Y ≤ openSub U → Z ≤ openSub U`. -/
theorem isFitted_le_iff (hfit : IsFitted α) (Y Z : SigmaSublocale α) :
    Z ≤ Y ↔ ∀ U, Y ≤ openSub U → Z ≤ openSub U :=
  ⟨fun hZY _U hYU => le_trans hZY hYU, hfit Y Z⟩

/-- In a fitted σ-locale, two sublocales are equal iff they have the same open
neighbourhoods. -/
theorem isFitted_eq_iff (hfit : IsFitted α) (Y Z : SigmaSublocale α) :
    Y = Z ↔ ∀ U, Y ≤ openSub U ↔ Z ≤ openSub U := by
  constructor
  · rintro rfl; exact fun _ => Iff.rfl
  · intro h; apply le_antisymm
    · exact hfit Z Y (fun U hZU => (h U).mpr hZU)
    · exact hfit Y Z (fun U hYU => (h U).mp hYU)

/-- **Equivalent characterization**: `IsFitted` iff every sublocale equals the
`sInf` of its open neighbourhoods. This matches Simpson's literal statement
(Def 4.3 / Prop 4.2). -/
theorem isFitted_iff_eq_sInf :
    IsFitted α ↔
      ∀ Y : SigmaSublocale α, Y = SigmaSublocale.sInf {W | ∃ U, Y ≤ openSub U ∧ W = openSub U} := by
  constructor
  · intro hfit Y
    apply le_antisymm
    · apply SigmaSublocale.le_sInf
      rintro _ ⟨U, hYU, rfl⟩; exact hYU
    · apply hfit Y
      intro U hYU; exact SigmaSublocale.sInf_le ⟨U, hYU, rfl⟩
  · intro h Y Z hZ
    rw [h Y]
    apply SigmaSublocale.le_sInf
    rintro _ ⟨U, hYU, rfl⟩; exact hZ U hYU

/-- In a fitted σ-locale, `⋂(N(Y)) = Y`: the filter-meet of the neighbourhood
filter recovers the sublocale. This is the counit being an isomorphism. -/
theorem filterMeet_neighFilter (hfit : IsFitted α) (Y : SigmaSublocale α) :
    OpenFilter.filterMeet (OpenFilter.neighFilter Y) = Y := by
  apply le_antisymm
  · apply hfit Y
    intro U hYU
    exact OpenFilter.filterMeet_le_openSub hYU
  · exact OpenFilter.le_filterMeet_neighFilter Y

/-- In a fitted σ-locale, `filterMeet (sInf (N '' C)) ≤ sInf C`:
the filter-meet of the infimum of neighbourhood filters refines the sublocale
infimum. This is the key inequality for transferring cocontinuity. -/
theorem filterMeet_sInf_neighFilter_le (hfit : IsFitted α)
    (C : Set (SigmaSublocale α)) :
    OpenFilter.filterMeet (InfSet.sInf (OpenFilter.neighFilter '' C)) ≤ InfSet.sInf C := by
  apply SigmaSublocale.le_sInf; intro Y hY
  rw [← filterMeet_neighFilter hfit Y]
  exact OpenFilter.filterMeet_mono (_root_.sInf_le
    (show OpenFilter.neighFilter Y ∈ OpenFilter.neighFilter '' C from
      Set.mem_image_of_mem _ hY))

end SigmaSublocale
