/-
Copyright (c) 2026 LocaleLean contributors. All rights reserved.
Released under Apache 2.0 license.
-/
import LocaleLean.SigmaSublocale
import Mathlib.Order.Sublocale

/-!
# Bridge: Mathlib `Sublocale α` → our `SigmaSublocale α`

For `α : Order.Frame`, Mathlib provides `Sublocale α` (Picado-Pultr-style:
subsets of `α` closed under arbitrary meets and Heyting implication, dually
the lattice of frame congruences). Our `SigmaSublocale α` is the σ-frame
congruences (preserving finite meets and countable joins).

Every Mathlib `Sublocale` extends to a `SigmaSublocale`: a frame congruence is
in particular a σ-frame congruence. We construct this map via the
corresponding `Nucleus`, with the equivalence relation `a ≡ b ↔ j(a) = j(b)`.

This is the missing bridge for Manuell §4.2 (`ℂL = ℂ_κL` makes sense because
`ℂL` and `ℂ_κL` are now both stateable: `Sublocale α` and `SigmaSublocale α`
respectively, and the inclusion is exactly `Sublocale.toSigmaSublocale`).

## References

* Manuell, *Congruence frames of frames and κ-frames*, §4.2.
* Picado–Pultr, *Frames and Locales*, §III.5 (frame congruences ↔ nuclei
  ↔ sublocales).
-/

universe u

variable {α : Type u}

namespace Nucleus

variable [Order.Frame α]

/-- The σ-frame congruence on `α` induced by a nucleus `j`: `a ≡ b` iff
`j a = j b`. The frame structure makes this preserve finite meets (since
`j` is an `InfHom`) and countable joins (via the nucleus closure argument).
-/
def toSigmaSublocale (j : Nucleus α) : SigmaSublocale α where
  rel a b := j a = j b
  equiv := ⟨fun _ => rfl, Eq.symm, Eq.trans⟩
  inf_congr {a a' b b'} ha hb := by
    show j (a ⊓ b) = j (a' ⊓ b')
    rw [InfHomClass.map_inf, InfHomClass.map_inf, ha, hb]
  σSup_congr {f g} h := by
    show j (SigmaCompleteLattice.σSup f) = j (SigmaCompleteLattice.σSup g)
    -- For each direction: σSup f ≤ j(σSup g) (using f n ≤ j(f n) = j(g n) ≤ j(σSup g)),
    -- then j(σSup f) ≤ j(j(σSup g)) ≤ j(σSup g) by idempotence.
    have hmono : ∀ {x y : α}, x ≤ y → j x ≤ j y :=
      fun hxy => j.monotone hxy
    have hidem : ∀ x : α, j (j x) ≤ j x := fun x => NucleusClass.idempotent x j
    have hinfl : ∀ x : α, x ≤ j x := fun x => NucleusClass.le_apply x j
    have key : ∀ {f g : ℕ → α}, (∀ n, j (f n) = j (g n)) →
        j (SigmaCompleteLattice.σSup f) ≤ j (SigmaCompleteLattice.σSup g) := by
      intro f g hh
      have hsup : SigmaCompleteLattice.σSup f ≤ j (SigmaCompleteLattice.σSup g) := by
        apply SigmaCompleteLattice.σSup_le
        intro n
        calc f n ≤ j (f n) := hinfl _
          _ = j (g n) := hh n
          _ ≤ j (SigmaCompleteLattice.σSup g) :=
              hmono (SigmaCompleteLattice.le_σSup g n)
      exact (hmono hsup).trans (hidem _)
    exact le_antisymm (key h) (key (fun n => (h n).symm))

@[simp] theorem toSigmaSublocale_rel (j : Nucleus α) (a b : α) :
    (toSigmaSublocale j).rel a b ↔ j a = j b := Iff.rfl

end Nucleus

namespace Sublocale

variable [Order.Frame α]

/-- The σ-frame congruence underlying a Mathlib `Sublocale`. -/
noncomputable def toSigmaSublocale (S : Sublocale α) : SigmaSublocale α :=
  Nucleus.toSigmaSublocale (Sublocale.toNucleus S)

end Sublocale

/-- The hypothesis `ℂL = ℂ_κL` of Manuell Lemma 4.18: every σ-frame congruence
on `α` arises from a frame congruence (equivalently, `Sublocale.toSigmaSublocale`
is surjective). -/
def IsℂL_eq_ℂκL (α : Type u) [Order.Frame α] : Prop :=
  Function.Surjective (Sublocale.toSigmaSublocale (α := α))
