/-
Copyright (c) 2026 LocaleLean contributors. All rights reserved.
Released under Apache 2.0 license.
-/
import LocaleLean.Congruence.Dense
import LocaleLean.SigmaIdealFrame

/-!
# Manuell Cor 2.37 — `∂_I` via the Heyting arrow in `ℌ_κ L`

With `SigmaIdeal α` now carrying its `Order.Frame` structure (and hence a
`HeytingAlgebra` structure with arrow `⇨`), Manuell's Corollary 2.37 reads:

  `(clearCongr I).rel a b ↔ principal a ⇨ I = principal b ⇨ I`

The proof boils down to the explicit description

  `principal a ⇨ I = {x : α | x ⊓ a ∈ I}`

as a σ-ideal, which follows from the Heyting Galois connection
`x ≤ J ⇨ K ↔ x ⊓ J ≤ K` together with `principal_le_iff` and `principal_inf`.

## References

* Manuell, *Congruence frames of frames and κ-frames*, Cor 2.37.
-/

universe u

open SigmaSublocale

variable {α : Type u} [SigmaFrame α]

namespace SigmaIdeal

/-- The Heyting arrow `principal a ⇨ I` in `SigmaIdeal α` has carrier
`{x | x ⊓ a ∈ I}`. -/
@[simp] theorem mem_principal_himp (a : α) (I : SigmaIdeal α) (x : α) :
    x ∈ principal a ⇨ I ↔ x ⊓ a ∈ I := by
  rw [← principal_le_iff (a := x), ← principal_le_iff (a := x ⊓ a),
      principal_inf, le_himp_iff]

end SigmaIdeal

/-- **Manuell Corollary 2.37.** `clearCongr I` relates `a ↔ b` iff their
principal Heyting arrows into `I` agree. -/
theorem clearCongr_iff_principal_himp_eq (I : SigmaIdeal α) (a b : α) :
    (clearCongr I).rel a b ↔
      (SigmaIdeal.principal a ⇨ I) = (SigmaIdeal.principal b ⇨ I) := by
  refine ⟨fun h => SetLike.ext fun x => ?_, fun h x => ?_⟩
  · rw [SigmaIdeal.mem_principal_himp, SigmaIdeal.mem_principal_himp,
        inf_comm x a, inf_comm x b]
    exact h x
  · have hx := SetLike.ext_iff.mp h x
    rw [SigmaIdeal.mem_principal_himp, SigmaIdeal.mem_principal_himp] at hx
    rw [inf_comm a x, inf_comm b x]
    exact hx
