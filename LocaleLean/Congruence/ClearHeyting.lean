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

/-! ### Manuell Def 2.40 and Lemma 2.42 — clear σ-frames

A σ-frame `L` is *clear* when its largest dense congruence `densestSub = DL`
equals `⊤` in our order (= Manuell's `0` in `CL`). Lemma 2.42 characterizes
clearness via injectivity of the principal pseudocomplement map. -/

/-- **Manuell Def 2.40.** A σ-frame is *clear* when its largest dense
congruence is the identity. In our sublocale order this means
`densestSub = ⊤`. -/
def IsClear (α : Type u) [SigmaFrame α] : Prop :=
  (densestSub : SigmaSublocale α) = ⊤

/-- `densestSub = clearCongr ⊥` (from `clearCongr_bot`), hence
`IsClear α ↔ clearCongr (⊥ : SigmaIdeal α) = ⊤`. -/
theorem isClear_iff_clearCongr_bot_eq_top :
    IsClear α ↔ (clearCongr (⊥ : SigmaIdeal α)) = (⊤ : SigmaSublocale α) := by
  rw [IsClear, clearCongr_bot]

/-- **Manuell Lemma 2.42.** A σ-frame `L` is clear iff no two distinct
principal ideals on `L` have the same pseudocomplement in `ℌ_κ L` — i.e., the
map `a ↦ principal a ⇨ ⊥` is injective. -/
theorem isClear_iff_principal_himp_bot_injective :
    IsClear α ↔
      Function.Injective (fun a : α => (SigmaIdeal.principal a ⇨ (⊥ : SigmaIdeal α))) := by
  rw [isClear_iff_clearCongr_bot_eq_top]
  refine ⟨fun h a b hab => ?_, fun hinj => ?_⟩
  · -- From `clearCongr ⊥ = ⊤`: `(clearCongr ⊥).rel a b ↔ a = b`.
    -- And by Cor 2.37, `(clearCongr ⊥).rel a b ↔ principal a ⇨ ⊥ = principal b ⇨ ⊥`.
    have : (clearCongr (⊥ : SigmaIdeal α)).rel a b := by
      rw [clearCongr_iff_principal_himp_eq]; exact hab
    rw [h] at this
    exact this
  · -- `hinj` + Cor 2.37 gives `(clearCongr ⊥).rel a b ↔ a = b`, which is `= ⊤`.
    apply SigmaSublocale.ext
    intro a b
    rw [clearCongr_iff_principal_himp_eq]
    refine ⟨fun h => ?_, fun h => h ▸ rfl⟩
    exact hinj h
