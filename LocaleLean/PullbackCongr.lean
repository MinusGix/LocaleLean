/-
Copyright (c) 2026 LocaleLean contributors. All rights reserved.
Released under Apache 2.0 license.
-/
import LocaleLean.SigmaSublocale
import LocaleLean.SigmaFrameHom

/-!
# Inverse image on σ-sublocales (MRS Proposition 3.11)

For a σ-continuous map `f : X → Y` (= σ-frame hom `f : O(Y) →σ O(X)`),
there is a pullback map `f⁻¹ : S(Y) → S(X)` on σ-sublocales that:
1. Maps open sublocales to open sublocales: `f⁻¹(openSub U) = openSub (f U)`
2. Preserves arbitrary meets
3. Preserves finite joins

The definition: `pullback f Z = sInf {openSub (f U) | Z ≤ openSub U}`.

## References

* [A. Simpson, *Measure, Randomness, and Sublocales*][simpson2011], Proposition 3.11
-/

universe u v

open SigmaCompleteLattice SigmaCongr

namespace SigmaCongr

variable {α : Type u} {β : Type v} [SigmaFrame α] [SigmaFrame β]

/-! ### Definition -/

/-- The pullback (inverse image) of a σ-sublocale along a σ-frame homomorphism.

Given `f : β →σ α` (the frame hom `f⁻¹ : O(Y) → O(X)`) and `Z : SigmaCongr β`
(a σ-sublocale of `Y`), the pullback `f⁻¹(Z)` is the infimum of all `openSub (f U)`
where `U` is an open neighbourhood of `Z` in `Y`. -/
def pullback (f : β →σ α) (Z : SigmaCongr β) : SigmaCongr α :=
  InfSet.sInf { W : SigmaCongr α | ∃ U : β, Z ≤ openSub U ∧ W = openSub (f U) }

/-! ### Basic properties -/

/-- Monotonicity: if `Z₁ ≤ Z₂`, then `pullback f Z₁ ≤ pullback f Z₂`. -/
theorem pullback_mono (f : β →σ α) {Z₁ Z₂ : SigmaCongr β} (h : Z₁ ≤ Z₂) :
    pullback f Z₁ ≤ pullback f Z₂ := by
  apply SigmaCongr.le_sInf
  intro W ⟨U, hZ₂U, hW⟩
  exact SigmaCongr.sInf_le ⟨U, le_trans h hZ₂U, hW⟩

/-! ### Prop 3.11.1: Pullback maps opens to opens -/

/-- **Prop 3.11**: `pullback f (openSub U) = openSub (f U)`. -/
theorem pullback_openSub (f : β →σ α) (U : β) :
    pullback f (openSub U) = openSub (f U) := by
  apply le_antisymm
  · -- ≤: openSub (f U) is in the defining set (take V = U)
    exact SigmaCongr.sInf_le ⟨U, le_refl _, rfl⟩
  · -- ≥: for each V with openSub U ≤ openSub V, openSub (f U) ≤ openSub (f V)
    apply SigmaCongr.le_sInf
    intro W ⟨V, hUV, hW⟩
    rw [hW]
    exact openSub_mono (f.monotone (openSub_le_openSub_iff.mp hUV))

/-- Pullback preserves ⊤. -/
theorem pullback_top (f : β →σ α) : pullback f ⊤ = ⊤ := by
  have h := pullback_openSub f ⊤
  rwa [openSub_top, map_top, openSub_top] at h

/-- Pullback preserves ⊥. -/
theorem pullback_bot (f : β →σ α) : pullback f ⊥ = ⊥ := by
  have h := pullback_openSub f ⊥
  rwa [openSub_bot, SigmaFrameHomClass.map_bot, openSub_bot] at h

/-! ### Prop 3.11.2: Pullback preserves finite joins -/

/-- Pullback preserves `⊔`: easy direction. -/
theorem pullback_sup_ge (f : β →σ α) (Z₁ Z₂ : SigmaCongr β) :
    pullback f Z₁ ⊔ pullback f Z₂ ≤ pullback f (Z₁ ⊔ Z₂) := by
  -- For each U with Z₁ ⊔ Z₂ ≤ openSub U (= Z₁ ≤ openSub U ∧ Z₂ ≤ openSub U):
  -- openSub (f U) ∈ S₁ and S₂, so pullback f Zᵢ ≤ openSub (f U)
  apply SigmaCongr.le_sInf
  intro W ⟨U, hU, hW⟩
  rw [hW]
  have hZ₁ : Z₁ ≤ openSub U := le_trans le_sup_left hU
  have hZ₂ : Z₂ ≤ openSub U := le_trans le_sup_right hU
  exact sup_le
    (SigmaCongr.sInf_le ⟨U, hZ₁, rfl⟩)
    (SigmaCongr.sInf_le ⟨U, hZ₂, rfl⟩)

/-- Pullback preserves `⊔`: hard direction.
Uses that `sInf S₁ ⊔ sInf S₂ = sInf {s₁ ⊔ s₂ | s₁ ∈ S₁, s₂ ∈ S₂}`
(coframe distributivity) and `openSub (f U) ⊔ openSub (f V) = openSub (f (U ⊔ V))`,
with `U ⊔ V` being a joint open neighbourhood. -/
theorem pullback_sup_le (f : β →σ α) (Z₁ Z₂ : SigmaCongr β) :
    pullback f (Z₁ ⊔ Z₂) ≤ pullback f Z₁ ⊔ pullback f Z₂ := by
  sorry

/-- **Prop 3.11**: Pullback preserves finite joins. -/
theorem pullback_sup (f : β →σ α) (Z₁ Z₂ : SigmaCongr β) :
    pullback f (Z₁ ⊔ Z₂) = pullback f Z₁ ⊔ pullback f Z₂ :=
  le_antisymm (pullback_sup_le f Z₁ Z₂) (pullback_sup_ge f Z₁ Z₂)

/-! ### Prop 3.11.3: Pullback preserves arbitrary meets -/

/-- Pullback preserves `sInf`: easy direction (from monotonicity).
`pullback f (sInf S) ≤ sInf (pullback f '' S)` since pullback f is monotone. -/
theorem pullback_sInf_le (f : β →σ α) (S : Set (SigmaCongr β)) :
    pullback f (InfSet.sInf S) ≤ InfSet.sInf (pullback f '' S) := by
  apply SigmaCongr.le_sInf
  intro W hW
  obtain ⟨Y, hY, rfl⟩ := hW
  exact pullback_mono f (SigmaCongr.sInf_le hY)

/-- Pullback preserves `sInf`: hard direction. -/
theorem pullback_sInf_ge (f : β →σ α) (S : Set (SigmaCongr β)) :
    InfSet.sInf (pullback f '' S) ≤ pullback f (InfSet.sInf S) := by
  sorry

/-- **Prop 3.11**: Pullback preserves arbitrary meets. -/
theorem pullback_sInf (f : β →σ α) (S : Set (SigmaCongr β)) :
    pullback f (InfSet.sInf S) = InfSet.sInf (pullback f '' S) :=
  le_antisymm (pullback_sInf_le f S) (pullback_sInf_ge f S)

end SigmaCongr
