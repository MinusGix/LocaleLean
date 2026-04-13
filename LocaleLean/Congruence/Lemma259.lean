/-
Copyright (c) 2026 LocaleLean contributors. All rights reserved.
Released under Apache 2.0 license.
-/
import LocaleLean.Congruence.CongruenceFrame

/-!
# Manuell Lemma 2.59 — `nablaHom` is iso iff `α` is Boolean

Manuell, Lemma 2.59: `∇_• : L → 𝔠L` is an isomorphism iff `L` is Boolean.

We state this as `Function.Bijective nablaHom ↔ ∀ a : α, ∃ b, IsCompl a b`,
matching Mathlib's `IsCompl` rather than promoting `α` to a `BooleanAlgebra`
typeclass instance (which would require additional structure).

* (⇒): If `nablaHom` is bijective, take `b := nablaHom⁻¹(delta a)`. The image
  in `𝔠L` is `delta a` which is the complement of `nabla a`; by injectivity of
  `nablaHom` and its preservation of `⊓, ⊔, ⊥, ⊤`, the element `b` complements
  `a` in `α`.

* (⇐): If every element has a complement, pick a complement function and
  define `inv : 𝔠L →σ α` via the universal property `lift id compl _ _`. Then
  `inv ∘ nablaHom = id_α` (by `lift_nabla`) and `nablaHom ∘ inv = id_𝔠L` (by
  `lift_unique` applied to both `id` and `nablaHom ∘ inv`, using uniqueness of
  complements in the distributive `𝔠L`).

## References

* Manuell, *Congruence frames of frames and κ-frames*, Lemma 2.59.
-/

universe u

namespace CongruenceFrame

variable {α : Type u} [SigmaFrame α] [DecidableEq α]

/-! ### Forward direction: `nablaHom` bijective ⇒ `α` Boolean -/

/-- If `nablaHom` is bijective, every `a : α` has a complement, namely the
preimage of `delta a` under `nablaHom`. -/
theorem exists_isCompl_of_nablaHom_bijective
    (h : Function.Bijective (nablaHom : α →σ CongruenceFrame α)) (a : α) :
    ∃ b, IsCompl a b := by
  obtain ⟨b, hb⟩ := h.surjective (delta a)
  refine ⟨b, ?_⟩
  refine ⟨disjoint_iff.mpr ?_, codisjoint_iff.mpr ?_⟩
  · -- `a ⊓ b = ⊥`. Apply `nablaHom` (injective): `nabla (a ⊓ b) = nabla a ⊓ nabla b`
    -- `= nabla a ⊓ delta a = ⊥ = nabla ⊥`.
    apply h.injective
    rw [nablaHom_apply, nabla_inf, ← nablaHom_apply b, hb,
        nabla_inf_delta, ← nabla_bot, nablaHom_apply]
  · apply h.injective
    rw [nablaHom_apply, nabla_sup, ← nablaHom_apply b, hb,
        nabla_sup_delta, ← nabla_top, nablaHom_apply]

/-! ### Backward direction: `α` Boolean ⇒ `nablaHom` bijective -/

section Boolean

/-- A choice of complement for each element of `α`. -/
private noncomputable def chosenCompl (hcompl : ∀ a : α, ∃ b, IsCompl a b)
    (a : α) : α := Classical.choose (hcompl a)

private theorem chosenCompl_isCompl (hcompl : ∀ a : α, ∃ b, IsCompl a b)
    (a : α) : IsCompl a (chosenCompl hcompl a) :=
  Classical.choose_spec (hcompl a)

/-- The inverse `𝔠L →σ α` built from chosen complements via the universal
property of `𝔠L`. -/
noncomputable def invHom (hcompl : ∀ a : α, ∃ b, IsCompl a b) :
    CongruenceFrame α →σ α :=
  lift SigmaFrameHom.id (chosenCompl hcompl)
    (fun a => (chosenCompl_isCompl hcompl a).inf_eq_bot)
    (fun a => (chosenCompl_isCompl hcompl a).sup_eq_top)

@[simp] theorem invHom_nabla (hcompl : ∀ a : α, ∃ b, IsCompl a b) (a : α) :
    invHom hcompl (nabla a) = a :=
  lift_nabla _ _ _ _ a

@[simp] theorem invHom_delta (hcompl : ∀ a : α, ∃ b, IsCompl a b) (a : α) :
    invHom hcompl (delta a) = chosenCompl hcompl a :=
  lift_delta _ _ _ _ a

/-- `invHom` is a left inverse of `nablaHom`. -/
theorem invHom_comp_nablaHom (hcompl : ∀ a : α, ∃ b, IsCompl a b) (a : α) :
    invHom hcompl (nablaHom a) = a := invHom_nabla hcompl a

/-- `invHom` is a right inverse of `nablaHom`: `nablaHom ∘ invHom = id`.

Both `id : 𝔠L →σ 𝔠L` and `nablaHom ∘ invHom` send `nabla a ↦ nabla a` and
`delta a ↦ delta a` (the latter via uniqueness of complements in the
distributive `𝔠L`: `nabla (chosenCompl a)` is a complement of `nabla a`, hence
equals `delta a`). By `lift_unique`, the two homs are equal. -/
theorem nablaHom_comp_invHom (hcompl : ∀ a : α, ∃ b, IsCompl a b)
    (q : CongruenceFrame α) :
    nablaHom (invHom hcompl q) = q := by
  -- Show via `lift_unique` that `nablaHom ∘ invHom = SigmaFrameHom.id`.
  have key : (nablaHom : α →σ CongruenceFrame α).comp (invHom hcompl) =
      SigmaFrameHom.id := by
    -- Both equal `lift nablaHom delta (nabla_inf_delta) (nabla_sup_delta)`.
    have hnabla : ∀ a, ((nablaHom : α →σ CongruenceFrame α).comp
        (invHom hcompl)) (nabla a) = nablaHom a := by
      intro a
      change nablaHom (invHom hcompl (nabla a)) = nablaHom a
      rw [invHom_nabla]
    have hdelta : ∀ a, ((nablaHom : α →σ CongruenceFrame α).comp
        (invHom hcompl)) (delta a) = delta a := by
      intro a
      change nablaHom (invHom hcompl (delta a)) = delta a
      rw [invHom_delta]
      -- `nablaHom (chosenCompl a)` is the complement of `nabla a` (since
      -- `chosenCompl a` is the complement of `a` in `α` and `nablaHom`
      -- preserves `⊓, ⊔, ⊥, ⊤`); but so is `delta a`. Distributivity of
      -- `𝔠L` makes complements unique.
      have hc : IsCompl a (chosenCompl hcompl a) := chosenCompl_isCompl hcompl a
      have h1 : IsCompl (nabla a) (nablaHom (chosenCompl hcompl a)) := by
        refine ⟨disjoint_iff.mpr ?_, codisjoint_iff.mpr ?_⟩
        · rw [nablaHom_apply, ← nabla_inf, hc.inf_eq_bot, nabla_bot]
        · rw [nablaHom_apply, ← nabla_sup, hc.sup_eq_top, nabla_top]
      have h2 : IsCompl (nabla a) (delta a) := isCompl_nabla_delta a
      exact h1.right_unique h2
    have hid_nabla : ∀ a, (SigmaFrameHom.id : CongruenceFrame α →σ
        CongruenceFrame α) (nabla a) = nablaHom a := fun _ => rfl
    have hid_delta : ∀ a, (SigmaFrameHom.id : CongruenceFrame α →σ
        CongruenceFrame α) (delta a) = delta a := fun _ => rfl
    rw [lift_unique nablaHom delta (nabla_inf_delta) (nabla_sup_delta) _ hnabla hdelta,
        lift_unique nablaHom delta (nabla_inf_delta) (nabla_sup_delta)
          SigmaFrameHom.id hid_nabla hid_delta]
  exact congrFun (congrArg DFunLike.coe key) q

/-- **Manuell Lemma 2.59** (backward direction): if every element of `α` has a
complement then `nablaHom` is bijective. -/
theorem nablaHom_bijective_of_isCompl (hcompl : ∀ a : α, ∃ b, IsCompl a b) :
    Function.Bijective (nablaHom : α →σ CongruenceFrame α) := by
  refine ⟨fun a₁ a₂ heq => ?_, fun q => ⟨invHom hcompl q, ?_⟩⟩
  · -- Injective: apply invHom.
    have key : ∀ x : α, invHom hcompl (nablaHom x) = x := invHom_nabla hcompl
    have := congrArg (invHom hcompl) heq
    rw [key, key] at this
    exact this
  · exact nablaHom_comp_invHom hcompl q

end Boolean

/-- **Manuell Lemma 2.59.** `nablaHom : α →σ CongruenceFrame α` is bijective
iff every element of `α` has a complement (i.e. `α` is Boolean). -/
theorem nablaHom_bijective_iff :
    Function.Bijective (nablaHom : α →σ CongruenceFrame α) ↔
      ∀ a : α, ∃ b, IsCompl a b :=
  ⟨exists_isCompl_of_nablaHom_bijective, nablaHom_bijective_of_isCompl⟩

end CongruenceFrame
