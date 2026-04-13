/-
Copyright (c) 2026 LocaleLean contributors. All rights reserved.
Released under Apache 2.0 license.
-/
import LocaleLean.Congruence.Thm251

/-!
# Manuell §2.8 — The congruence tower (partial)

We formalize the monomorphism and epimorphism halves of Theorem 2.51 for the
σ-frame generator `∇ : L → 𝔠L`:

* **Lemma 2.47** (`nablaHom_epi`): any two σ-frame homomorphisms out of
  `CongruenceFrame α` agreeing on the `∇`-generators are equal.
* **Lemma 2.49** (`nablaHom_injective`): `nablaHom` is injective as a function.

Proposition 2.56 (naturality under closed quotients), Lemma 2.57 and Corollary
2.58 (kernel-closure formulas) are deferred — they require the quotient
construction `Quotient.Quotient` and a notion of generalised closure on an
arbitrary σ-frame, both of which are mostly in place but need further packaging.
-/

universe u v

open SigmaSublocale

namespace CongruenceFrame

variable {α : Type u} [SigmaFrame α] [DecidableEq α]

/-! ### Lemma 2.49 — `nablaHom` is a monomorphism

In our setting, this is function-level injectivity: if `∇_a = ∇_b` in `𝔠L`,
then `a = b`. The proof pushes the equality through `toSub` into
`(SigmaSublocale α)ᵒᵈ`, reducing to injectivity of `closedSub`, which in turn
follows from evaluating the closed-congruence relation at the pair `(⊥, a)`. -/

/-- `closedSub : α → SigmaSublocale α` is injective. -/
theorem closedSub_injective : Function.Injective (closedSub : α → SigmaSublocale α) := by
  intro a b hab
  -- `⊥ ≡ a [σmod closedSub a]` since `⊥ ⊔ a = a ⊔ a`.
  have ha : (closedSub a).rel ⊥ a := by
    change ⊥ ⊔ a = a ⊔ a; rw [bot_sup_eq, sup_idem]
  rw [hab] at ha
  -- `(closedSub b).rel ⊥ a` unfolds to `⊥ ⊔ b = a ⊔ b`, i.e. `b = a ⊔ b`.
  change ⊥ ⊔ b = a ⊔ b at ha
  rw [bot_sup_eq] at ha
  have hab_le : a ≤ b := by rw [ha]; exact le_sup_left
  -- Symmetric direction.
  have hb : (closedSub b).rel ⊥ b := by
    change ⊥ ⊔ b = b ⊔ b; rw [bot_sup_eq, sup_idem]
  rw [← hab] at hb
  change ⊥ ⊔ a = b ⊔ a at hb
  rw [bot_sup_eq] at hb
  have hba_le : b ≤ a := by rw [hb]; exact le_sup_left
  exact le_antisymm hab_le hba_le

/-- **Manuell Lemma 2.49.** `nabla : α → CongruenceFrame α` is injective. -/
theorem nabla_injective : Function.Injective (nabla (α := α)) := by
  intro a b hab
  apply closedSub_injective
  -- `toSub` evaluated at `nabla a` gives `toDual (closedSub a)`.
  have h := congrArg toSub hab
  rw [toSub_nabla, toSub_nabla] at h
  exact OrderDual.toDual_inj.mp h

/-- `nablaHom` is injective as a function. -/
theorem nablaHom_injective : Function.Injective (nablaHom : α →σ CongruenceFrame α) :=
  nabla_injective

/-! ### Lemma 2.47 — `nabla` is an epimorphism

Any two σ-frame homomorphisms `g, h : 𝔠L →σ M` agreeing on `∇` must agree on
all of `𝔠L`. The argument: `g(Δ_a)` and `h(Δ_a)` are each complements of the
common element `g(∇_a) = h(∇_a)` in the distributive lattice `M`, hence equal
(`IsCompl.right_unique`). Both homs are then the unique `lift` associated to the
shared data. -/

variable {M : Type v} [SigmaFrame M]

/-- For any σ-frame hom `g : 𝔠L →σ M`, `g (∇_a)` and `g (Δ_a)` are complements. -/
theorem isCompl_map_nabla_map_delta (g : CongruenceFrame α →σ M) (a : α) :
    IsCompl (g (nabla a)) (g (delta a)) :=
  IsCompl.of_eq
    (by rw [← g.map_inf, nabla_inf_delta, g.map_bot])
    (by rw [← g.map_sup, nabla_sup_delta, g.map_top])

/-- Agreement on `∇` forces agreement on `Δ` (by uniqueness of complements). -/
theorem map_delta_eq_of_map_nabla_eq
    (g h : CongruenceFrame α →σ M)
    (hnabla : ∀ a, g (nabla a) = h (nabla a)) (a : α) :
    g (delta a) = h (delta a) := by
  have hg := isCompl_map_nabla_map_delta g a
  have hh := isCompl_map_nabla_map_delta h a
  rw [hnabla a] at hg
  exact hg.right_unique hh

/-- **Manuell Lemma 2.47.** `nabla` is an epimorphism: two σ-frame homs out of
`CongruenceFrame α` agreeing on all `∇_a` are equal. -/
theorem nabla_epi (g h : CongruenceFrame α →σ M)
    (hnabla : ∀ a, g (nabla a) = h (nabla a)) : g = h := by
  let φ : α →σ M := h.comp nablaHom
  let ψ : α → M := fun a => h (delta a)
  have hinf : ∀ a, φ a ⊓ ψ a = ⊥ := fun a =>
    (isCompl_map_nabla_map_delta h a).inf_eq_bot
  have hsup : ∀ a, φ a ⊔ ψ a = ⊤ := fun a =>
    (isCompl_map_nabla_map_delta h a).sup_eq_top
  have hdelta := map_delta_eq_of_map_nabla_eq g h hnabla
  have hg : g = lift φ ψ hinf hsup := by
    refine lift_unique φ ψ hinf hsup g ?_ ?_
    · intro a; change g (nabla a) = h (nabla a); exact hnabla a
    · intro a; change g (delta a) = h (delta a); exact hdelta a
  have hh : h = lift φ ψ hinf hsup :=
    lift_unique φ ψ hinf hsup h (fun _ => rfl) (fun _ => rfl)
  rw [hg, hh]

end CongruenceFrame
