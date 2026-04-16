/-
Copyright (c) 2026 LocaleLean contributors. All rights reserved.
Released under Apache 2.0 license.
-/
import LocaleLean.SigmaFrame.PresentedRel
import Mathlib.Data.Rat.Encodable
import Mathlib.Algebra.Order.Ring.Unbundled.Rat
import Mathlib.Tactic.Linarith

/-!
# The pointfree frame of reals 𝔏(ℝ)

The **frame of reals** `𝔏ℝ` (Banaschewski–Mulvey, Picado–Pultr §XIV.1.1) is the
σ-frame presented by generators `(p, q) ∈ ℚ × ℚ` — thought of as formal open
intervals — subject to the four canonical relations:

* (R1) `(p, q) ⊓ (r, s) = (max p r, min q s)`
* (R2) `(p, q) ⊔ (r, s) = (p, s)` whenever `p ≤ r < q ≤ s`
* (R3) `(p, q) = ⋁σ { (r, s) | p < r < s < q }` — interpolation
* (R4) `⊤ = ⋁σ { (p, q) | p, q ∈ ℚ }` — intervals exhaust

All pairs `(p, q) ∈ ℚ × ℚ` are generators; when `p ≥ q` the interpolation set in
(R3) is empty and the relation forces `(p, q) = ⊥`.

𝔏(ℝ) is the canonical non-spatial-but-useful locale; its points (σ-frame homs
`𝔏ℝ →σ {⊥, ⊤}`) are Dedekind cuts. No Lean formalization of it exists.

## Main definitions

* `RealGen` — the type `ℚ × ℚ` of formal-interval generators
* `Reals.relation` — the four-relation family as an inductive σ-frame-expression
  relation on `FreeσFrame RealGen`
* `Reals` — 𝔏(ℝ), the σ-frame presented by `RealGen` and `relation`
* `Reals.gen p q` — the generator `(p, q)` as an element of `Reals`

## References

* Banaschewski–Mulvey, *Stone-Čech compactification of locales II*, p. 108.
* Picado–Pultr, *Frames and Locales* §XIV.1.1, pp. 269–270.
-/

universe u

/-- Generators of 𝔏(ℝ): unrestricted pairs `(p, q) ∈ ℚ × ℚ` representing formal
open intervals. When `p ≥ q` the interpolation relation (R3) forces the
corresponding generator to `⊥`, so no subtype restriction is needed. -/
abbrev RealGen : Type := ℚ × ℚ

namespace Reals

/-- Shorthand: the free-σ-frame element corresponding to the formal interval
`(p, q)`. -/
noncomputable def formalInterval (p q : ℚ) : FreeσFrame RealGen :=
  FreeσFrame.unit (p, q)

/-- The four defining relations of the Banaschewski–Mulvey frame of reals. -/
inductive relation : FreeσFrame RealGen → FreeσFrame RealGen → Prop
  /-- (R1) `(p, q) ⊓ (r, s) = (max p r, min q s)`. -/
  | R1 (p q r s : ℚ) :
      relation (formalInterval p q ⊓ formalInterval r s)
               (formalInterval (max p r) (min q s))
  /-- (R2) `(p, q) ⊔ (r, s) = (p, s)` when `p ≤ r < q ≤ s`. -/
  | R2 (p q r s : ℚ) (h₁ : p ≤ r) (h₂ : r < q) (h₃ : q ≤ s) :
      relation (formalInterval p q ⊔ formalInterval r s)
               (formalInterval p s)
  /-- (R3) `(p, q) = ⋁σ { (r, s) | p < r < s < q }`. -/
  | R3 (p q : ℚ) :
      relation (formalInterval p q)
               (SigmaCompleteLattice.σiSup (fun (b : RealGen) =>
                 if p < b.1 ∧ b.1 < b.2 ∧ b.2 < q then FreeσFrame.unit b else ⊥))
  /-- (R4) `⊤ = ⋁σ { (p, q) | p, q ∈ ℚ }`. -/
  | R4 :
      relation ⊤ (SigmaCompleteLattice.σiSup
        (fun (pq : RealGen) => FreeσFrame.unit pq))

end Reals

/-- The pointfree frame of reals — the σ-frame presented by generators
`RealGen` modulo the four Banaschewski–Mulvey relations. -/
def Reals : Type := PresentedRel RealGen Reals.relation

/-- Notation for the frame of reals. -/
scoped[Reals] notation "𝔏ℝ" => Reals

namespace Reals

noncomputable instance : SigmaFrame Reals :=
  inferInstanceAs (SigmaFrame (PresentedRel RealGen relation))

/-- The generator `(p, q)` as an element of `Reals`. -/
noncomputable def gen (p q : ℚ) : Reals := PresentedRel.unit (p, q)

@[simp] theorem gen_eq_unit (p q : ℚ) :
    gen p q = PresentedRel.unit (R := relation) (p, q) := rfl

/-! ### R1: formal meet -/

theorem gen_inf_gen (p q r s : ℚ) :
    gen p q ⊓ gen r s = gen (max p r) (min q s) := by
  change (PresentedRel.quot (formalInterval p q) ⊓
      PresentedRel.quot (formalInterval r s) : Reals) =
    PresentedRel.quot (formalInterval (max p r) (min q s))
  rw [show (PresentedRel.quot (formalInterval p q) ⊓
      PresentedRel.quot (formalInterval r s) : Reals) =
      PresentedRel.quot (formalInterval p q ⊓ formalInterval r s) from rfl]
  exact PresentedRel.quot_eq_of_R (relation.R1 p q r s)

/-- Subset monotonicity: shrinking the interval gives a smaller element.
`(p', q') ⊆ (p, q)` as rational pairs implies `gen p' q' ≤ gen p q` in `Reals`. -/
theorem gen_le_gen {p p' q q' : ℚ} (hp : p ≤ p') (hq : q' ≤ q) :
    gen p' q' ≤ gen p q := by
  have hmeet : gen p q ⊓ gen p' q' = gen p' q' := by
    rw [gen_inf_gen]
    congr 1
    · exact max_eq_right hp
    · exact min_eq_right hq
  exact hmeet.symm.le.trans inf_le_left

/-! ### R2: overlap union -/

theorem gen_sup_gen {p q r s : ℚ} (h₁ : p ≤ r) (h₂ : r < q) (h₃ : q ≤ s) :
    gen p q ⊔ gen r s = gen p s := by
  change (PresentedRel.quot (formalInterval p q) ⊔
      PresentedRel.quot (formalInterval r s) : Reals) =
    PresentedRel.quot (formalInterval p s)
  rw [show (PresentedRel.quot (formalInterval p q) ⊔
      PresentedRel.quot (formalInterval r s) : Reals) =
      PresentedRel.quot (formalInterval p q ⊔ formalInterval r s) from rfl]
  exact PresentedRel.quot_eq_of_R (relation.R2 p q r s h₁ h₂ h₃)

/-! ### R3: interpolation -/

theorem gen_eq_σiSup_interp (p q : ℚ) :
    gen p q = SigmaCompleteLattice.σiSup (fun (b : RealGen) =>
      if p < b.1 ∧ b.1 < b.2 ∧ b.2 < q then PresentedRel.unit (R := relation) b
      else (⊥ : Reals)) := by
  change (PresentedRel.quot (formalInterval p q) : Reals) = _
  have hRHS : (SigmaCompleteLattice.σiSup (fun (b : RealGen) =>
        if p < b.1 ∧ b.1 < b.2 ∧ b.2 < q then PresentedRel.unit (R := relation) b
        else (⊥ : Reals))) =
      PresentedRel.quot
        (SigmaCompleteLattice.σiSup (fun (b : RealGen) =>
          if p < b.1 ∧ b.1 < b.2 ∧ b.2 < q then FreeσFrame.unit b
          else (⊥ : FreeσFrame RealGen))) := by
    change _ = PresentedRel.quotHom (R := relation)
      (SigmaCompleteLattice.σiSup (fun (b : RealGen) =>
        if p < b.1 ∧ b.1 < b.2 ∧ b.2 < q then FreeσFrame.unit b
        else (⊥ : FreeσFrame RealGen)))
    unfold SigmaCompleteLattice.σiSup
    rw [SigmaFrameHomClass.map_σSup]
    congr 1
    ext n
    rcases Encodable.decode (α := RealGen) n with _ | b
    · simp
    · by_cases hb : p < b.1 ∧ b.1 < b.2 ∧ b.2 < q
      · simp [hb]; rfl
      · simp [hb]
  rw [hRHS]
  exact PresentedRel.quot_eq_of_R (relation.R3 p q)

/-! ### R4: intervals exhaust -/

theorem top_eq_σiSup_gen :
    (⊤ : Reals) = SigmaCompleteLattice.σiSup
      (fun (pq : RealGen) => PresentedRel.unit (R := relation) pq) := by
  have hRHS : (SigmaCompleteLattice.σiSup
        (fun (pq : RealGen) => PresentedRel.unit (R := relation) pq) : Reals) =
      PresentedRel.quot
        (SigmaCompleteLattice.σiSup (fun (pq : RealGen) => FreeσFrame.unit pq)) := by
    change _ = PresentedRel.quotHom (R := relation)
        (SigmaCompleteLattice.σiSup (fun (pq : RealGen) => FreeσFrame.unit pq))
    unfold SigmaCompleteLattice.σiSup
    rw [SigmaFrameHomClass.map_σSup]
    congr 1
    ext n
    rcases Encodable.decode (α := RealGen) n with _ | pq
    · simp
    · rfl
  rw [hRHS]
  change (PresentedRel.quot (⊤ : FreeσFrame RealGen) : Reals) = _
  exact PresentedRel.quot_eq_of_R relation.R4

/-! ### Corollary of R3: degenerate pairs are ⊥ -/

/-- When `p ≥ q`, the interpolation set `{(r, s) | p < r < s < q}` is empty, so
`(p, q) = ⊥` in `𝔏ℝ`. -/
theorem gen_eq_bot_of_ge {p q : ℚ} (h : q ≤ p) : gen p q = (⊥ : Reals) := by
  rw [gen_eq_σiSup_interp]
  apply le_antisymm
  · apply SigmaCompleteLattice.σiSup_le
    intro b
    by_cases hb : p < b.1 ∧ b.1 < b.2 ∧ b.2 < q
    · exfalso
      obtain ⟨h1, h2, h3⟩ := hb
      linarith
    · simp [hb]
  · exact bot_le

/-! ### Universal property

A σ-frame hom `𝔏ℝ →σ M` is the same data as a function `f : ℚ × ℚ → M`
whose free-σ-frame lift respects the four relations `R1–R4`. -/

variable {M : Type*} [SigmaFrame M]

/-- Lift a function `f : ℚ × ℚ → M` to a σ-frame hom `𝔏ℝ →σ M`, given it
respects the four B–M relations after extension along `FreeσFrame.lift`. -/
noncomputable def lift (f : RealGen → M)
    (h : ∀ {x y}, relation x y →
      FreeσFrame.lift f x = FreeσFrame.lift f y) :
    Reals →σ M :=
  PresentedRel.lift f h

@[simp] theorem lift_gen (f : RealGen → M)
    (h : ∀ {x y}, relation x y →
      FreeσFrame.lift f x = FreeσFrame.lift f y) (p q : ℚ) :
    lift f h (gen p q) = f (p, q) :=
  PresentedRel.lift_unit f h (p, q)

theorem lift_unique (f : RealGen → M)
    (h : ∀ {x y}, relation x y →
      FreeσFrame.lift f x = FreeσFrame.lift f y)
    (ψ : Reals →σ M) (hψ : ∀ p q, ψ (gen p q) = f (p, q)) :
    ψ = lift f h :=
  PresentedRel.lift_unique f h ψ (fun pq => hψ pq.1 pq.2)

end Reals
