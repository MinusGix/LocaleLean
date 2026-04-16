/-
Copyright (c) 2026 LocaleLean contributors. All rights reserved.
Released under Apache 2.0 license.
-/
import LocaleLean.SigmaIdealFrame
import LocaleLean.Congruence.Spatial

/-!
# Points of a σ-frame (Manuell §1.4)

A *point* of a σ-frame `α` is a σ-frame homomorphism `α →σ Prop`. Following
Manuell §1.4, points correspond bijectively to prime σ-ideals via

  `f ↦ kernel f := {a | ¬ f a}`,    `P ↦ pointOfPrime P := fun a => a ∉ P`.

`Prop` is a complete Boolean algebra (Mathlib), hence an `Order.Frame`, hence
a `SigmaFrame`. So we use `Prop` directly as Manuell's `𝟚`.

The bijection uses propositional extensionality and classical logic, matching
Manuell's classical setup.

## References

* Manuell, *Congruence frames of frames and κ-frames*, §1.4.
-/

universe u

/-- A point of a σ-frame `α` is a σ-frame homomorphism into `Prop` (Manuell's
`𝟚`). -/
abbrev Point (α : Type u) [SigmaFrame α] : Type u := α →σ Prop

namespace Point

variable {α : Type u} [SigmaFrame α]

/-! ### Helper: σSup on `Prop` -/

theorem σSup_prop_iff (s : ℕ → Prop) :
    SigmaCompleteLattice.σSup s ↔ ∃ n, s n := by
  show (⨆ n, s n) ↔ ∃ n, s n
  exact (iSup_Prop_eq).to_iff

theorem σiSup_prop_iff {ι : Type*} [Encodable ι] (s : ι → Prop) :
    SigmaCompleteLattice.σiSup s ↔ ∃ i, s i := by
  unfold SigmaCompleteLattice.σiSup
  rw [σSup_prop_iff]
  constructor
  · rintro ⟨n, hn⟩
    cases h : Encodable.decode (α := ι) n with
    | none => rw [h] at hn; exact hn.elim
    | some i => rw [h] at hn; exact ⟨i, hn⟩
  · rintro ⟨i, hi⟩
    refine ⟨Encodable.encode i, ?_⟩
    rw [Encodable.encodek]; exact hi

/-! ### Kernel of a point as a prime σ-ideal -/

/-- The kernel σ-ideal of a point `f : Point α`: all `a` with `f a = ⊥`. -/
def kernel (f : Point α) : SigmaIdeal α where
  carrier := {a | ¬ f a}
  down_closed := fun _ _ hab hb hfa => hb (f.monotone hab hfa)
  bot_mem := fun (h : f ⊥) => by rw [f.map_bot] at h; exact h
  σSup_mem := fun s hs hf => by
    rw [f.map_σSup, σSup_prop_iff] at hf
    obtain ⟨n, hn⟩ := hf
    exact hs n hn

@[simp] theorem mem_kernel {f : Point α} {a : α} : a ∈ kernel f ↔ ¬ f a := Iff.rfl

theorem kernel_isProper (f : Point α) : (kernel f).IsProper := by
  intro (h : ⊤ ∈ kernel f)
  rw [mem_kernel, f.map_top] at h
  exact h trivial

theorem kernel_isPrime (f : Point α) : (kernel f).IsPrime where
  proper := kernel_isProper f
  mem_or_mem {x y} hxy := by
    rw [mem_kernel] at hxy
    rw [f.map_inf] at hxy
    -- `f x ⊓ f y = f x ∧ f y` in `Prop`.
    classical
    by_contra hcon
    push_neg at hcon
    obtain ⟨hx, hy⟩ := hcon
    rw [mem_kernel, not_not] at hx hy
    exact hxy ⟨hx, hy⟩

end Point

/-- The point of `α` corresponding to a prime σ-ideal `P`. -/
def pointOfPrime {α : Type u} [SigmaFrame α] (P : SigmaIdeal α) (hP : P.IsPrime) :
    Point α where
  toFun a := a ∉ P
  map_inf' a b := by
    -- `(a ⊓ b) ∉ P ↔ a ∉ P ∧ b ∉ P`.
    apply propext
    refine ⟨fun h => ⟨?_, ?_⟩, fun ⟨ha, hb⟩ hab => ?_⟩
    · exact fun hap => h (P.down_closed' inf_le_left hap)
    · exact fun hbp => h (P.down_closed' inf_le_right hbp)
    · rcases hP.mem_or_mem hab with h | h
      · exact ha h
      · exact hb h
  map_top' := propext ⟨fun _ => trivial, fun _ => hP.proper⟩
  map_bot' := propext ⟨fun h => h P.bot_mem, fun h => h.elim⟩
  map_σSup' s := by
    apply propext
    rw [Point.σSup_prop_iff]
    refine ⟨fun h => ?_, ?_⟩
    · -- `σSup s ∉ P ⇒ ∃ n, s n ∉ P`. Contrapose: if all `s n ∈ P` then `σSup s ∈ P`.
      classical
      by_contra hcon
      push_neg at hcon
      exact h (P.σSup_mem' (fun n => hcon n))
    · rintro ⟨n, hn⟩ hsP
      exact hn (P.down_closed' (SigmaCompleteLattice.le_σSup s n) hsP)

@[simp] theorem pointOfPrime_apply {α : Type u} [SigmaFrame α]
    (P : SigmaIdeal α) (hP : P.IsPrime) (a : α) :
    pointOfPrime P hP a ↔ a ∉ P := Iff.rfl

namespace Point

variable {α : Type u} [SigmaFrame α]

/-! ### The bijection points ↔ prime σ-ideals -/

theorem kernel_pointOfPrime (P : SigmaIdeal α) (hP : P.IsPrime) :
    kernel (pointOfPrime P hP) = P := by
  apply SetLike.ext
  intro a
  rw [mem_kernel, pointOfPrime_apply]
  exact not_not

theorem pointOfPrime_kernel (f : Point α) :
    pointOfPrime (kernel f) (kernel_isPrime f) = f := by
  ext a
  rw [pointOfPrime_apply, mem_kernel]
  exact not_not

/-- **Bijection: points of `α` ↔ prime σ-ideals of `α`** (Manuell §1.4). -/
def kernelEquiv : Point α ≃ {P : SigmaIdeal α // P.IsPrime} where
  toFun f := ⟨kernel f, kernel_isPrime f⟩
  invFun P := pointOfPrime P.1 P.2
  left_inv f := pointOfPrime_kernel f
  right_inv P := Subtype.ext (kernel_pointOfPrime P.1 P.2)

end Point
