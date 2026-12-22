/-
Copyright (c) 2026 LocaleLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LocaleLean contributors
-/
import LocaleLean.SigmaFrameHom

/-! # The opens of a point

The opens of the one-point space are the propositions. Lean finds a σ-frame
structure on `Prop` through Mathlib's Boolean algebra on `Prop`, which uses
excluded middle. `Truth` is a copy of `Prop` with the structure given directly.
-/

namespace Constructive

/-- Propositions, as the opens of a point. -/
def Truth : Type := Prop

namespace Truth

instance : PartialOrder Truth where
  le p q := p → q
  le_refl _ h := h
  le_trans _ _ _ f g h := g (f h)
  le_antisymm _ _ f g := propext ⟨f, g⟩

instance : SigmaFrame Truth where
  sup p q := p ∨ q
  le_sup_left _ _ := Or.inl
  le_sup_right _ _ := Or.inr
  sup_le _ _ _ f g h := h.elim f g
  inf p q := p ∧ q
  inf_le_left _ _ := And.left
  inf_le_right _ _ := And.right
  le_inf _ _ _ f g h := ⟨f h, g h⟩
  top := True
  le_top _ _ := trivial
  bot := False
  bot_le _ := False.elim
  σSup s := ∃ n, s n
  le_σSup _ n h := ⟨n, h⟩
  σSup_le _ _ f h := h.elim f
  inf_σSup_le _ _ h := h.2.elim fun n k => ⟨n, h.1, k⟩

theorem eq_top {p : Truth} (h : p) : p = ⊤ := propext ⟨fun _ => trivial, fun _ => h⟩

theorem of_eq_top {p : Truth} (h : p = ⊤) : p := Eq.mpr h trivial

theorem eq_bot {p : Truth} (h : ¬ p) : p = ⊥ := propext ⟨h, False.elim⟩

theorem not_of_eq_bot {p : Truth} (h : p = ⊥) : ¬ p := fun k => Eq.mp h k

end Truth

/-- A point of a σ-frame, as the test of which opens contain it. This is
`Point` with a structure on the truth values that does not use choice. -/
abbrev PointOf (X : Type*) [SigmaFrame X] := X →σ Truth

end Constructive
