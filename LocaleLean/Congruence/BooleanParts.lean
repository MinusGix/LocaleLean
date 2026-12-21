/-
Copyright (c) 2026 LocaleLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LocaleLean contributors
-/
import LocaleLean.Congruence.Selection
import LocaleLean.Congruence.Frame
import LocaleLean.SigmaFrame.Quotient

/-! # Boolean sublocales and clear congruences

Booleanity here refers to the opens of the sublocale itself. It differs
from being complemented as an element of the ambient sublocale lattice.
-/

namespace SigmaSublocale
variable {X : Type*} [SigmaFrame X]

/-- Every observable restricted to Y has a complement on Y. -/
def IsBoolean (Y : SigmaSublocale X) : Prop :=
  ∀ a : X, ∃ b, Y.rel ⊥ (a ⊓ b) ∧ Y.rel ⊤ (a ⊔ b)

theorem IsBoolean.iff_quotient (Y : SigmaSublocale X) :
    IsBoolean Y ↔ ComplementedLattice Y.Quotient := by
  let π := Quotient.mkHom Y
  constructor
  · intro h
    constructor
    intro a
    induction a using Quotient.inductionOn
    rename_i x
    obtain ⟨b, disj, cov⟩ := h x
    change ∃ z, IsCompl (π x) z
    refine ⟨π b, IsCompl.of_eq ?_ ?_⟩
    · rw [← π.map_inf, ← π.map_bot]
      exact (Quotient.mk_eq_mk.mpr disj).symm
    rw [← π.map_sup, ← π.map_top]
    exact (Quotient.mk_eq_mk.mpr cov).symm
  intro h a
  obtain ⟨z, hz⟩ := h.exists_isCompl (π a)
  induction z using Quotient.inductionOn
  rename_i b
  change IsCompl (π a) (π b) at hz
  refine ⟨b, Quotient.mk_eq_mk.mp ?_, Quotient.mk_eq_mk.mp ?_⟩
  · change π ⊥ = π (a ⊓ b)
    rw [π.map_inf, π.map_bot, hz.inf_eq_bot]
  change π ⊤ = π (a ⊔ b)
  rw [π.map_sup, π.map_top, hz.sup_eq_top]

theorem IsBoolean.mono {Y Z : SigmaSublocale X} (h : IsBoolean Z) (le : Y ≤ Z) :
    IsBoolean Y := by
  intro a
  obtain ⟨b, zero, one⟩ := h a
  exact ⟨b, le _ _ zero, le _ _ one⟩

theorem isBoolean_of_complemented (hc : ComplementedLattice X) (Y : SigmaSublocale X) :
    IsBoolean Y := by
  intro a
  obtain ⟨b, h⟩ := hc.exists_isCompl a
  exact ⟨b, by rw [h.inf_eq_bot]; exact Y.refl _, by rw [h.sup_eq_top]; exact Y.refl _⟩

theorem isBoolean_clear (principal : SigmaFrame.HasPrincipalIdeals X) (u : X) :
    IsBoolean (clearCongr (SigmaIdeal.principal u)) := by
  intro a
  obtain ⟨b, hb⟩ := principal.implication a u
  refine ⟨b, (clearCongr_rel_bot _ _).mpr ?_, clear_complement hb⟩
  exact (inf_comm _ _).le.trans ((hb b).mp le_rfl)

/-- Boolean sublocales are clear, including when their zero ideal is
not known to be principal. -/
theorem IsBoolean.eq_clear {Y : SigmaSublocale X} (h : IsBoolean Y)
    {I : SigmaIdeal X} (zero : ∀ a, Y.rel ⊥ a ↔ a ∈ I) : Y = clearCongr I := by
  have test {a b : X} (e : (clearCongr I).rel a b) : Y.rel a (a ⊓ b) := by
    obtain ⟨c, hc, cov⟩ := h b
    have kill := (zero _).mpr ((e c).mpr ((zero _).mp hc))
    have ha : Y.rel a (a ⊓ b ⊔ a ⊓ c) := by
      simpa only [inf_top_eq, inf_sup_left] using Y.inf_congr (Y.refl a) cov
    exact Y.trans ha (Y.symm (by
      simpa only [sup_bot_eq] using Y.sup_congr (Y.refl (a ⊓ b)) kill))
  apply le_antisymm
  · intro a b e
    exact Y.trans (test e) (Y.symm (by rw [inf_comm]; exact test ((clearCongr I).symm e)))
  apply clearCongr_le_of_meet_iff
  intro a b e x
  rw [← zero, ← zero]
  have ex := Y.inf_congr e (Y.refl x)
  exact ⟨fun ha => Y.trans ha ex, fun hb => Y.trans hb (Y.symm ex)⟩

/-- In the principal case the Boolean sublocales are precisely the clear generators. -/
theorem isBoolean_iff_clear (principal : SigmaFrame.HasPrincipalIdeals X) (Y : SigmaSublocale X) :
    IsBoolean Y ↔ ∃ u, Y = clearCongr (SigmaIdeal.principal u) := by
  constructor
  · intro h
    obtain ⟨v, zero⟩ := greatest_zero principal Y
    exact ⟨v, h.eq_clear (I := SigmaIdeal.principal v) zero⟩
  rintro ⟨v, rfl⟩
  exact isBoolean_clear principal v

theorem closed_zero (v a : X) : (closedSub v).rel ⊥ a ↔ a ≤ v := by
  change ⊥ ⊔ v = a ⊔ v ↔ _
  rw [bot_sup_eq, eq_comm, sup_eq_right]

theorem closed_eq_bot_iff (v : X) : closedSub v = ⊥ ↔ v = ⊤ := by
  refine ⟨fun h => top_unique ((closed_zero v ⊤).mp (by rw [h]; trivial)), ?_⟩
  rintro rfl
  exact bot_unique fun a b _ => show a ⊔ ⊤ = b ⊔ ⊤ by simp

theorem closed_isBoolean_iff (principal : SigmaFrame.HasPrincipalIdeals X) (v : X) :
    IsBoolean (closedSub v) ↔ closedSub v = clearCongr (SigmaIdeal.principal v) :=
  ⟨fun h => h.eq_clear (I := SigmaIdeal.principal v) (closed_zero v),
    fun h => h.symm ▸ isBoolean_clear principal v⟩

/-- Every part of a closed Boolean sublocale is closed in the ambient space. -/
theorem closed_of_le_closed_boolean (principal : SigmaFrame.HasPrincipalIdeals X)
    {Y : SigmaSublocale X} {v : X} (bool : IsBoolean (closedSub v)) (le : Y ≤ closedSub v) :
    ∃ w, Y = closedSub w := by
  obtain ⟨w, zero⟩ := greatest_zero principal Y
  have vw := (zero v).mp (le _ _ ((closed_zero v v).mpr le_rfl))
  have hw := bool.mono (closedSub_anti vw)
  exact ⟨w, ((bool.mono le).eq_clear (I := SigmaIdeal.principal w) zero).trans
    ((closed_isBoolean_iff principal w).mp hw).symm⟩

theorem closed_of_boolean_base (principal : SigmaFrame.HasPrincipalIdeals X)
    (hc : ComplementedLattice X) (Y : SigmaSublocale X) : ∃ w, Y = closedSub w :=
  closed_of_le_closed_boolean principal (v := ⊥) (isBoolean_of_complemented hc _)
    (by rw [closedSub_bot]; exact le_top)

end SigmaSublocale
