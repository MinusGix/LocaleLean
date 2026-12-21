/-
Copyright (c) 2026 LocaleLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LocaleLean contributors
-/
import LocaleLean.Integration.NullDetection
import LocaleLean.Measure.LawTransport

/-! # Which regions support a faithful finite law?

For a faithful fitted finite space, the answer uses only its lattice of
regions. No nonempty relatively complemented part may be rare in the
ambient lattice. When this holds, the original restriction is faithful.
-/

namespace Order
variable {L : Type*} [CompleteLattice L]

/-- Rarity of a relative summand is tested in the whole lattice. -/
def NoRareFactor (a : L) : Prop :=
  ∀ b : Set.Iic a, IsComplemented b → IsRare b.val → b = ⊥

theorem noRareFactor_of_complemented {M : Type*} [Coframe M] {a : M} (h : IsComplemented a) :
    NoRareFactor a := by
  obtain ⟨x, c⟩ := h
  rintro b ⟨d, k⟩ rare
  have sup : b.val ⊔ d.val = a := congrArg Subtype.val k.sup_eq_top
  have inf : b.val ⊓ d.val = ⊥ := congrArg Subtype.val k.inf_eq_bot
  have full : d.val ⊔ x = ⊤ :=
    top_unique (rare _ (by rw [← sup_assoc, sup, c.sup_eq_top]))
  apply Subtype.ext
  change b.val = ⊥
  calc
    b.val = b.val ⊓ (d.val ⊔ x) := by rw [full, inf_top_eq]
    _ = ⊥ := by rw [inf_sup_left, inf, (c.disjoint.mono_left b.property).eq_bot, bot_sup_eq]

end Order

namespace Random
open SigmaSublocale SigmaValuation LocaleLean.Integration Order
variable {X : Type*} [SigmaFrame X] (μ : SigmaValuation X) [IsFiniteValuation μ]
  (fit : IsFitted X) (Y : SigmaSublocale X)

omit [IsFiniteValuation μ] in
/-- The internal outer extension agrees on the entire interval. -/
theorem onSublocale_outer (B : SigmaSublocale Y.Quotient) :
    (onSublocale μ fit Y).outerSub B = μ.outerSub (comap Y B) := by
  refine le_antisymm (_root_.le_iInf₂ fun u sub => ?_) ?_
  · exact ((onSublocale μ fit Y).outerSub_le_of_le ((comap_le_open _ _ _).mp sub)).trans
      ((μ.outerSub_mono (inf_le_left : openSub u ⊓ Y ≤ openSub u)).trans
        (μ.outerSub_openSub u).le)
  apply _root_.le_iInf₂
  intro v
  induction v using SigmaSublocale.Quotient.inductionOn
  rename_i u
  intro le
  exact μ.outerSub_mono (le_inf ((comap_le_open Y B u).mpr le) (comap_le _ _))

include fit in
/-- Faithfulness can be tested just on complemented sublocales. -/
theorem faithful_iff_complemented :
    IsFaithful μ ↔ ∀ B, IsComplemented B → μ.outerSub B = 0 → B = ⊥ := by
  refine ⟨fun h B comp null => (null_iff_no_complemented μ fit h B).mp null B le_rfl comp,
    fun h => (ran_eq_top_iff μ fit).mp ?_⟩
  apply top_unique
  apply fit
  intro u sub
  have full := (ran_le_openSub_iff μ fit _).mp sub
  have z : μ.outerSub (closedSub u) = 0 := by
    rw [μ.outerSub_closedSub fit, full, tsub_self]
  rw [(closed_eq_bot_iff u).mp (h _ ⟨_, closedSub_isCompl_openSub _⟩ z), openSub_top]

/-- A law on any sublocale can be pushed to the base without changing
the mass of any internal region. -/
theorem map_quotient_outer (ν : SigmaValuation Y.Quotient) (B : SigmaSublocale Y.Quotient) :
    (ν.map (SigmaSublocale.Quotient.mkHom Y)).outerSub (comap Y B) = ν.outerSub B := by
  let π := SigmaSublocale.Quotient.mkHom Y
  have good : ∀ a b, Y.rel a b → ν.map π a = ν.map π b :=
    fun _ _ h => congrArg ν (SigmaSublocale.Quotient.mk_eq_mk.mpr h)
  have eq : (ν.map π).descend Y good = ν := by
    ext u
    induction u using SigmaSublocale.Quotient.inductionOn
    rfl
  rw [← (ν.map π).outerSub_descend Y good B, eq]

variable (faith : IsFaithful μ)
include faith

theorem onSublocale_faithful_iff :
    IsFaithful (onSublocale μ fit Y) ↔ NoRareFactor Y := by
  rw [faithful_iff_complemented _ (Conditioning.fitted_quotient fit Y)]
  constructor
  · rintro h b ⟨d, hd⟩
    obtain ⟨B, rfl⟩ := (comapOrderIso Y).surjective b
    obtain ⟨D, rfl⟩ := (comapOrderIso Y).surjective d
    intro rare
    have z := (null_iff_rare μ fit faith (comap Y B)).mpr rare
    rw [h B ⟨_, (OrderIso.isCompl_iff _).mpr hd⟩ ((onSublocale_outer μ fit Y B).trans z),
      OrderIso.map_bot]
  rintro h B ⟨D, hd⟩ null
  have z := (null_iff_rare μ fit faith (comap Y B)).mp
    ((onSublocale_outer μ fit Y B).symm.trans null)
  exact (comapOrderIso Y).injective ((h _ ⟨_, (OrderIso.isCompl_iff _).mp hd⟩ z).trans
    (comapOrderIso Y).map_bot.symm)

include fit in
theorem faithful_exists_iff :
    (∃ ν : SigmaValuation Y.Quotient, ν.IsFiniteValuation ∧ IsFaithful ν) ↔ NoRareFactor Y := by
  refine ⟨?_, fun h => ⟨_, inferInstance, (onSublocale_faithful_iff μ fit Y faith).mpr h⟩⟩
  rintro ⟨ν, fin, hv⟩
  have fy := Conditioning.fitted_quotient fit Y
  apply (onSublocale_faithful_iff μ fit Y faith).mp
  apply (faithful_iff_complemented _ fy).mpr
  intro B comp null
  let π := SigmaSublocale.Quotient.mkHom Y
  have : IsFiniteValuation (ν.map π) := ⟨ν.measure_ne_top ⊤⟩
  exact (faithful_iff_complemented ν fy).mp hv B comp
    ((map_quotient_outer Y ν B).symm.trans (null_of_faithful μ fit (ν.map π) faith
      ((onSublocale_outer μ fit Y B).symm.trans null)))

theorem onSublocale_faithful (comp : IsComplemented Y) :
    IsFaithful (onSublocale μ fit Y) :=
  (onSublocale_faithful_iff μ fit Y faith).mpr (noRareFactor_of_complemented comp)

include fit in
theorem positive_of_noRareFactor (ne : Y ≠ ⊥) (h : NoRareFactor Y) :
    μ.outerSub Y ≠ 0 := by
  intro null
  have eq := h ⊤ ⟨⊥, isCompl_top_bot⟩ ((null_iff_rare μ fit faith Y).mp null)
  exact ne (congrArg Subtype.val eq)

theorem conditional_faithful (ne : Y ≠ ⊥) (h : NoRareFactor Y) :
    IsFaithful (conditional μ fit Y) := by
  intro U V le eq
  apply (onSublocale_faithful_iff μ fit Y faith).mpr h U V le
  have fin := ne_top_of_le_ne_top (μ.measure_ne_top _) (μ.outerSub_le_top Y)
  exact (ENNReal.mul_left_inj (ENNReal.inv_ne_zero.mpr fin)
    (ENNReal.inv_ne_top.mpr (positive_of_noRareFactor μ fit Y faith ne h))).mp eq

end Random
