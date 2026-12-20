/-
Copyright (c) 2026 LocaleLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LocaleLean contributors
-/
import LocaleLean.Integration.NullCriterion
import LocaleLean.Measure.ApproximateComplements
import LocaleLean.SigmaSublocale.KernelPresentation

/-! # Null differences of comparable opens

Even for nonfitted σ-frames, complemented nulls determine the largest
congruence identifying only tests with null symmetric difference.
It preserves the law. Faithfulness on comparable finite opens of the
quotient is weaker than additivity of the ordinary outer price.
-/

namespace SigmaValuation
open SigmaSublocale Order SigmaCompleteLattice
open scoped ENNReal
variable {X : Type*} [SigmaFrame X] (μ : SigmaValuation X)

/-- Equality of price on nested finite opens kills the difference. -/
def NullDifferences : Prop :=
  ∀ a b : X, a ≤ b → μ b ≠ ⊤ → μ a = μ b → μ.outerSub (openSub b ⊓ closedSub a) = 0

theorem ApproximateComplements.nullDifferences {μ : SigmaValuation X}
    (h : μ.ApproximateComplements) : μ.NullDifferences := by
  intro a b le fin eq
  have d : Disjoint (openSub a) (openSub b ⊓ closedSub a) :=
    (openSub_isCompl_closedSub a).disjoint.mono_right inf_le_right
  have add := (μ.approximate_iff_additive.mp h) _ _ d
  rw [sup_inf_left,sup_eq_right.mpr (openSub_mono le),openSub_sup_closedSub,inf_top_eq,
    μ.outerSub_openSub,μ.outerSub_openSub,eq] at add
  exact (ENNReal.add_right_inj fin).mp (add.symm.trans (add_zero _).symm)

theorem nullDifferences_of_fitted (fit : IsFitted X) : μ.NullDifferences :=
  (μ.approximate_of_fitted fit).nullDifferences

theorem nullDifferences_of_faithful (faith : Random.IsFaithful μ) : μ.NullDifferences := by
  intro a b le _ eq
  rw [faith a b le eq,openSub_inf_closedSub_eq_bot,μ.outerSub_bot]

/-- Disjointness from the null core recognizes every complemented null.
The dual Lindelöf argument only needs countable closure. -/
theorem null_complemented_iff {v k : SigmaSublocale X} (c : IsCompl v k) :
    k ∈ μ.nullPieces ↔ μ.nullCore ≤ v := by
  refine ⟨fun z => (μ.le_nullCore_iff _).mp le_rfl v k c z,fun le => ?_⟩
  let S := {x | ∃ y, IsCompl x y ∧ y ∈ μ.nullPieces}
  have lind := Frame.IsLindelofElem.of_isCompl_of_isLindelof c.dual
    isLindelof_sigmaSublocale_dual
  obtain ⟨T,sub,ct,h⟩ := lind (show Set (SigmaSublocale X)ᵒᵈ from S) le
  let U : Set (SigmaSublocale X) := T
  choose d comp z using fun x : U => (show x.val ∈ S from sub x.property)
  let K := SupSet.sSup (Set.range d)
  have : Countable U := (show U.Countable from ct).to_subtype
  have zero : K ∈ μ.nullPieces :=
    μ.nullPieces_closed _ (by rintro _ ⟨i,rfl⟩; exact z i) (Set.countable_range _)
  have top : K ⊔ InfSet.sInf U = ⊤ := by
    rw [SigmaSublocale.sup_sInf]
    apply top_unique
    apply _root_.le_sInf
    rintro _ ⟨x,hx,rfl⟩
    exact (comp ⟨x,hx⟩).symm.sup_eq_top.ge.trans
      (sup_le_sup_right (_root_.le_sSup (Set.mem_range_self _)) _)
  exact μ.nullPieces_lower (c.symm.left_le_iff.mpr (codisjoint_iff.mpr
    (top_unique (top.ge.trans (sup_le_sup le_rfl (show InfSet.sInf U ≤ v from h)))))) zero

/-- Testing a congruence inequality with one locally closed difference. -/
theorem diff_iff (a b : X) :
    μ.outerSub (openSub b ⊓ closedSub a) = 0 ↔ μ.nullCore ⊓ openSub b ≤ openSub a := by
  have c := (closedSub_isCompl_openSub b).sup_inf (openSub_isCompl_closedSub a)
  rw [← (openSub_isCompl_closedSub b).le_sup_right_iff_inf_left_le,sup_comm]
  exact μ.null_complemented_iff c

theorem nullCore_rel (a b : X) :
    μ.nullCore.rel a b ↔ μ.outerSub (openSub b ⊓ closedSub a) = 0 ∧
      μ.outerSub (openSub a ⊓ closedSub b) = 0 := by
  rw [rel_iff_restrictions,μ.diff_iff,μ.diff_iff]
  exact ⟨fun e => ⟨e.ge.trans inf_le_right,e.le.trans inf_le_right⟩,fun h =>
    le_antisymm (le_inf inf_le_left h.2) (le_inf inf_le_left h.1)⟩

/-- Zero outer price of a difference always implies the price inequality. -/
theorem le_of_diff_zero {a b : X} (z : μ.outerSub (openSub b ⊓ closedSub a) = 0) :
    μ b ≤ μ a := by
  apply tsub_eq_zero_iff_le.mp
  apply le_zero_iff.mp
  apply le_trans _ z.le
  refine _root_.le_iInf₂ fun u sub => ?_
  have ub : b ≤ a ⊔ u := openSub_le_openSub_iff.mp (by
    rw [openSub_sup,sup_comm]
    exact (closedSub_isCompl_openSub a).le_sup_right_iff_inf_left_le.mpr sub)
  exact tsub_le_iff_left.mpr ((μ.mono ub).trans (μ.map_sup _ _))

theorem nullCore_preserves (a b : X) (e : μ.nullCore.rel a b) : μ a = μ b :=
  let h := (μ.nullCore_rel a b).mp e
  le_antisymm (μ.le_of_diff_zero h.2) (μ.le_of_diff_zero h.1)

noncomputable def coreLaw : SigmaValuation μ.nullCore.Quotient :=
  μ.descend μ.nullCore μ.nullCore_preserves

/-- Exact interpretation of the hypothesis on the canonical quotient. -/
theorem nullDifferences_iff :
    μ.NullDifferences ↔ ∀ a b, a ≤ b → μ.coreLaw b ≠ ⊤ →
      μ.coreLaw a = μ.coreLaw b → a = b := by
  constructor
  · intro h x y
    refine _root_.Quotient.inductionOn₂ x y ?_
    intro a b sub fin eq
    change μ b ≠ ⊤ at fin
    change μ a = μ b at eq
    have part := μ.nullCore_preserves _ _ (Quotient.mk_le_mk.mp sub)
    apply le_antisymm sub
    apply Quotient.mk_le_mk.mpr
    have d := (μ.diff_iff (a ⊓ b) b).mp (h _ _ inf_le_right fin (part.trans eq))
    rw [rel_iff_restrictions,inf_comm b a]
    exact le_antisymm (inf_le_inf_left _ (openSub_mono inf_le_right)) (le_inf inf_le_left d)
  intro h a b le fin eq
  have e := h (SigmaSublocale.Quotient.mk μ.nullCore a) (SigmaSublocale.Quotient.mk μ.nullCore b)
    ((Quotient.mkHom μ.nullCore).monotone le) fin eq
  exact ((μ.nullCore_rel a b).mp (Quotient.mk_eq_mk.mp e)).1

theorem nullDifferences_iff_faithful [μ.IsFiniteValuation] :
    μ.NullDifferences ↔ Random.IsFaithful μ.coreLaw := by
  rw [μ.nullDifferences_iff]
  have : μ.coreLaw.IsFiniteValuation := ⟨μ.measure_ne_top ⊤⟩
  exact ⟨fun h a b le => h a b le (μ.coreLaw.measure_ne_top _),fun h a b le _ => h a b le⟩

end SigmaValuation
