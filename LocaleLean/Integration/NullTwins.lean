/-
Copyright (c) 2026 LocaleLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LocaleLean contributors
-/
import LocaleLean.Integration.AlmostCoin
import LocaleLean.Integration.NullSymmetry
import LocaleLean.PullbackSublocale

/-! # Two null-generated probability spaces with the same null order

Start with the almost-open fair-coin space. Keep its entire random part
but retain ordinary points only on the first-heads half. Prefixing a head
matches the null-open factors, and the random factors agree identically.
The full lattices are distinguished by whether the join of the atoms is top.
-/

namespace CantorSpace.AlmostCoin
open MeasureTheory SigmaSublocale LocaleLean.Integration AlmostOpen Random
open scoped ENNReal
noncomputable section

def heads : Tests := incl cantorMeasure (cylinder {0} (fun _ => true)).elt
abbrev H := openSub heads
abbrev Y := R ⊔ H

theorem heads_iff (x : Stream) : x ∈ heads.val ↔ x 0 = true := by
  change x ∈ (cylinder {0} (fun _ => true)).elt ↔ _
  simp

theorem heads_mass : price heads = (2 : ℝ≥0∞)⁻¹ := by
  rw [heads, mass_incl, cylinder_probability, Finset.card_singleton, pow_one]

theorem proper : ¬ Y ≤ H := by
  intro le
  have h := (ran_le_openSub_iff price fit heads).mp (le_sup_left.trans le)
  rw [heads_mass, total] at h
  norm_num at h

theorem respects (a b : Tests) (e : Y.rel a b) : price a = price b :=
  measure_eq_of_ran_rel price fit ((show R ≤ Y from le_sup_left) _ _ e)

abbrev second := price.descend Y respects

theorem second_fitted : IsFitted Y.Quotient := Conditioning.fitted_quotient fit Y
theorem second_total : second ⊤ = 1 := total
theorem second_detects : second.NullDetects := detects.descend Y respects

theorem second_generated (A : SigmaSublocale Y.Quotient) :
    SupSet.sSup {N | second.outerSub N = 0 ∧ N ≤ A} = A :=
  second_detects.join second_fitted A

/-- Atoms of the second lattice have to lie inside the retained half. -/
theorem atom_below_heads (A : Set.Iic Y) (atom : IsAtom A) : A.val ≤ H := by
  have atA := atom.of_isAtom_coe_Iic
  have dis : A.val ⊓ R = ⊥ := by
    refine (atA.le_iff.mp inf_le_left).resolve_right fun eq => ?_
    have le : A.val ≤ R := eq.ge.trans inf_le_right
    exact no_atom_of_coin_map reports _ (((comapOrderIso R).symm.isAtom_iff _).mpr (atA.Iic le))
  have eq := inf_eq_left.mpr (show A.val ≤ R ⊔ H from A.property)
  rw [inf_sup_left, dis, bot_sup_eq] at eq
  exact eq.ge.trans inf_le_right

/-- No order isomorphism of the ambient lattices exists, even if nothing
is required of it on the null suborders. -/
theorem different_lattices : ¬ Nonempty (Region ≃o SigmaSublocale Y.Quotient) := by
  rintro ⟨e⟩
  let g := e.trans (comapOrderIso Y)
  let h : Set.Iic Y := ⟨H, show H ≤ Y from le_sup_right⟩
  have le : ⊤ ≤ g.symm h := by
    rw [← point_join cantorMeasure]
    apply _root_.sSup_le
    rintro _ ⟨x, rfl⟩
    exact (g.le_symm_apply).mpr
      (atom_below_heads _ ((g.isAtom_iff _).mpr (Point.kernel_atom _)))
  rw [g.le_symm_apply, g.map_top] at le
  exact proper le

namespace Prefix

def tail : ContinuousMap Stream Stream :=
  ⟨fun x i => x (i + 1), continuous_pi fun i => continuous_apply (i + 1)⟩

def add : ContinuousMap Stream Stream :=
  ⟨fun x i => if i = 0 then true else x (i - 1), continuous_pi fun i => by
    cases i
    · exact continuous_const
    exact continuous_apply _⟩

theorem tail_add (x : Stream) : tail (add x) = x := by
  funext i
  simp [tail, add]

theorem add_tail {x : Stream} (h : x 0 = true) : add (tail x) = x := by
  funext i
  cases i <;> simp [tail, add, h]

theorem tail_measure : cantorMeasure.map tail = cantorMeasure := by
  apply Measure.eq_infinitePi
  intro s t ht
  have eq : tail ⁻¹' Set.pi (s : Set ℕ) t =
      Set.pi (↑(s.image Nat.succ) : Set ℕ) (fun i => t (i - 1)) := by
    ext x
    simp [Set.pi, tail]
  rw [Measure.map_apply tail.continuous.measurable (.pi s.countable_toSet fun i _ => ht i),
    eq, cantorMeasure, Measure.infinitePi_pi _ (fun i _ => ht _),
    Finset.prod_image Nat.succ_injective.injOn]
  simp

theorem tail_null (s : Set Stream) (ms : MeasurableSet s) (hz : cantorMeasure s = 0) :
    cantorMeasure (tail ⁻¹' s) = 0 := by
  rw [← Measure.map_apply tail.continuous.measurable ms, tail_measure, hz]

open NullPieces.Toggle in
theorem add_null (s : Set Stream) (ms : MeasurableSet s) (hz : cantorMeasure s = 0) :
    cantorMeasure (add ⁻¹' s) = 0 := by
  have flip : cantorMeasure (bits {0} ⁻¹' s) = 0 := by
    rw [← Measure.map_apply (bits {0}).continuous.measurable ms, bits_measure, hz]
  rw [← tail_measure, Measure.map_apply tail.continuous.measurable
    (ms.preimage add.continuous.measurable)]
  refine measure_mono_null ?_ (measure_union_null hz flip)
  intro x (h : add (tail x) ∈ s)
  cases hx : x 0
  · have eq : add (tail x) = bits {0} x := by
      funext i
      cases i <;> simp [bits_apply, add, tail, hx]
    exact Or.inr (eq ▸ h : bits {0} x ∈ s)
  exact Or.inl (add_tail hx ▸ h : x ∈ s)

def a : Tests →σ Tests := preimage cantorMeasure add add_null
def t : Tests →σ Tests := preimage cantorMeasure tail tail_null

theorem at_id (U : Tests) : a (t U) = U := by
  apply Subtype.ext
  ext x
  change tail (add x) ∈ U.val ↔ _
  rw [tail_add]

theorem ta_id (U : Tests) : (t (a U)) ⊓ heads = U ⊓ heads := by
  apply Subtype.ext
  ext x
  change add (tail x) ∈ U.val ∧ x ∈ heads.val ↔ x ∈ U.val ∧ x ∈ heads.val
  by_cases hx : x ∈ heads.val
  · rw [add_tail ((heads_iff x).mp hx)]
  simp [hx]

theorem a_heads : a heads = ⊤ := by
  apply Subtype.ext
  ext x
  change add x ∈ heads.val ↔ True
  rw [heads_iff]
  simp [add]

theorem direct_a_le (Z : Region) : directImage a Z ≤ H := by
  rw [H, directImage_le_open_iff, a_heads, openSub_top]
  exact le_top

theorem inverse_t (Z : Region) : directImage t (directImage a Z) = Z := by
  apply SigmaSublocale.ext
  intro U V
  change Z.rel (a (t U)) (a (t V)) ↔ _
  rw [at_id, at_id]

theorem inverse_a {Z : Region} (le : Z ≤ H) : directImage a (directImage t Z) = Z := by
  have same (U : Tests) : Z.rel (t (a U)) U := le _ _ (ta_id U)
  apply SigmaSublocale.ext
  intro U V
  change Z.rel (t (a U)) (t (a V)) ↔ Z.rel U V
  exact ⟨fun e => Z.trans (Z.symm (same U)) (Z.trans e (same V)),
    fun e => Z.trans (same U) (Z.trans e (Z.symm (same V)))⟩

theorem forward {Z : Region} (h : Z ∈ price.inNullOpen) :
    directImage a Z ∈ price.inNullOpen := by
  obtain ⟨U, z, sub⟩ := h
  exact ⟨t U, tail_null _ U.property.1 z, (directImage_le_open_iff _ _ _).mpr (at_id U ▸ sub)⟩

theorem backward {Z : Region} (h : Z ∈ price.inNullOpenBelow Y) :
    directImage t Z ∈ price.inNullOpen := by
  have dis := price.inNullOpen_disjoint fit h.1
  have eq := inf_eq_left.mpr (show Z ≤ R ⊔ H from h.2)
  rw [inf_sup_left, dis.eq_bot, bot_sup_eq] at eq
  have le : Z ≤ H := eq.ge.trans inf_le_right
  obtain ⟨U, z, sub⟩ := h.1
  refine ⟨a U, add_null _ U.property.1 z, (directImage_le_open_iff _ _ _).mpr ?_⟩
  rw [le_open_iff_top_rel]
  exact Z.trans ((le_open_iff_top_rel Z U).mp sub) (Z.symm (le _ _ (ta_id U)))

/-- The part inside null opens can be compressed into the heads half. -/
def halfIso : ↥(price.inNullOpenBelow ⊤) ≃o ↥(price.inNullOpenBelow Y) where
  toFun Z := ⟨directImage a Z, forward Z.property.1, (direct_a_le Z).trans le_sup_right⟩
  invFun Z := ⟨directImage t Z, backward Z.property, Set.mem_Iic.mpr le_top⟩
  left_inv Z := Subtype.ext (inverse_t Z)
  right_inv Z := by
    apply Subtype.ext
    apply inverse_a
    have eq := inf_eq_left.mpr (show Z.val ≤ R ⊔ H from Z.property.2)
    rw [inf_sup_left, (price.inNullOpen_disjoint fit Z.property.1).eq_bot, bot_sup_eq] at eq
    exact eq.ge.trans inf_le_right
  map_rel_iff' := by
    intro Z W
    change directImage a Z.val ≤ directImage a W.val ↔ Z.val ≤ W.val
    refine ⟨fun h => ?_, fun h => (gc_directImage_pullback a).monotone_l h⟩
    simpa only [inverse_t] using (gc_directImage_pullback t).monotone_l h

end Prefix

def factorization : ↥(price.nullBelow R) × ↥(price.inNullOpenBelow ⊤) ≃o Piece :=
  (price.nullSplitIso fit (local_envelope _) (full_complement _) ⊤ le_top).trans
    (Set.orderIsoOfEq _ _ (by ext Z; simp [SigmaValuation.nullBelow, SigmaValuation.nullPieces]))

/-- The identity on the random factor and prefixing heads on the
null-open factor induce an isomorphism of all null pieces. -/
def same_null_order : Piece ≃o ↥second.nullPieces :=
  factorization.symm.trans (((OrderIso.refl _).prodCongr Prefix.halfIso).trans
    ((price.nullSplitIso fit (local_envelope _) (full_complement _) Y le_sup_left).trans
      (price.nullBelowIso Y respects).symm))

end
end CantorSpace.AlmostCoin
