/-
Copyright (c) 2026 LocaleLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LocaleLean contributors
-/
import LocaleLean.Integration.NullSplit
import LocaleLean.Integration.RandomProducts
import LocaleLean.SigmaSublocale.PointAtoms

/-! # Measurable sets equal almost everywhere to an open

Keep actual sets distinct. Adjoining null modifications makes every
measurable null set clopen, but leaves the random quotient unchanged.
-/

open scoped ENNReal
namespace LocaleLean.Integration
open MeasureTheory TopologicalSpace SigmaCompleteLattice SigmaSublocale
noncomputable section
variable {Ω : Type*} [MeasurableSpace Ω] [TopologicalSpace Ω]

/-- Almost-open Borel sets, before identification modulo null sets. -/
def AlmostOpen (m : Measure Ω) :=
  {s : Set Ω // MeasurableSet s ∧ ∃ U : Opens Ω, s =ᵐ[m] (U : Set Ω)}

namespace AlmostOpen
variable (m : Measure Ω)

instance : PartialOrder (AlmostOpen m) := inferInstanceAs (PartialOrder (Subtype _))

private theorem countable (f : ℕ → AlmostOpen m) :
    ∃ U : Opens Ω, (⋃ i, (f i).val) =ᵐ[m] (U : Set Ω) := by
  choose U h using fun i => (f i).property.2
  refine ⟨⨆ i, U i, ?_⟩
  rw [Opens.coe_iSup]
  exact .countable_iUnion h

instance : SigmaFrame (AlmostOpen m) where
  inf A B := ⟨_, A.property.1.inter B.property.1, by
    obtain ⟨U, h⟩ := A.property.2
    obtain ⟨V, k⟩ := B.property.2
    exact ⟨U ⊓ V, h.inter k⟩⟩
  sup A B := ⟨_, A.property.1.union B.property.1, by
    obtain ⟨U, h⟩ := A.property.2
    obtain ⟨V, k⟩ := B.property.2
    exact ⟨U ⊔ V, h.union k⟩⟩
  top := ⟨_, MeasurableSet.univ, ⊤, by rfl⟩
  bot := ⟨_, MeasurableSet.empty, ⊥, by rfl⟩
  inf_le_left _ _ := Set.inter_subset_left
  inf_le_right _ _ := Set.inter_subset_right
  le_inf _ _ _ h k := Set.subset_inter h k
  le_sup_left _ _ := Set.subset_union_left
  le_sup_right _ _ := Set.subset_union_right
  sup_le _ _ _ h k := Set.union_subset h k
  le_top _ := Set.subset_univ _
  bot_le _ := Set.empty_subset _
  σSup f := ⟨⋃ i, (f i).val, MeasurableSet.iUnion fun i => (f i).property.1, countable m f⟩
  le_σSup f n := Set.subset_iUnion (fun i => (f i).val) n
  σSup_le _ _ h := Set.iUnion_subset h
  inf_σSup_le A f := (Set.inter_iUnion A.val (fun i => (f i).val)).le

def law : SigmaValuation (AlmostOpen m) where
  toFun A := m A.val
  map_bot' := measure_empty
  monotone' _ _ le := measure_mono le
  modular' A B := (measure_union_add_inter A.val B.property.1).symm
  σcontinuous' f hf := (show Monotone (fun n => (f n).val) from hf).measure_iUnion

instance [IsFiniteMeasure m] : (law m).IsFiniteValuation := ⟨measure_ne_top m _⟩
instance [IsProbabilityMeasure m] : (law m).IsProbabilityValuation := ⟨measure_univ⟩

variable [BorelSpace Ω] in
/-- The inclusion of the original opens. -/
def incl : Opens Ω →σ AlmostOpen m where
  toFun U := ⟨U, U.isOpen.measurableSet, U, by rfl⟩
  map_bot' := rfl
  map_top' := rfl
  map_inf' _ _ := rfl
  map_σSup' _ := Subtype.ext (Opens.coe_iSup _)

variable [BorelSpace Ω] in
/-- Nonsingular continuous maps act on the actual sets, before passage
to the random quotient. -/
def preimage (f : ContinuousMap Ω Ω)
    (null : ∀ s, MeasurableSet s → m s = 0 → m (f ⁻¹' s) = 0) :
    AlmostOpen m →σ AlmostOpen m where
  toFun A := ⟨f ⁻¹' A.val, A.property.1.preimage f.continuous.measurable, by
    obtain ⟨U, hu⟩ := A.property.2
    exact ⟨Opens.comap f U, ae_eq_set.mpr
      ⟨null _ (A.property.1.diff U.isOpen.measurableSet) (ae_eq_set.mp hu).1,
       null _ (U.isOpen.measurableSet.diff A.property.1) (ae_eq_set.mp hu).2⟩⟩⟩
  map_bot' := rfl
  map_top' := rfl
  map_inf' _ _ := rfl
  map_σSup' g := Subtype.ext (Set.preimage_iUnion (f := f) (s := fun i => (g i).val))

def nullClopen {s : Set Ω} (meas : MeasurableSet s) (zero : m s = 0) : Clopen (AlmostOpen m) where
  elt := ⟨s, meas, ⊥, ae_eq_empty.mpr zero⟩
  compl := ⟨sᶜ, meas.compl, ⊤, ae_eq_univ.mpr (by rw [compl_compl]; exact zero)⟩
  isCompl' := IsCompl.of_eq (Subtype.ext (Set.inter_compl_self s))
    (Subtype.ext (Set.union_compl_self s))

variable [BorelSpace Ω] in
/-- Fittedness is inherited from a presentation by countable clopen unions. -/
theorem generated (basis : ClopenGenerated (Opens Ω)) : ClopenGenerated (AlmostOpen m) := by
  intro A
  obtain ⟨U, hu⟩ := A.property.2
  obtain ⟨C, cov⟩ := basis U
  let N := nullClopen m (A.property.1.diff U.isOpen.measurableSet) (ae_eq_set.mp hu).1
  let M := nullClopen m (U.isOpen.measurableSet.diff A.property.1) (ae_eq_set.mp hu).2
  refine ⟨fun i => ((C i).map (incl m) ⊓ Mᶜ) ⊔ N, ?_⟩
  change (σSup fun i => (incl m (C i).elt ⊓ M.compl) ⊔ N.elt) = A
  rw [← σSup_sup_eq, ← SigmaFrame.σSup_inf_eq, ← (incl m).map_σSup, cov]
  apply Subtype.ext
  change (U : Set Ω) ∩ ((U : Set Ω) \ A.val)ᶜ ∪ (A.val \ (U : Set Ω)) = A.val
  ext x
  simp only [Set.mem_union, Set.mem_inter_iff, Set.mem_compl_iff, Set.mem_sdiff]
  tauto

variable [BorelSpace Ω] in
theorem fitted (basis : ClopenGenerated (Opens Ω)) : IsFitted (AlmostOpen m) :=
  Conditioning.fitted_of_clopens (generated m basis)

/-- Evaluation at every underlying point is still defined. -/
def eval (x : Ω) : Point (AlmostOpen m) where
  toFun U := x ∈ U.val
  map_top' := rfl
  map_bot' := rfl
  map_inf' _ _ := rfl
  map_σSup' _ := propext ((Set.mem_iUnion).trans (Point.σSup_prop_iff _).symm)

theorem point_join :
    SupSet.sSup (Set.range (fun x => SigmaSublocale.kernel (eval m x))) = ⊤ := by
  apply top_unique
  intro a b h
  apply Subtype.ext
  ext x
  exact (show (x ∈ a.val) = (x ∈ b.val) from h _ (Set.mem_range_self x)).to_iff

/-- When singletons are null, the pieces contained in null opens cover top. -/
theorem null_open_cover (single : ∀ x, m {x} = 0) [MeasurableSingletonClass Ω] :
    SupSet.sSup (law m).inNullOpen = ⊤ := by
  apply top_unique
  rw [← point_join m]
  refine _root_.sSup_le_sSup ?_
  rintro _ ⟨x, rfl⟩
  let N := nullClopen m (measurableSet_singleton x) (single x)
  exact ⟨N.elt, single x, (Point.kernel_le_open_iff _ _).mpr (Set.mem_singleton x)⟩

/-- If A is null, choose countably many tests containing A with
vanishing prices. Their set-theoretic intersection N is a measurable
null set. Only pieces already inside a null open need lie in O(N). -/
theorem local_envelope : (law m).LocalNullEnvelope := by
  intro A null
  have cover (i : ℕ) : ∃ U, A ≤ openSub U ∧ law m U ≤ (i : ℝ≥0∞)⁻¹ := by
    have lt : (law m).outerSub A < (i : ℝ≥0∞)⁻¹ := by
      rw [show (law m).outerSub A = 0 from null]
      exact ENNReal.inv_pos.mpr (by simp)
    obtain ⟨U, h⟩ := iInf_lt_iff.mp lt
    obtain ⟨sub, small⟩ := iInf_lt_iff.mp h
    exact ⟨U, sub, small.le⟩
  choose f sub small using cover
  let s := ⋂ i, (f i).val
  have zero : m s = 0 := le_zero_iff.mp (ge_of_tendsto' ENNReal.tendsto_inv_nat_nhds_zero
    fun i => (measure_mono (Set.iInter_subset (fun i => (f i).val) i)).trans (small i))
  let N := nullClopen m (MeasurableSet.iInter fun i => (f i).property.1) zero
  refine ⟨N.elt, zero, ?_⟩
  rintro B le ⟨V, cost, bound⟩
  let D (i : ℕ) := (nullClopen m (V.property.1.diff (f i).property.1)
    (measure_mono_null Set.sdiff_subset cost)).elt
  have killed (i : ℕ) : B.rel ⊥ (D i) := by
    apply le.trans (sub i) _ _
    change (⊥ : AlmostOpen m) ⊓ f i = D i ⊓ f i
    apply Subtype.ext
    change ∅ ∩ (f i).val = (V.val \ (f i).val) ∩ (f i).val
    simp
  have kill : B.rel ⊥ (σSup D) := by
    simpa only [σSup_const] using B.σSup_congr (f := fun _ => ⊥) killed
  have eq : V = (V ⊓ N.elt) ⊔ σSup D := by
    apply Subtype.ext
    change V.val = (V.val ∩ s) ∪ ⋃ i, V.val \ (f i).val
    rw [← Set.sdiff_iInter]
    exact (Set.inter_union_sdiff _ _).symm
  have e := B.sup_congr (B.refl (V ⊓ N.elt)) kill
  rw [sup_bot_eq, ← eq] at e
  exact ((le_open_iff_top_rel _ _).mpr (B.trans
    ((le_open_iff_top_rel _ _).mp bound) (B.symm e))).trans (openSub_mono inf_le_right)

section Finite
variable [IsFiniteMeasure m]

theorem full_complement (U : AlmostOpen m) (h : law m U = law m ⊤) :
    ∃ V, law m V = 0 ∧ IsCompl U V := by
  have hz : m U.valᶜ = 0 := by
    rw [measure_compl U.property.1 (measure_ne_top m _), show m U.val = m Set.univ from h,
      tsub_self]
  let N := nullClopen m U.property.1.compl hz
  exact ⟨N.elt, hz, IsCompl.of_eq (Subtype.ext (Set.inter_compl_self _))
    (Subtype.ext (Set.union_compl_self _))⟩

theorem ran_iff (fit : IsFitted (AlmostOpen m)) (U V : AlmostOpen m) :
    (Random.ran (law m)).rel U V ↔ U.val =ᵐ[m] V.val := by
  rw [Random.ran_rel_iff _ fit]
  change m U.val = m (U.val ∩ V.val) ∧ m V.val = m (U.val ∩ V.val) ↔ _
  constructor
  · rintro ⟨a, b⟩
    have h := (U.property.1.inter V.property.1).nullMeasurableSet (μ := m)
    exact (ae_eq_of_subset_of_measure_ge Set.inter_subset_left a.le h
      (measure_ne_top m _)).symm.trans (ae_eq_of_subset_of_measure_ge
        Set.inter_subset_right b.le h (measure_ne_top m _))
  intro e
  have k : U.val ∩ V.val =ᵐ[m] V.val := by
    filter_upwards [e] with x hx
    simp [hx]
  exact ⟨measure_congr (e.trans k.symm), measure_congr k.symm⟩

end Finite
end AlmostOpen
end
end LocaleLean.Integration
