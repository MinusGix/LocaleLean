/-
Copyright (c) 2026 LocaleLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LocaleLean contributors
-/
import LocaleLean.Integration.BooleanPresentation
import LocaleLean.CantorSpace

/-! # The classical measure algebra of a finite measure

Use measurable sets modulo almost-everywhere equality. Reduction by the
full-measure congruence supplies the σ-frame operations. The equality
criterion below identifies this quotient with the usual one. Borel
generation then gives the canonical comparison over the opens.
-/

open scoped ENNReal
namespace LocaleLean.Integration
open MeasureTheory SigmaCompleteLattice TopologicalSpace Conditioning
noncomputable section
universe u

/-- A measurable set before identifying null differences. -/
abbrev MeasurableEvent (Ω : Type u) [MeasurableSpace Ω] := {s : Set Ω // MeasurableSet s}

namespace MeasurableEvent
variable {Ω : Type u} [MeasurableSpace Ω]

instance : PartialOrder (MeasurableEvent Ω) :=
  inferInstanceAs (PartialOrder {s : Set Ω // MeasurableSet s})

instance : SigmaFrame (MeasurableEvent Ω) where
  inf A B := ⟨_, A.property.inter B.property⟩
  sup A B := ⟨_, A.property.union B.property⟩
  top := ⟨_, MeasurableSet.univ⟩
  bot := ⟨_, MeasurableSet.empty⟩
  inf_le_left _ _ := Set.inter_subset_left
  inf_le_right _ _ := Set.inter_subset_right
  le_inf _ _ _ h k := Set.subset_inter h k
  le_sup_left _ _ := Set.subset_union_left
  le_sup_right _ _ := Set.subset_union_right
  sup_le _ _ _ h k := Set.union_subset h k
  le_top _ := Set.subset_univ _
  bot_le _ := Set.empty_subset _
  σSup f := ⟨⋃ n, (f n).val, MeasurableSet.iUnion fun n => (f n).property⟩
  le_σSup f n := Set.subset_iUnion (fun i => (f i).val) n
  σSup_le _ _ h := Set.iUnion_subset h
  inf_σSup_le A f := (Set.inter_iUnion A.val (fun n => (f n).val)).le

def valuation (m : Measure Ω) : SigmaValuation (MeasurableEvent Ω) where
  toFun A := m A.val
  map_bot' := measure_empty
  monotone' _ _ le := measure_mono le
  modular' A B := (measure_union_add_inter A.val B.property).symm
  σcontinuous' f hf := (show Monotone (fun n => (f n).val) from hf).measure_iUnion

instance (m : Measure Ω) [IsFiniteMeasure m] : (valuation m).IsFiniteValuation :=
  ⟨measure_ne_top m _⟩

end MeasurableEvent

open MeasurableEvent in
/-- The σ-frame of measurable sets modulo null sets, with the descended mass. -/
abbrev MeasureAlgebra {Ω : Type u} [MeasurableSpace Ω] (m : Measure Ω) [IsFiniteMeasure m] :=
  (Reduction.rel (valuation m)).Quotient

namespace MeasureAlgebra
open MeasurableEvent
variable {Ω : Type u} [MeasurableSpace Ω] (m : Measure Ω) [IsFiniteMeasure m]

def quotient : MeasurableEvent Ω →σ MeasureAlgebra m :=
  SigmaSublocale.Quotient.mkHom _

def classOf (s : Set Ω) (hs : MeasurableSet s) := quotient m ⟨s, hs⟩

def law : SigmaValuation (MeasureAlgebra m) := Reduction.mass (valuation m)

instance : (law m).IsFiniteValuation :=
  inferInstanceAs (SigmaValuation.IsFiniteValuation (Reduction.mass (valuation m)))

theorem faithful : Random.IsFaithful (law m) := Reduction.faithful _

@[simp] theorem law_classOf (s : Set Ω) (hs : MeasurableSet s) :
    law m (classOf m s hs) = m s := rfl

theorem representatives (A : MeasureAlgebra m) :
    ∃ s, ∃ hs : MeasurableSet s, classOf m s hs = A := by
  induction A using SigmaSublocale.Quotient.inductionOn with
  | _ a => exact ⟨a.val, a.property, rfl⟩

theorem classOf_eq_iff {s t : Set Ω} (hs : MeasurableSet s) (ht : MeasurableSet t) :
    classOf m s hs = classOf m t ht ↔ s =ᵐ[m] t := by
  change SigmaSublocale.Quotient.mk (Reduction.rel (valuation m)) ⟨s, hs⟩ =
    SigmaSublocale.Quotient.mk _ ⟨t, ht⟩ ↔ _
  rw [SigmaSublocale.Quotient.mk_eq_mk, Reduction.rel, Random.fullMeasure_rel_iff]
  change m s = m (s ∩ t) ∧ m t = m (s ∩ t) ↔ _
  constructor
  · rintro ⟨a, b⟩
    have h := (hs.inter ht).nullMeasurableSet (μ := m)
    exact (ae_eq_of_subset_of_measure_ge Set.inter_subset_left a.le h
      (measure_ne_top m s)).symm.trans
      (ae_eq_of_subset_of_measure_ge Set.inter_subset_right b.le h (measure_ne_top m t))
  intro e
  have k : s ∩ t =ᵐ[m] t := by
    filter_upwards [e] with x hx
    simp [hx]
  exact ⟨measure_congr (e.trans k.symm), measure_congr k.symm⟩

theorem classOf_compl (s : Set Ω) (hs : MeasurableSet s) :
    IsCompl (classOf m s hs) (classOf m sᶜ hs.compl) := by
  apply map_compl_pair
  exact ⟨disjoint_iff.mpr (Subtype.ext (Set.inter_compl_self s)),
    codisjoint_iff.mpr (Subtype.ext (Set.union_compl_self s))⟩

theorem boolean : ComplementedLattice (MeasureAlgebra m) := by
  constructor
  intro A
  obtain ⟨s, hs, rfl⟩ := representatives m A
  exact ⟨_, classOf_compl m s hs⟩

instance : BooleanAlgebra (MeasureAlgebra m) := by
  let _ := boolean m
  exact DistribLattice.booleanAlgebraOfComplemented _

theorem compl_classOf (s : Set Ω) (hs : MeasurableSet s) :
    (classOf m s hs)ᶜ = classOf m sᶜ hs.compl :=
  isCompl_compl.right_unique (classOf_compl m s hs)

theorem classOf_iUnion (f : ℕ → Set Ω) (hf : ∀ n, MeasurableSet (f n)) :
    classOf m (⋃ n, f n) (MeasurableSet.iUnion hf) = σSup (fun n => classOf m (f n) (hf n)) :=
  (quotient m).map_σSup (fun n => ⟨f n, hf n⟩)

variable [TopologicalSpace Ω] [BorelSpace Ω]

def openClass : Opens Ω →σ MeasureAlgebra m where
  toFun U := classOf m U U.isOpen.measurableSet
  map_inf' U V := (quotient m).map_inf ⟨U, U.isOpen.measurableSet⟩ ⟨V, V.isOpen.measurableSet⟩
  map_bot' := (quotient m).map_bot
  map_top' := (quotient m).map_top
  map_σSup' f := by
    have e : (σSup f : Opens Ω).carrier = ⋃ n, (f n : Set Ω) := Opens.coe_iSup _
    exact (congrArg (quotient m) (Subtype.ext e)).trans
      (classOf_iUnion m (fun n => (f n : Set Ω)) (fun n => (f n).isOpen.measurableSet))

/-- Borel induction on arbitrary measurable representatives. -/
def borelPresentation : Presentation (SigmaValuation.ofMeasure m) (law m) where
  map := openClass m
  mass _ := rfl
  faithful := faithful m
  boolean := boolean m
  generates P old compl joins A := by
    obtain ⟨s, hs, rfl⟩ := representatives m A
    have h : MeasurableSet[MeasurableSpace.generateFrom {U : Set Ω | IsOpen U}] s := by
      change MeasurableSet[borel Ω] s
      rwa [← BorelSpace.measurable_eq]
    refine MeasurableSpace.generateFrom_induction {U : Set Ω | IsOpen U}
      (fun t _ => ∀ ht : MeasurableSet t, P (classOf m t ht)) ?_ ?_ ?_ ?_ s h hs
    · intro t ht _ _
      exact old ⟨t, ht⟩
    · intro _
      exact old ⊥
    · intro t ht ih htc
      have k : MeasurableSet t := by simpa only [compl_compl] using htc.compl
      exact compl _ _ (classOf_compl m t k) (ih k)
    · intro t ht ih _
      have k (n) : MeasurableSet (t n) := by
        have a : MeasurableSet[borel Ω] (t n) := ht n
        rwa [← BorelSpace.measurable_eq] at a
      exact (classOf_iUnion m t k).symm ▸ joins _ (fun n => ih n (k n))

end MeasureAlgebra
end
end LocaleLean.Integration
