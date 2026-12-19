/-
Copyright (c) 2026 LocaleLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LocaleLean contributors
-/
import LocaleLean.Integration.MeasureAlgebraComparison

/-! # The positive classes are not intrinsic to a measured Boolean algebra

On two equal copies of a space, exchange the labels exactly over an
event with no open representative. This involution preserves mass and
Boolean operations. The pullback of the open true label has no open
representative, even after allowing a null error.
-/

namespace LocaleLean.Integration.MeasureAlgebra
open MeasureTheory TopologicalSpace SigmaCompleteLattice
noncomputable section
universe u
variable {Ω : Type u} [MeasurableSpace Ω] (m : Measure Ω) [IsFiniteMeasure m]

private def preimage (f : Ω → Ω) (hf : Measurable f) : MeasurableEvent Ω →σ MeasurableEvent Ω where
  toFun A := ⟨f ⁻¹' A.val, hf A.property⟩
  map_inf' _ _ := rfl
  map_top' := rfl
  map_bot' := rfl
  map_σSup' _ := Subtype.ext Set.preimage_iUnion

/-- Inverse image on event classes for a measure-preserving endomorphism. -/
def pull (f : Ω → Ω) (hf : Measurable f)
    (hm : ∀ s, MeasurableSet s → m (f ⁻¹' s) = m s) : MeasureAlgebra m →σ MeasureAlgebra m :=
  SigmaSublocale.Quotient.descend ((quotient m).comp (preimage f hf)) (by
    intro A B e
    have eq : classOf m A.val A.property = classOf m B.val B.property :=
      SigmaSublocale.Quotient.mk_eq_mk.mpr e
    obtain ⟨a, b⟩ := ae_eq_set.mp ((classOf_eq_iff m _ _).mp eq)
    refine (classOf_eq_iff m (hf A.property) (hf B.property)).mpr (ae_eq_set.mpr ?_)
    exact ⟨(hm _ (A.property.diff B.property)).trans a,
      (hm _ (B.property.diff A.property)).trans b⟩)

namespace Labels

def twice (m : Measure Ω) :=
  m.map (fun x => (x, false)) + m.map (fun x => (x, true))

instance : IsFiniteMeasure (twice m) := by unfold twice; infer_instance

omit [IsFiniteMeasure m] in
theorem twice_apply {s : Set (Ω × Bool)} (hs : MeasurableSet s) :
    twice m s = m {x | (x, false) ∈ s} + m {x | (x, true) ∈ s} := by
  unfold twice
  rw [add_apply, Measure.map_apply (by fun_prop) hs, Measure.map_apply (by fun_prop) hs]
  rfl

variable {E : Set Ω} (he : MeasurableSet E)

open Classical in
def flip (E : Set Ω) (p : Ω × Bool) : Ω × Bool :=
  if p.1 ∈ E then (p.1, !p.2) else p

omit [MeasurableSpace Ω] in
theorem flip_twice (p : Ω × Bool) : flip E (flip E p) = p := by
  rcases p with ⟨x, b⟩
  by_cases h : x ∈ E <;> simp [flip, h]

include he in
theorem measurable_flip : Measurable (flip E) := by
  unfold flip
  apply Measurable.ite (measurable_fst he) _ measurable_id
  exact measurable_fst.prodMk ((measurable_of_countable Bool.not).comp measurable_snd)

omit [IsFiniteMeasure m] in
include he in
theorem flip_mass (s : Set (Ω × Bool)) (hs : MeasurableSet s) :
    twice m (flip E ⁻¹' s) = twice m s := by
  rw [twice_apply m (measurable_flip he hs), twice_apply m hs]
  let L := {x | (x, false) ∈ s}
  let R := {x | (x, true) ∈ s}
  have hl : MeasurableSet L := (measurable_id.prodMk measurable_const) hs
  have hr : MeasurableSet R := (measurable_id.prodMk measurable_const) hs
  have a : {x | (x, false) ∈ flip E ⁻¹' s} = (R ∩ E) ∪ (L \ E) := by
    ext x
    by_cases h : x ∈ E <;> simp [flip, h, R, L]
  have b : {x | (x, true) ∈ flip E ⁻¹' s} = (L ∩ E) ∪ (R \ E) := by
    ext x
    by_cases h : x ∈ E <;> simp [flip, h, R, L]
  have d (A B : Set Ω) : Disjoint (A ∩ E) (B \ E) :=
    Set.disjoint_left.mpr fun _ ha hb => hb.2 ha.2
  rw [a, b, measure_union (d R L) (hl.diff he), measure_union (d L R) (hr.diff he)]
  change _ = m L + m R
  rw [add_comm (m (R ∩ E)), add_comm (m (L ∩ E)), add_add_add_comm]
  rw [← measure_inter_add_sdiff L he, ← measure_inter_add_sdiff R he]
  ac_rfl

def swap : MeasureAlgebra (twice m) →σ MeasureAlgebra (twice m) :=
  pull _ _ (measurable_flip he) (flip_mass m he)

theorem involutive : Function.Involutive (swap m he) := by
  intro A
  obtain ⟨s, hs, rfl⟩ := representatives _ A
  apply (classOf_eq_iff _ ((measurable_flip he) ((measurable_flip he) hs)) hs).mpr
  filter_upwards with p
  simp [flip_twice]

theorem preserves (A) : law (twice m) (swap m he A) = law (twice m) A := by
  obtain ⟨s, hs, rfl⟩ := representatives _ A
  exact flip_mass m he s hs

variable [TopologicalSpace Ω] [BorelSpace Ω]

/-- A Boolean symmetry that violates the condition for a map of open tests. -/
theorem loses_open (bad : ¬ ∃ U : Opens Ω, (U : Set Ω) =ᵐ[m] E) :
    ¬ Set.MapsTo (swap m he) (borelPresentation (twice m)).marking
      (borelPresentation (twice m)).marking := by
  let L : Opens (Ω × Bool) :=
    ⟨{p | p.2 = true}, (isOpen_discrete ({true} : Set Bool)).preimage continuous_snd⟩
  intro h
  have hm := h (show openClass (twice m) L ∈ (borelPresentation (twice m)).marking from ⟨L, rfl⟩)
  let B := flip E ⁻¹' (L : Set (Ω × Bool))
  have hb : MeasurableSet B := measurable_flip he L.isOpen.measurableSet
  obtain ⟨V, hv⟩ := (marked_iff (twice m) hb).mp hm
  let g := fun x : Ω => (x, false)
  have eq : g ⁻¹' B = E := by
    ext x
    change (flip E (x, false)).2 = true ↔ x ∈ E
    by_cases hx : x ∈ E <;> simp [flip, hx]
  have null (s : Set (Ω × Bool)) (hs : MeasurableSet s) (hz : twice m s = 0) :
      m (g ⁻¹' s) = 0 := by
    rw [twice_apply m hs] at hz
    exact (add_eq_zero.mp hz).1
  apply bad
  refine ⟨⟨g ⁻¹' (V : Set _), V.isOpen.preimage (by unfold g; fun_prop)⟩, ?_⟩
  obtain ⟨a, b⟩ := ae_eq_set.mp hv
  rw [← eq]
  exact ae_eq_set.mpr ⟨null _ (V.isOpen.measurableSet.diff hb) a,
    null _ (hb.diff V.isOpen.measurableSet) b⟩

end Labels
end
end LocaleLean.Integration.MeasureAlgebra
