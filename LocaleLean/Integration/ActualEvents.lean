/-
Copyright (c) 2026 LocaleLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LocaleLean contributors
-/
import LocaleLean.Integration.BooleanNulls
import LocaleLean.Integration.AlmostCoin

/-! # Actual measurable events and almost-open tests

In the Boolean σ-frame of measurable sets, distinct null sets stay
distinct. The entire null order of this space also occurs as the
factor of the almost-open example bounded by null opens.
-/

open SigmaSublocale SigmaCompleteLattice MeasureTheory

namespace LocaleLean.Integration.ActualEvents
noncomputable section
variable {Ω : Type*} [MeasurableSpace Ω] (m : Measure Ω)

/-- Using the discrete topology in the almost-open construction imposes
no restriction on the measurable sets. Keep the original σ-algebra. -/
abbrev Events := @AlmostOpen Ω _ ⊥ m
abbrev law : SigmaValuation (Events m) := @AlmostOpen.law Ω _ ⊥ m

def test (s : Set Ω) (hs : MeasurableSet s) : Events m :=
  letI : TopologicalSpace Ω := ⊥
  ⟨s,hs,⟨s,show @IsOpen Ω ⊥ s from trivial⟩,by rfl⟩

theorem boolean : ComplementedLattice (Events m) where
  exists_isCompl u :=
    ⟨test m _ u.property.1.compl,IsCompl.of_eq (Subtype.ext (Set.inter_compl_self u.val))
      (Subtype.ext (Set.union_compl_self u.val))⟩

theorem fit : IsFitted (Events m) := Conditioning.fitted_boolean (boolean m)

theorem surjective : Function.Surjective (Order.BoundedJoinIdeal.trace (law m).nullPieces_lower) :=
  (law m).boolean_surjective (boolean m)

section
variable [MeasurableSingletonClass Ω] (single : ∀ x, m {x} = 0)
include single

theorem cover : SupSet.sSup (law m).nullPieces = ⊤ :=
  top_unique ((@AlmostOpen.null_open_cover Ω _ ⊥ m single _).ge.trans
    (_root_.sSup_le_sSup (law m).inNullOpen_null))

theorem not_test (pos : law m ⊤ ≠ 0) : ¬ (law m).CompletionTest :=
  fun h => (law m).no_greatest_of_cover (@AlmostOpen.null_open_cover Ω _ ⊥ m single _) pos
    (((law m).boolean_test_iff (boolean m)).mp h)

theorem not_injective (pos : law m ⊤ ≠ 0) :
    ¬ Function.Injective (Order.BoundedJoinIdeal.trace (law m).nullPieces_lower) :=
  fun h => not_test m single pos (((law m).trace_bijective_iff (fit m)).mp
    ⟨h,surjective m⟩).1

end

variable [TopologicalSpace Ω]

/-- Include the almost-open tests among all measurable tests. -/
def incl : AlmostOpen m →σ Events m where
  toFun u := test m u.val u.property.1
  map_top' := rfl
  map_bot' := rfl
  map_inf' _ _ := rfl
  map_σSup' _ := rfl

/-- Within a null test every measurable restriction is almost open. -/
def cut (v : AlmostOpen m) (z : AlmostOpen.law m v = 0) (u : Events m) : AlmostOpen m :=
  (AlmostOpen.nullClopen m (u.property.1.inter v.property.1)
    (measure_mono_null Set.inter_subset_right z)).elt

theorem cut_σSup (v : AlmostOpen m) (z : AlmostOpen.law m v = 0) (f : ℕ → Events m) :
    cut m v z (σSup f) = σSup (fun i => cut m v z (f i)) :=
  Subtype.ext (Set.iUnion_inter v.val (fun i => (f i).val))

theorem cut_inf (v : AlmostOpen m) (z : AlmostOpen.law m v = 0) (a b : Events m) :
    cut m v z (a ⊓ b) = cut m v z a ⊓ cut m v z b := by
  apply Subtype.ext
  change a.val ∩ b.val ∩ v.val = a.val ∩ v.val ∩ (b.val ∩ v.val)
  grind

/-- Extend a congruence by testing only in the chosen null open. -/
def expand (v : AlmostOpen m) (z : AlmostOpen.law m v = 0) (A : SigmaSublocale (AlmostOpen m)) :
    SigmaSublocale (Events m) where
  rel a b := A.rel (cut m v z a) (cut m v z b)
  equiv := ⟨fun _ => A.refl _,fun h => A.symm h,fun h k => A.trans h k⟩
  inf_congr h k := by rw [cut_inf,cut_inf]; exact A.inf_congr h k
  σSup_congr h := by rw [cut_σSup,cut_σSup]; exact A.σSup_congr h

theorem expand_null (v : AlmostOpen m) (z : AlmostOpen.law m v = 0)
    (A : SigmaSublocale (AlmostOpen m)) : expand m v z A ∈ (law m).nullPieces := by
  refine (law m).inNullOpen_null ⟨incl m v,z,?_⟩
  intro a b e
  have eq : cut m v z a = cut m v z b := Subtype.ext
    (congrArg (fun u : Events m => u.val) e)
  change A.rel (cut m v z a) (cut m v z b)
  rw [eq]
  exact A.refl _

theorem direct_expand (v : AlmostOpen m) (z : AlmostOpen.law m v = 0)
    (A : SigmaSublocale (AlmostOpen m)) (s : A ≤ openSub v) :
    directImage (incl m) (expand m v z A) = A := by
  apply SigmaSublocale.ext
  intro a b
  change A.rel (a ⊓ v) (b ⊓ v) ↔ A.rel a b
  rw [← openSub_inf_rel,inf_eq_right.mpr s]

theorem restrict_bound {A : SigmaSublocale (Events m)} (z : A ∈ (law m).nullPieces) :
    ∃ v, AlmostOpen.law m v = 0 ∧ A ≤ openSub (incl m v) := by
  obtain ⟨u,h,le⟩ := (law m).boolean_null_bound (boolean m) z
  let v := (AlmostOpen.nullClopen m u.property.1 h).elt
  exact ⟨v,h,le⟩

theorem direct_le_iff {A B : SigmaSublocale (Events m)} (z : A ∈ (law m).nullPieces) :
    directImage (incl m) A ≤ directImage (incl m) B ↔ A ≤ B := by
  refine ⟨fun h => ?_,fun le => (gc_directImage_pullback _).monotone_l le⟩
  obtain ⟨v,hv,le⟩ := restrict_bound m z
  intro a b r
  rw [← inf_eq_right.mpr le, openSub_inf_rel]
  exact h (cut m v hv a) (cut m v hv b) (B.inf_congr r (B.refl (incl m v)))

/-- This isomorphism does not identify regions with sets of points. -/
def nullIso : ↥(law m).nullPieces ≃o ↥((AlmostOpen.law m).inNullOpenBelow ⊤) := by
  let f (A : ↥(law m).nullPieces) : ↥((AlmostOpen.law m).inNullOpenBelow ⊤) :=
    ⟨directImage (incl m) A.val,by
      obtain ⟨v,z,le⟩ := restrict_bound m A.property
      exact ⟨⟨v,z,(directImage_le_open_iff _ _ _).mpr le⟩,Set.mem_Iic.mpr le_top⟩⟩
  refine OrderIso.ofSurjective (OrderEmbedding.ofMapLEIff f
    (fun A B => direct_le_iff m (B := B.val) A.property)) fun B => ?_
  obtain ⟨v,z,le⟩ := B.property.1
  exact ⟨⟨_,expand_null m v z B.val⟩,Subtype.ext (direct_expand m v z B.val le)⟩

end
end LocaleLean.Integration.ActualEvents
