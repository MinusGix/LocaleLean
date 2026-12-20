/-
Copyright (c) 2026 LocaleLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LocaleLean contributors
-/
import LocaleLean.Integration.BandAtoms

/-! # Extreme probabilities, points and singletons among the faces

Midpoint indecomposability alone recognizes the points. Membership
of an extreme probability in a region face is precisely containment
of its point in the region.
-/

open scoped ENNReal
open SigmaValuation SigmaCompleteLattice NullMixtures
noncomputable section


namespace NullMixtures
variable {D : Type*}

def Extreme (m : D → D → D) (p : D) :=
  ∀ q r, m q r = p → q = p ∧ r = p

end NullMixtures

namespace ProbabilityLaw
open FiniteLaw
variable {X : Type*} [SigmaFrame X] {p q r : ProbabilityLaw X}
  {W : Set (ProbabilityLaw X)} {μ ν : FiniteLaw X}
variable {U : Band X}

def atPoint (x : Point X) : ProbabilityLaw X := ⟨dirac x,inferInstance⟩

theorem mix_self (p : ProbabilityLaw X) : mix p p = p := by
  ext x
  rw [mix_apply,← mul_two,mul_assoc,ENNReal.mul_inv_cancel,mul_one] <;> norm_num

theorem extreme_iff_singleton :
    Extreme mix p ↔ CountableFace mix {p} := by
  refine ⟨fun h => ⟨fun q r => ?_,?_⟩,fun k q r => (k.split q r).mp⟩
  · refine ⟨h q r,?_⟩
    rintro ⟨(rfl : q = p),(rfl : r = q)⟩
    exact mix_self _
  intro q r c a
  have d : Chain mix q (fun _ => p) := fun i => by
    rw [show q i = p from a i,mix_self]
  exact congrFun ((series_unique _ c).trans (series_unique _ d).symm) 0

theorem carries_point_iff (x : Point X) :
    p.finite.carrier ≤ SigmaSublocale.kernel x ↔ p = atPoint x := by
  refine ⟨fun l => ?_,?_⟩
  · ext a
    change p a = dirac x a
    rw [dirac_apply]
    split
    next t =>
      exact (carrier_le.mp l a ⊤ (show x a = x ⊤ from by
        rw [x.map_top]; exact propext ⟨fun _ => trivial,fun _ => t⟩)).trans p.top
    next n =>
      exact (carrier_le.mp l a ⊥ (show x a = x ⊥ from by
        rw [x.map_bot]; exact propext ⟨n,False.elim⟩)).trans p.bot
  rintro rfl
  exact (point_carrier x).le

theorem dirac_face (x : Point X) : (face (Band.points X x).val).val = {atPoint x} :=
  Set.ext fun _ => carries_point_iff x

theorem dirac_extreme (x : Point X) : Extreme mix (atPoint x) :=
  extreme_iff_singleton.mpr ((dirac_face x) ▸ (face (Band.points X x).val).property)

theorem point_mem (x : Point X) (A : SigmaSublocale X) :
    atPoint x ∈ (face (Band.ofRegion A)).val ↔ SigmaSublocale.kernel x ≤ A := by
  change (pointLaw x).carrier ≤ A ↔ _
  rw [point_carrier]

theorem empty_iff : (face U).val = ∅ ↔ U = ⊥ := by
  refine ⟨fun e => bot_unique (face_le.mp (show (face U).val ⊆ (face ⊥).val from
    e.le.trans (Set.empty_subset _))),?_⟩
  rintro rfl
  apply Set.eq_empty_of_forall_notMem
  intro p h
  have k : p.finite = 0 := Band.mem_bot.mp (mem_face.mp h)
  exact one_ne_zero (p.top.symm.trans (congrArg (fun μ : FiniteLaw X => μ ⊤) k))

theorem singleton_atom (h : (face U).val = {p}) : IsAtom U := by
  refine ⟨fun z => Set.singleton_ne_empty p (h.symm.trans (empty_iff.mpr z)),?_⟩
  intro V l
  by_contra n
  obtain ⟨q,a⟩ := Set.nonempty_iff_ne_empty.mpr (mt empty_iff.mp n)
  have e : q = p := h.le ((face_le.mpr l.le) a)
  exact l.not_ge (face_le.mp (show (face U).val ⊆ (face V).val from
    h.le.trans (Set.singleton_subset_iff.mpr (e ▸ a))))

theorem extreme_iff_point : Extreme mix p ↔ ∃ x, atPoint x = p := by
  refine ⟨fun h => ?_,by rintro ⟨x,rfl⟩; exact dirac_extreme x⟩
  let W : Faces (mix (L := X)) := ⟨{p},extreme_iff_singleton.mp h⟩
  let U := (faceIso X).symm W
  have e : (face U).val = {p} := congrArg Subtype.val ((faceIso X).apply_symm_apply W)
  obtain ⟨x,t⟩ := (Band.points X).surjective ⟨U,singleton_atom e⟩
  exact ⟨x,Set.singleton_eq_singleton_iff.mp ((dirac_face x).symm.trans
    ((congrArg (fun V : {V : Band X // IsAtom V} => (face V.val).val) t).trans e))⟩

theorem atPoint_injective : Function.Injective (atPoint (X := X)) := by
  intro x y e
  apply (Band.points X).injective
  apply Subtype.ext
  apply (faceIso X).injective
  exact Subtype.ext ((dirac_face x).trans ((congrArg Singleton.singleton e).trans
    (dirac_face y).symm))

def points (X : Type*) [SigmaFrame X] :
    Point X ≃ {p : ProbabilityLaw X // Extreme mix p} :=
  Equiv.ofBijective (fun x => ⟨_,dirac_extreme x⟩)
    ⟨fun _ _ e => atPoint_injective (congrArg Subtype.val e),fun p => by
      obtain ⟨x,t⟩ := extreme_iff_point.mp p.property
      exact ⟨x,Subtype.ext t⟩⟩

end ProbabilityLaw
end
