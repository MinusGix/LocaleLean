/-
Copyright (c) 2026 LocaleLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LocaleLean contributors
-/
import LocaleLean.SigmaSublocale.TraceImage
import LocaleLean.Integration.ComplementedSelection
import LocaleLean.SigmaSublocale.CoframeMaps

/-! # Relative reconstruction from arbitrary lower families

The two coordinates of a region are its ideal trace and its restriction
to the part outside the complemented pieces. Two inequalities describe
the image. The argument needs no countable selection and no law.
-/

noncomputable section
namespace Order.BoundedJoinIdeal
open Set
variable {L : Type*} [Coframe L] {P : Set L} {A B R : L}

variable (l : IsLowerSet P)

theorem trace_sup (A B : L) : trace l (A ⊔ B) = trace l A ⊔ trace l B := by
  have m := (gc_realize_trace l).monotone_u
  refine le_antisymm ?_ (sup_le (m le_sup_left) (m le_sup_right))
  intro x t
  let a : P := ⟨x.val ⊓ A,l inf_le_left x.property⟩
  let b : P := ⟨x.val ⊓ B,l inf_le_left x.property⟩
  have u : IsLUB {a,b} x := by
    refine ⟨by simp only [upperBounds_insert,mem_inter_iff,
      upperBounds_singleton,mem_Ici]; exact ⟨inf_le_left,inf_le_left⟩,?_⟩
    intro y k
    change x.val ≤ y.val
    rw [← inf_eq_left.mpr (show x.val ≤ A ⊔ B from t),inf_sup_left]
    exact sup_le (k (mem_insert _ _)) (k (mem_insert_of_mem _ (mem_singleton _)))
  have h : {a,b} ⊆ (trace l A ⊔ trace l B).val := by
    rintro _ (rfl | r)
    · exact (show trace l A ≤ _ from le_sup_left)
        (show a ∈ (trace l A).val from inf_le_right)
    rw [show _ = b from r]
    exact (show trace l B ≤ trace l A ⊔ trace l B from le_sup_right)
      (show b ∈ (trace l B).val from inf_le_right)
  exact (trace l A ⊔ trace l B).property.2 _ h _ u

theorem trace_coframe : IsCoframeMap (trace l) where
  map_bot := bot_unique fun p h => (mem_bot_iff p).mpr fun _ =>
    (show p.val ≤ (⊥ : L) from h).trans bot_le
  map_sup := trace_sup l
  map_sInf _ := (gc_realize_trace l).u_sInf.trans sInf_image.symm

theorem realize_principal (p : P) : (principal p).realize = p.val :=
  le_antisymm (sSup_le (by rintro _ ⟨x,m,rfl⟩; exact m))
    (le_realize (principal_le_iff.mp le_rfl))

include l in
theorem bounded_iff (I : BoundedJoinIdeal P) :
    I.realize ∈ P ↔ ∃ p, principal p = I := by
  refine ⟨fun k => ?_,?_⟩
  · let p : P := ⟨I.realize,k⟩
    exact ⟨p,le_antisymm (principal_le_iff.mpr (mem_of_realize_mem l I k p le_rfl))
      (fun _ m => le_realize m)⟩
  rintro ⟨p,rfl⟩
  rw [realize_principal]
  exact p.property

/-- R includes everything missed by all complemented members of P. -/
def Residual (P : Set L) (R : L) : Prop :=
  ∀ a : L, (∀ v k : L, IsCompl v k → k ∈ P → a ≤ v) → a ≤ R

def remainder (P : Set L) := sInf {v | ∃ k ∈ P, IsCompl v k}

theorem residual_remainder (P : Set L) : Residual P (remainder P) :=
  fun _ l => le_sInf (by rintro _ ⟨k,m,t⟩; exact l _ k t m)

variable (b : ComplementedBasis L) (r : Residual P R)
include b r

theorem decompose (A : L) : A = (trace l A).realize ⊔ (A ⊓ R) := by
  refine le_antisymm (le_of_le_on_core r b le_sup_right ?_)
    (sup_le ((gc_realize_trace l).l_u_le _) inf_le_left)
  intro v k _ t
  let x : P := ⟨A ⊓ k,l inf_le_right t⟩
  exact le_sup_of_le_left (le_realize (show x ∈ (trace l A).val from inf_le_left))

theorem check_ideal (I : BoundedJoinIdeal P) :
    trace l I.realize ≤ I ↔ trace l (I.realize ⊓ R) ≤ I := by
  refine ⟨fun t => ((gc_realize_trace l).monotone_u inf_le_left).trans t,?_⟩
  intro k x m
  apply mem_of_bounds l I x
  intro B h
  refine le_of_le_on_core r b ?_ (fun v d c z => le_on_piece l c z I m h)
  let y : P := ⟨x.val ⊓ R,l inf_le_left x.property⟩
  exact h y (k (show y ∈ (trace l (I.realize ⊓ R)).val from inf_le_inf_right R m))
    inf_le_left

/-- Exact compatibility of the requested coordinates. -/
theorem pair_iff (I : BoundedJoinIdeal P) {Y : L} (s : Y ≤ R) :
    (∃ A, trace l A = I ∧ A ⊓ R = Y) ↔ I.realize ⊓ R ≤ Y ∧ trace l Y ≤ I := by
  have m := (gc_realize_trace l).monotone_u
  constructor
  · rintro ⟨A,rfl,rfl⟩
    exact ⟨inf_le_inf_right R ((gc_realize_trace l).l_u_le _),m inf_le_left⟩
  rintro ⟨k,t⟩
  have e : trace l I.realize = I :=
    le_antisymm ((check_ideal l b r I).mpr ((m k).trans t)) ((gc_realize_trace l).le_u_l _)
  exact ⟨I.realize ⊔ Y,by rw [trace_sup,e,sup_eq_left.mpr t],
    by rw [inf_sup_right,inf_eq_left.mpr s,sup_eq_right.mpr k]⟩

/-- For any ideal trace that occurs, all regions with that trace
are determined by the part inside the residual region. -/
def relative : L ≃o {z : BoundedJoinIdeal P × Iic R //
    z.1.realize ⊓ R ≤ z.2.val ∧ trace l z.2.val ≤ z.1} :=
  OrderIso.ofSurjective (f := {
    toFun A := ⟨(trace l A,⟨A ⊓ R,inf_le_right⟩),
      (pair_iff l b r _ inf_le_right).mp ⟨A,rfl,rfl⟩⟩
    inj' := by
      intro A B e
      obtain ⟨u,t⟩ := Prod.mk.inj (congrArg Subtype.val e)
      change trace l A = trace l B at u
      have k : A ⊓ R = B ⊓ R := congrArg Subtype.val t
      rw [decompose l b r A,decompose l b r B,u,k]
    map_rel_iff' := by
      intro A B
      change trace l A ≤ trace l B ∧ A ⊓ R ≤ B ⊓ R ↔ A ≤ B
      refine ⟨fun ⟨m,k⟩ => ?_,fun t =>
        ⟨(gc_realize_trace l).monotone_u t,inf_le_inf_right _ t⟩⟩
      rw [decompose l b r A,decompose l b r B]
      exact sup_le_sup ((gc_realize_trace l).monotone_l m) k }) (by
        rintro ⟨⟨I,⟨Y,s⟩⟩,k⟩
        obtain ⟨A,m,t⟩ := (pair_iff l b r I s).mpr k
        exact ⟨A,Subtype.ext (Prod.ext m (Subtype.ext t))⟩)

end Order.BoundedJoinIdeal
end
