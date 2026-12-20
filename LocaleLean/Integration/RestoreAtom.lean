/-
Copyright (c) 2026 LocaleLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LocaleLean contributors
-/
import LocaleLean.Integration.PuncturedRegions

/-! # A one-point reconstruction from the abstract order of avoided pieces

For each bounded-join ideal allow the point to be present. Allow it
to be absent exactly for a principal ideal. The resulting order is
the whole coframe, and the point is the upper copy of the least ideal.
-/

noncomputable section
namespace Order.BoundedJoinIdeal
open Set
variable {L : Type*} [Coframe L] {P : Set L} {A B R : L}

/-- A construction on an unlabelled partial order. -/
abbrev WithPoint (P : Type*) [PartialOrder P] :=
  {z : BoundedJoinIdeal P × Prop // ¬ z.2 → ∃ p, principal p = z.1}

def added (P : Type*) [PartialOrder P] : WithPoint P :=
  ⟨(⊥,True),fun n => (n trivial).elim⟩

def old {P : Type*} [PartialOrder P] (p : P) : WithPoint P :=
  ⟨(principal p,False),fun _ => ⟨_,rfl⟩⟩

theorem off_principal (x : avoids R) : off R x.val = principal x := rfl

theorem restored_order (b : ComplementedBasis L) (a : IsAtom R) :
    A ≤ B ↔ off R A ≤ off R B ∧ (R ≤ A → R ≤ B) := by
  rw [off_order b R]
  apply and_congr_right
  intro _
  refine ⟨fun l m => (le_inf m le_rfl).trans (l.trans inf_le_left),?_⟩
  intro k
  rcases a.le_iff.mp (inf_le_right : A ⊓ R ≤ R) with e | e
  · exact e.le.trans bot_le
  exact le_inf (e.le.trans (k (e.ge.trans inf_le_left))) inf_le_right

theorem avoids_iff (a : IsAtom R) : A ∈ avoids R ↔ ¬ R ≤ A :=
  disjoint_comm.trans a.not_le_iff_disjoint.symm

def restoreAtom (b : ComplementedBasis L) (a : IsAtom R) : L ≃o WithPoint (avoids R) :=
  OrderIso.ofSurjective (f := {
    toFun A := ⟨(off R A,R ≤ A),fun n => ⟨⟨A,(avoids_iff a).mpr n⟩,rfl⟩⟩
    inj' := fun _ _ e =>
      le_antisymm ((restored_order b a).mpr e.le) ((restored_order b a).mpr e.ge)
    map_rel_iff' := (restored_order b a).symm }) (by
      rintro ⟨⟨I,p⟩,k⟩
      by_cases t : p
      · exact ⟨I.realize ⊔ R,Subtype.ext (Prod.ext ((off_sup _ _).trans (off_realize b I))
          (propext (iff_of_true le_sup_right t)))⟩
      obtain ⟨x,e⟩ := k t
      exact ⟨x.val,Subtype.ext (Prod.ext e
        (propext (iff_of_false ((avoids_iff a).mp x.property) t)))⟩)

theorem restore_extra (b : ComplementedBasis L) (a : IsAtom R) :
    restoreAtom b a R = added (avoids R) :=
  Subtype.ext (Prod.ext (off_zero le_rfl) (propext (iff_of_true le_rfl trivial)))

theorem restore_old (b : ComplementedBasis L) (a : IsAtom R) (p : avoids R) :
    restoreAtom b a p.val = old p :=
  Subtype.ext (Prod.ext (off_principal p)
    (propext (iff_of_false ((avoids_iff a).mp p.property) not_false)))

theorem realize_top (R : L) :
    (⊤ : BoundedJoinIdeal (avoids R)).realize = sSup (avoids R) := by
  apply le_antisymm
  · exact sSup_le (by rintro _ ⟨x,_,rfl⟩; exact le_sSup x.property)
  exact sSup_le (fun x k => le_realize (mem_top (⟨x,k⟩ : avoids R)))

theorem joined (b : ComplementedBasis L) (R : L) : sSup (avoids R) ⊔ R = ⊤ := by
  have t : off R ⊤ = ⊤ := (trace_coframe (avoids_lower R)).map_top
  simpa only [t,realize_top,top_inf_eq] using (restore b ⊤ R).symm

theorem complemented_iff_greatest (b : ComplementedBasis L) (R : L) :
    IsComplemented R ↔ ∃ p : avoids R, ∀ q : avoids R, q ≤ p := by
  constructor
  · rintro ⟨D,k⟩
    exact ⟨⟨D,k.disjoint.symm⟩,fun q => k.le_right_iff.mpr q.property⟩
  rintro ⟨p,t⟩
  have l : sSup (avoids R) ≤ p.val := sSup_le (fun x k => t ⟨x,k⟩)
  exact ⟨_,(IsCompl.of_eq (show Disjoint p.val R from p.property).eq_bot
    (top_unique ((joined b R).ge.trans (sup_le_sup_right l _)))).symm⟩

theorem covers_iff_no_complement (b : ComplementedBasis L) (a : IsAtom R) :
    sSup (avoids R) = ⊤ ↔ ¬ IsComplemented R := by
  rw [complemented_iff_greatest b]
  refine ⟨?_,fun k => ?_⟩
  · rintro e ⟨p,t⟩
    have l : R ≤ p.val := le_top.trans (e.ge.trans (sSup_le fun x m => t ⟨x,m⟩))
    exact (avoids_iff a).mp p.property l
  have l : R ≤ sSup (avoids R) := by
    by_contra n
    exact k ⟨⟨_,(avoids_iff a).mpr n⟩,fun q => le_sSup q.property⟩
  exact (sup_eq_left.mpr l).symm.trans (joined b R)

end Order.BoundedJoinIdeal
end
