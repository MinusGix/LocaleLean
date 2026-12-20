/-
Copyright (c) 2026 LocaleLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LocaleLean contributors
-/
import LocaleLean.Integration.RestoreAtom

/-! # Symmetries of the pieces missing an atom

Every order isomorphism extends uniquely. Preserving the original
pieces automatically determines the value at the missing atom.
-/

noncomputable section
namespace Order.BoundedJoinIdeal
variable {P Q : Type*} [PartialOrder P] [PartialOrder Q]

theorem congr_principal (e : P ≃o Q) (p : P) :
    congr e (principal p) = principal (e p) :=
  Subtype.ext (Set.ext fun _ => e.symm_apply_le)

def withPointCongr (e : P ≃o Q) : WithPoint P ≃o WithPoint Q where
  toFun z := ⟨(congr e z.val.1,z.val.2),fun n => by
    obtain ⟨x,t⟩ := z.property n
    exact ⟨e x,(congr_principal e x).symm.trans (congrArg (congr e) t)⟩⟩
  invFun z := ⟨((congr e).symm z.val.1,z.val.2),fun n => by
    obtain ⟨x,t⟩ := z.property n
    refine ⟨e.symm x,(congr e).injective ?_⟩
    rw [congr_principal,e.apply_symm_apply,t,(congr e).apply_symm_apply]⟩
  left_inv z := Subtype.ext (Prod.ext ((congr e).symm_apply_apply _) rfl)
  right_inv z := Subtype.ext (Prod.ext ((congr e).apply_symm_apply _) rfl)
  map_rel_iff' := and_congr (congr e).le_iff_le Iff.rfl

theorem withPoint_old (e : P ≃o Q) (p : P) :
    withPointCongr e (old p) = old (e p) :=
  Subtype.ext (Prod.ext (congr_principal e p) rfl)

theorem withPoint_added (e : P ≃o Q) :
    withPointCongr e (added P) = added Q :=
  Subtype.ext (Prod.ext (congr e).map_bot rfl)

variable {L M : Type*} [Coframe L] [Coframe M] {R : L} {S : M}
  (b : ComplementedBasis L) (c : ComplementedBasis M) (a : IsAtom R) (d : IsAtom S)
  (e : ↥(avoids R) ≃o ↥(avoids S))

def liftPoint : L ≃o M :=
  (restoreAtom b a).trans ((withPointCongr e).trans (restoreAtom c d).symm)

theorem lift_old (x : avoids R) : liftPoint b c a d e x.val = (e x).val := by
  apply (restoreAtom c d).injective
  rw [liftPoint,OrderIso.trans_apply,OrderIso.trans_apply,OrderIso.apply_symm_apply,
    restore_old,withPoint_old,restore_old]

theorem lift_atom : liftPoint b c a d e R = S := by
  apply (restoreAtom c d).injective
  rw [liftPoint,OrderIso.trans_apply,OrderIso.trans_apply,OrderIso.apply_symm_apply,
    restore_extra,withPoint_added,restore_extra]

include a d in
theorem preserves_atom {H : L ≃o M} (k : ∀ x : avoids R, H x.val = (e x).val) :
    H R = S := by
  have u := (H.isAtom_iff R).mpr a
  by_contra n
  have m : H R ∈ avoids S := u.disjoint_of_ne d n
  obtain ⟨x,t⟩ := e.surjective ⟨_,m⟩
  have l : x.val = R := H.injective ((k x).trans (congrArg Subtype.val t))
  exact (avoids_iff a).mp x.property l.ge

include b c a d in
theorem unique_lift : ∃! H : L ≃o M, ∀ x : avoids R, H x.val = (e x).val := by
  refine ⟨_,lift_old b c a d e,fun H k => ?_⟩
  have j := preserves_atom a d e k
  apply OrderIso.ext
  funext A
  have t (U : L ≃o M) (m : ∀ x : avoids R, U x.val = (e x).val) :
      off S (U A) = congr e (off R A) := by
    refine Subtype.ext (Set.ext fun y => ?_)
    obtain ⟨x,rfl⟩ := e.surjective y
    change (e x).val ≤ U A ↔ (e.symm (e x)).val ≤ A
    rw [← m,e.symm_apply_apply,U.le_iff_le]
  have r : off S (H A) = off S (liftPoint b c a d e A) :=
    (t _ k).trans (t _ (lift_old b c a d e)).symm
  have s : S ≤ H A ↔ S ≤ liftPoint b c a d e A := by
    calc
      S ≤ H A ↔ H R ≤ H A := by rw [j]
      _ ↔ R ≤ A := H.le_iff_le
      _ ↔ liftPoint b c a d e R ≤ liftPoint b c a d e A :=
        (liftPoint b c a d e).le_iff_le.symm
      _ ↔ S ≤ liftPoint b c a d e A := by rw [lift_atom]
  exact le_antisymm ((restored_order c d).mpr ⟨r.le,s.mp⟩)
    ((restored_order c d).mpr ⟨r.ge,s.mpr⟩)

end Order.BoundedJoinIdeal
end
