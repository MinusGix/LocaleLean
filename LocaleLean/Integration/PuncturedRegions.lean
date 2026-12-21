/-
Copyright (c) 2026 LocaleLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LocaleLean contributors
-/
import LocaleLean.Integration.RelativeRecovery

/-! # Regions disjoint from a given region

In a coframe with a complemented meet basis, the bounded-join ideals
of the pieces disjoint from R describe the interval above R. The
remaining datum for the full coframe is the part of R acquired by
each ideal when its members are joined.
-/

noncomputable section
namespace Order.BoundedJoinIdeal
open Set
variable {L : Type*} [Coframe L] {P : Set L} {A B R : L}

def avoids (R : L) := {A | Disjoint A R}

theorem avoids_lower (R : L) : IsLowerSet (avoids R) :=
  fun _ _ l h => Disjoint.mono_left l h

abbrev off (R A : L) := trace (avoids_lower R) A

theorem off_zero {Y : L} (l : Y ≤ R) : off R Y = ⊥ := by
  apply bot_unique
  intro x m
  exact (mem_bot_iff _).mpr fun _ =>
    ((show Disjoint x.val R from x.property) le_rfl (le_trans m l)).trans bot_le

theorem off_sup (A R : L) : off R (A ⊔ R) = off R A := by
  rw [off,trace_sup,show trace (avoids_lower R) R = ⊥ from off_zero le_rfl,sup_bot_eq]

variable (b : ComplementedBasis L)
include b

theorem avoids_residual (R : L) : Residual (avoids R) R := by
  intro A h
  apply b
  rintro V ⟨K,k⟩ l
  exact h V K k (k.disjoint.symm.mono_right l)

theorem off_realize (I : BoundedJoinIdeal (avoids R)) : off R I.realize = I := by
  refine le_antisymm ((check_ideal (avoids_lower R) b (avoids_residual b R) I).mpr ?_)
    ((gc_realize_trace (avoids_lower R)).le_u_l _)
  exact (off_zero inf_le_right).le.trans bot_le

theorem restore (A R : L) : A = (off R A).realize ⊔ (A ⊓ R) :=
  decompose _ b (avoids_residual b R) A

theorem off_order (R : L) :
    A ≤ B ↔ off R A ≤ off R B ∧ A ⊓ R ≤ B ⊓ R := by
  refine ⟨fun l => ⟨(gc_realize_trace (avoids_lower R)).monotone_u l,inf_le_inf_right _ l⟩,?_⟩
  rintro ⟨t,k⟩
  rw [restore b A R,restore b B R]
  exact sup_le_sup ((gc_realize_trace (avoids_lower R)).monotone_l t) k

theorem off_iff : off R A ≤ off R B ↔ A ≤ B ⊔ R := by
  rw [off_order b (R := R),off_sup]
  exact (and_iff_left (le_inf (inf_le_right.trans le_sup_right) inf_le_right)).symm

/-- The formula uses just the ordered set of pieces away from R. -/
def upper (R : L) : Ici R ≃o BoundedJoinIdeal (avoids R) where
  toFun A := off R A.val
  invFun I := ⟨I.realize ⊔ R,le_sup_right⟩
  left_inv A := Subtype.ext (by
    change (off R A.val).realize ⊔ R = A.val
    exact (congrArg ((off R A.val).realize ⊔ ·) (inf_eq_right.mpr A.property).symm).trans
      (restore b _ _).symm)
  right_inv I := (off_sup _ _).trans (off_realize b _)
  map_rel_iff' := by
    intro A B
    change off R A.val ≤ off R B.val ↔ A.val ≤ B.val
    rw [off_iff b,sup_eq_left.mpr B.property]

/-- The part of R forced by an ideal. -/
def acquired (R : L) (I : BoundedJoinIdeal (avoids R)) : Iic R :=
  ⟨I.realize ⊓ R,inf_le_right⟩

omit b in
theorem acquired_bot (I : BoundedJoinIdeal (avoids R)) :
    (acquired R I).val = ⊥ ↔ ∃ p, principal p = I :=
  disjoint_iff.symm.trans (bounded_iff (avoids_lower R) I)

def glued (R : L) :
    L ≃o {z : BoundedJoinIdeal (avoids R) × Iic R // acquired R z.1 ≤ z.2} :=
  OrderIso.ofSurjective (f := {
    toFun A := ⟨(off R A,⟨A ⊓ R,inf_le_right⟩),
      inf_le_inf_right R ((gc_realize_trace (avoids_lower R)).l_u_le A)⟩
    inj' := by
      intro A B e
      exact le_antisymm ((off_order b R).mpr e.le) ((off_order b R).mpr e.ge)
    map_rel_iff' := (off_order b R).symm }) (by
      rintro ⟨⟨I,⟨Y,s⟩⟩,k⟩
      have t : off R Y ≤ I := (off_zero s).le.trans bot_le
      obtain ⟨A,m,l⟩ := (pair_iff (avoids_lower R) b (avoids_residual b R) I s).mpr ⟨k,t⟩
      exact ⟨A,Subtype.ext (Prod.ext m (Subtype.ext l))⟩)

omit b in
theorem acquired_sup (R : L) (I J : BoundedJoinIdeal (avoids R)) :
    acquired R (I ⊔ J) = acquired R I ⊔ acquired R J := by
  apply Subtype.ext
  change (I ⊔ J).realize ⊓ R = I.realize ⊓ R ⊔ J.realize ⊓ R
  rw [(gc_realize_trace (avoids_lower R)).l_sup,inf_sup_right]

end Order.BoundedJoinIdeal
end
