/-
Copyright (c) 2026 LocaleLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LocaleLean contributors
-/
import LocaleLean.Integration.RegularIntervals

/-! # Separating two overlapping regions

Given R ∨ S = 1 and U,V complementary, transport the two restrictions
on R,S to the disjoint pair U,V. The image consists of compatible pairs.
Above the common part compatibility becomes automatic.
-/

open Order
noncomputable section
namespace Order.Separate
variable {L M : Type*} [Coframe L] [Coframe M] {R S : L} {U V : M}
  (e : Set.Iic R ≃o Set.Iic U) (f : Set.Iic S ≃o Set.Iic V)

def part (x : L) : M := (e ⟨x ⊓ R,inf_le_right⟩).val

theorem part_le (x : L) : part e x ≤ U := (e _).property

theorem part_congr {x y : L} (h : x ⊓ R = y ⊓ R) : part e x = part e y :=
  congrArg (fun t => (e t).val) (Subtype.ext h)

theorem part_of_le {x : L} (h : x ≤ R) : part e x = (e ⟨x,h⟩).val :=
  congrArg (fun t => (e t).val) (Subtype.ext (inf_eq_left.mpr h))

theorem undo (x : L) : part e.symm (part e x) = x ⊓ R := by
  exact (part_of_le e.symm (part_le e x)).trans
    (congrArg Subtype.val (e.symm_apply_apply ⟨_,inf_le_right⟩))

theorem redo (x : M) : part e (part e.symm x) = x ⊓ U := undo e.symm x

theorem part_mono : Monotone (part e) :=
  fun _ _ l => e.monotone (show (⟨_,inf_le_right⟩ : Set.Iic R) ≤ ⟨_,inf_le_right⟩ from
    inf_le_inf l le_rfl)

theorem undo_join {x y : M} (b : y ≤ V) (d : Disjoint U V) :
    part e.symm (x ⊔ y) = part e.symm x := by
  apply part_congr
  rw [inf_sup_right,(d.symm.mono_left b).eq_bot,sup_bot_eq]

def split (x : L) : M := part e x ⊔ part f x

theorem split_mono : Monotone (split e f) :=
  fun _ _ t => sup_le_sup (part_mono _ t) (part_mono _ t)

variable (t : R ⊔ S = ⊤) (c : IsCompl U V)

include c in
theorem left (x : L) : part e.symm (split e f x) = x ⊓ R := by
  rw [split,undo_join e (part_le _ _) c.disjoint,undo]

include c in
theorem right (x : L) : part f.symm (split e f x) = x ⊓ S := by
  rw [split,sup_comm,undo_join f (part_le _ _) c.symm.disjoint,undo]

include t c in
theorem retract (x : L) : split e.symm f.symm (split e f x) = x := by
  rw [split,left e f c,right e f c,← inf_sup_left,t,inf_top_eq]

include t c in
theorem split_le (x y : L) : split e f x ≤ split e f y ↔ x ≤ y := by
  refine ⟨fun h => ?_,fun k => split_mono e f k⟩
  have l := split_mono e.symm f.symm h
  rwa [retract e f t c,retract e f t c] at l

def Compatible (z : M) : Prop := part e.symm z ⊓ S = part f.symm z ⊓ R

theorem split_compatible {z : M} (a : Compatible e f z) :
    split e f (split e.symm f.symm z) = z ⊓ (U ⊔ V) := by
  have l : (part e.symm z ⊔ part f.symm z) ⊓ R = part e.symm z := by
    rw [inf_sup_right,inf_eq_left.mpr (part_le _ _),← show _ = _ from a]
    exact sup_eq_left.mpr inf_le_left
  have r : (part e.symm z ⊔ part f.symm z) ⊓ S = part f.symm z := by
    rw [inf_sup_right,inf_eq_left.mpr (part_le f.symm _),show _ = _ from a]
    exact sup_eq_right.mpr inf_le_left
  have m : part e (split e.symm f.symm z) = part e (part e.symm z) := by
    apply part_congr
    unfold split
    rw [l,inf_eq_left.mpr (part_le e.symm z)]
  have n : part f (split e.symm f.symm z) = part f (part f.symm z) := by
    apply part_congr
    unfold split
    rw [r,inf_eq_left.mpr (part_le f.symm z)]
  rw [split,m,n,redo,redo,inf_sup_left]

include c in
theorem image (z : M) : z ∈ Set.range (split e f) ↔ Compatible e f z := by
  constructor
  · rintro ⟨x,rfl⟩
    rw [Compatible,left e f c,right e f c,inf_right_comm]
  exact fun a => ⟨_,(split_compatible e f a).trans (by rw [c.sup_eq_top,inf_top_eq])⟩

include c in
theorem above {z : M} (h : split e f (R ⊓ S) ≤ z) : Compatible e f z := by
  have a := part_mono e.symm h
  have b := part_mono f.symm h
  rw [left e f c,inf_eq_left.mpr inf_le_left] at a
  rw [right e f c,inf_eq_left.mpr inf_le_right] at b
  exact le_antisymm
    (le_inf ((inf_le_inf (part_le _ _) le_rfl).trans b) (inf_le_left.trans (part_le _ _)))
    (le_inf ((le_inf inf_le_right (inf_le_left.trans (part_le _ _))).trans a)
      (inf_le_left.trans (part_le _ _)))

def upper (t : R ⊔ S = ⊤) (c : IsCompl U V) {T : L} (l : R ⊓ S ≤ T) :
    Set.Icc T ⊤ ≃o Set.Icc (split e f T) ⊤ where
  toFun x := ⟨_,split_mono e f x.property.1,le_top⟩
  invFun z := ⟨split e.symm f.symm z.val,by
    have a := split_mono e.symm f.symm z.property.1
    rwa [retract e f t c] at a,le_top⟩
  left_inv x := Subtype.ext (retract e f t c x.val)
  right_inv z := Subtype.ext ((split_compatible e f
    (above e f c ((split_mono e f l).trans z.property.1))).trans
    (by rw [c.sup_eq_top,inf_top_eq]))
  map_rel_iff' := split_le e f t c _ _

end Order.Separate
end
