/-
Copyright (c) 2026 LocaleLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LocaleLean contributors
-/
import LocaleLean.Integration.SeparateRegions

/-! # The coframe embedding that separates two regions

Its left adjoint transports each side back and takes their join.
The overlap is exactly the least base over which the embedding is
an isomorphism on the whole upper interval.
-/

open Order
noncomputable section
namespace Order.Separate
variable {L M : Type*} [Coframe L] [Coframe M] {R S : L} {U V : M}
  (e : Set.Iic R ≃o Set.Iic U) (f : Set.Iic S ≃o Set.Iic V)

theorem part_sup (x y : L) : part e (x ⊔ y) = part e x ⊔ part e y := by
  have a : (⟨(x ⊔ y) ⊓ R,inf_le_right⟩ : Set.Iic R) =
      (⟨x ⊓ R,inf_le_right⟩ : Set.Iic R) ⊔ ⟨y ⊓ R,inf_le_right⟩ :=
    Subtype.ext (inf_sup_right _ _ _)
  unfold part
  rw [a,e.map_sup]
  rfl

theorem part_top : part e R = U :=
  (part_of_le e le_rfl).trans (congrArg Subtype.val e.map_top)

theorem part_zero : part e ⊥ = ⊥ :=
  (part_of_le e bot_le).trans (congrArg Subtype.val e.map_bot)

theorem inflate (h : U ⊔ V = ⊤) (z : M) : z ≤ split e f (split e.symm f.symm z) := by
  calc
    z = z ⊓ U ⊔ z ⊓ V := by rw [← inf_sup_left,h,inf_top_eq]
    _ ≤ _ := by
      rw [← redo e,← redo f]
      exact sup_le_sup (part_mono _ le_sup_left) (part_mono _ le_sup_right)

variable (t : R ⊔ S = ⊤) (c : IsCompl U V)
include c

theorem adjunction : GaloisConnection (split e.symm f.symm) (split e f) := by
  intro y x
  refine ⟨fun l => (inflate e f c.sup_eq_top y).trans (split_mono _ _ l),fun l => ?_⟩
  have a := split_mono e.symm f.symm l
  rw [split,split,left e f c,right e f c] at a
  exact a.trans (sup_le inf_le_left inf_le_left)

theorem coframe : IsCoframeMap (split e f) where
  map_bot := by rw [split,part_zero,part_zero,sup_bot_eq]
  map_sup x y := by simp only [split,part_sup]; ac_rfl
  map_sInf T := by
    rw [(adjunction e f c).u_sInf,sInf_image]

def insertion (t : R ⊔ S = ⊤) (c : IsCompl U V) :=
  (adjunction e f c).toGaloisInsertion fun z => (retract e f t c z).ge

theorem above_iff (x : L) :
    (∀ y, split e f x ≤ y → y ∈ Set.range (split e f)) ↔ R ⊓ S ≤ x := by
  refine ⟨fun h => ?_,fun k y l => (image e f c y).mpr
    (above e f c ((split_mono _ _ k).trans l))⟩
  have a := (image e f c _).mp (h (U ⊔ split e f x) le_sup_right)
  have z : part f.symm U = ⊥ := by
    rw [part_congr f.symm (y := ⊥) (by rw [c.inf_eq_bot,bot_inf_eq]),part_zero]
  rw [Compatible,part_sup,part_sup,part_top,z,bot_sup_eq,left e f c,right e f c,
    sup_eq_left.mpr inf_le_right] at a
  exact a.le.trans (inf_le_left.trans inf_le_left)

theorem onto_iff : Function.Surjective (split e f) ↔ Disjoint R S := by
  rw [disjoint_iff]
  refine ⟨fun h => bot_unique ((above_iff e f c ⊥).mp (fun y _ => h y)),fun d y => ?_⟩
  exact (above_iff e f c ⊥).mpr d.le y (by rw [(coframe e f c).map_bot]; exact bot_le)

end Order.Separate
end
