/-
Copyright (c) 2026 LocaleLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LocaleLean contributors
-/
import LocaleLean.Integration.RegularExact
import LocaleLean.Integration.InternalNullTest
import LocaleLean.Integration.SeparationMap

/-! # Separating regular regions introduces no new exact subparts -/

open Order SigmaSublocale LocaleLean.Integration
noncomputable section
namespace SigmaValuation.FiniteLaw
variable {X : Type*} [SigmaFrame X] {μ : FiniteLaw X}
  (g : ClopenGenerated X) (b : SigmaFrame.HasCountableBasis X)
  (f : Random.IsFaithful μ.val)
  {R G T : SigmaSublocale X}
local notation "L" => SigmaSublocale X
open Order.Separate RegularAvoidance
variable {S U V : SigmaSublocale X}
  (e : Set.Iic R ≃o Set.Iic U) (k : Set.Iic S ≃o Set.Iic V)
include g b f

theorem exact_pullback (r : ￢￢R = R) (h : NoGDeltaPart T) (w : IsGDelta G)
    (l : Separate.part e.symm G ≤ T) : G ⊓ U = ⊥ := by
  let y : Set.Iic U := ⟨G ⊓ U,show G ⊓ U ≤ U from _root_.inf_le_right⟩
  have i := Conditioning.fitted_of_clopens g
  have d : RelativeTests y.val U := (relative_iff_gdelta i).mpr ⟨G,w,inf_comm _ _⟩
  have t := (tests_iic _).mpr (((tests_iic y).mp d).map e.symm)
  obtain ⟨D,a,q⟩ := (relative_iff_gdelta i).mp t
  have u : Separate.part e.symm G = R ⊓ D := q
  have v := no_exact_restriction g b f h r a (u.ge.trans l)
  rw [← redo e,u,v,part_zero]

theorem split_no_exact (r : ￢￢R = R) (s : ￢￢S = S)
    (c : IsCompl U V) (h : NoGDeltaPart T) : NoGDeltaPart (Separate.split e k T) := by
  intro G l w
  have u := exact_pullback g b f e r h w
    ((Separate.part_mono e.symm l).trans ((left e k c T).le.trans inf_le_left))
  have v := exact_pullback g b f k s h w
    ((Separate.part_mono k.symm l).trans ((right e k c T).le.trans inf_le_left))
  exact bot_unique (c.disjoint (c.le_left_iff.mpr (disjoint_iff.mpr v))
    (c.le_right_iff.mpr (disjoint_iff.mpr u)))

end SigmaValuation.FiniteLaw
end

namespace Order.Separate
variable {L M : Type*} [Coframe L] [Coframe M] {R S T : L} {U V : M}
  (e : Set.Iic R ≃o Set.Iic U) (f : Set.Iic S ≃o Set.Iic V)

/-- The first side becomes complemented after projection. -/
theorem first_side (l : R ⊓ S ≤ T) :
    split e f T ⊔ split e f R = split e f T ⊔ U := by
  have u : part f R = part f (R ⊓ S) :=
    part_congr f (inf_eq_left.mpr inf_le_right).symm
  have h := (u.le.trans (part_mono f l)).trans
    (show part f T ≤ split e f T from le_sup_right)
  rw [show split e f R = _ from congrArg (· ⊔ part f R) (part_top e),← sup_assoc,
    sup_eq_left.mpr (h.trans le_sup_left)]

end Order.Separate
