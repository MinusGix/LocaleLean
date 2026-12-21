/-
Copyright (c) 2026 LocaleLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LocaleLean contributors
-/
import LocaleLean.Integration.EquallyPricedSides
import LocaleLean.Integration.SeparationMap
import LocaleLean.Integration.NoExactReconstruction
import LocaleLean.Integration.CarrierArity
import LocaleLean.Integration.AboveSymmetries

/-! # A price-preserving embedding that separates an event boundary

The entire upper interval of a nonempty boundary agrees, including
its prices, with one above a region omitting all countable regular
intersections. No ambient automorphism can identify their bases.
-/

open scoped ENNReal
open Order SigmaValuation SigmaSublocale LocaleLean.Integration
noncomputable section
namespace CantorSpace.NullPieces
open NoAlarm
local notation "X" => RandomOpens
local notation "L" => SigmaSublocale RandomOpens
local notation "μ" => randomValuation
local notation "p" => randomValuation.outerSub
namespace Separation
variable {R S T U V : SigmaSublocale RandomOpens}
open Order.Separate

theorem boundary_null (R : L) : p (R ⊓ ￢R) = 0 :=
  (Random.null_iff_rare μ random_fitted randomValuation_faithful _).mpr (rare_boundary R)

theorem add {A B : L} (h : A ⊓ B ≤ R ⊓ ￢R) : p (A ⊔ B) = p A + p B := by
  have z := (μ).nullPieces_lower h (boundary_null R)
  rw [(μ).outerSub_modular random_fitted,show p (A ⊓ B) = 0 from z,add_zero]

theorem price_split (e : Set.Iic R ≃o Set.Iic U) (f : Set.Iic (￢R) ≃o Set.Iic V)
    (c : IsCompl U V) (k : ∀ x, p (e x).val = p x.val) (m : ∀ x, p (f x).val = p x.val)
    (Z : L) : p (Separate.split e f Z) = p Z := by
  have t := (c.disjoint.mono (Separate.part_le e Z) (Separate.part_le f Z)).eq_bot
  have a : p (Separate.split e f Z) = p (Separate.part e Z) + p (Separate.part f Z) :=
    add (R := R) (t.le.trans bot_le)
  rw [a,Separate.part,Separate.part,k,m]
  change p (Z ⊓ R) + p (Z ⊓ ￢R) = _
  rw [← add (inf_le_inf inf_le_right inf_le_right),
    ← inf_sup_left,sup_hnot_self,inf_top_eq]

/-- A proper coframe embedding, onto above precisely the marked element. -/
structure Splits (B : L) (F : L → L) : Prop where
  coframe : IsCoframeMap F
  reflects : ∀ x y, F x ≤ F y ↔ x ≤ y
  price : ∀ x, p (F x) = p x
  above : ∀ x, (∀ y, F x ≤ y → y ∈ Set.range F) ↔ B ≤ x
  small : F B ∈ withoutMeets ℕ L

open Quotients in
theorem separates (r : ￢￢R = R) (n : R ⊓ ￢R ≠ ⊥) :
    ∃ F, Splits (R ⊓ ￢R) F := by
  obtain ⟨u,e,f,k,m⟩ := sides r n
  have c := openSub_isCompl_closedSub u.elt
  exact ⟨_,coframe e f c,split_le e f (sup_hnot_self R) c,price_split e f c k m,
    above_iff e f c,FiniteLaw.separated_boundary random_clopen_cover random_basis
      faithful e f c r rfl⟩

namespace Splits
variable {B : SigmaSublocale RandomOpens} {F : SigmaSublocale RandomOpens →
  SigmaSublocale RandomOpens} (s : Splits B F)
include s

theorem injective : Function.Injective F := fun x y h =>
  le_antisymm ((s.reflects x y).mp h.le) ((s.reflects y x).mp h.ge)

theorem surjective_iff : Function.Surjective F ↔ B = ⊥ := by
  refine ⟨fun h => bot_unique ((s.above ⊥).mp (fun y _ => h y)),fun eq y => ?_⟩
  exact (s.above ⊥).mpr eq.le y (by rw [s.coframe.map_bot]; exact bot_le)

def upper (s : Splits B F) (l : B ≤ T) : Set.Icc T ⊤ ≃o Set.Icc (F T) ⊤ :=
  OrderIso.ofSurjective
    (OrderEmbedding.ofMapLEIff
      (fun x : Set.Icc T ⊤ => (⟨_,s.coframe.mono x.property.1,le_top⟩ : Set.Icc (F T) ⊤))
      (fun _ _ => s.reflects _ _)) (by
        intro y
        obtain ⟨x,k⟩ := (s.above T).mpr l _ y.property.1
        exact ⟨⟨x,(s.reflects _ _).mp (k.symm ▸ y.property.1),le_top⟩,Subtype.ext k⟩)

theorem upper_apply (l : B ≤ T) (x : Set.Icc T ⊤) : (s.upper l x).val = F x.val := rfl

theorem upper_price (l : B ≤ T) (x : Set.Icc T ⊤) : p (s.upper l x).val = p x.val := s.price _

end Splits

end Separation
end CantorSpace.NullPieces
end
